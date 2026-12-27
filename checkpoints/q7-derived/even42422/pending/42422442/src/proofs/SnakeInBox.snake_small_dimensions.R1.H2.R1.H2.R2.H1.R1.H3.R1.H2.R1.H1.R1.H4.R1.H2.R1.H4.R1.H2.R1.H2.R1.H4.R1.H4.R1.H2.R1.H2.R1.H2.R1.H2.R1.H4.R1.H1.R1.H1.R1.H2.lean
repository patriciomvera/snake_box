import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s38084 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8523800687) (lf 118757658394672) (lf 57349)) (node (lf 972878684850667656) (lf 92369916772382) (lf 1044953867785797664) (lf 972878684850667656)) (node (lf 1007659) (lf 6715398552731947221016) (lf 1007659) (lf 1007659)) (node (lf 761939) (lf 7379562420672666271798) (lf 761939) (lf 761939))) (node (node (lf 9740205143286557491204) (lf 3227941) (lf 1108004265991782488) (lf 9740205143286557491204)) (node (lf 99517413531813) (lf 963869282075697204) (lf 9076897081329353392216) (lf 99517413531813)) (node (lf 106115624304824) (lf 783712105525526556) (lf 106115624304824) (lf 106115624304824)) (node (lf 53332287299617) (lf 1008922873220038740) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 87420906365063) (lf 3408215) (lf 738667310071709708) (lf 87420906365063)) (node (lf 90671650296583557193433100) (lf 774702708455473176) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1679437) (lf 900806795349000222) (lf 1679437) (lf 1679437)) (node (lf 1892519) (lf 698139315632504846) (lf 1892519) (lf 1892519))) (node (node (lf 84023517438318590189256710) (lf 98966986424372) (lf 9076843000750429503508) (lf 84023517438318590189256710)) (node (lf 134702591025301) (lf 900819990696493110) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510330671253) (lf 9298023798844391161900) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389566517) (lf 1130534358420930582) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1335431) (lf 3227907) (lf 101163324801080) (lf 1335431)) (node (lf 85837127663780156267462668) (lf 1134996726899245086) (lf 1071946878650286116) (lf 85837127663780156267462668)) (node (lf 2056347) (lf 7379562404179991855128) (lf 2056347) (lf 2056347)) (node (lf 1827027) (lf 963870384271835190) (lf 1827027) (lf 1827027))) (node (node (lf 110512261243017) (lf 3244337) (lf 1108015258960576620) (lf 110512261243017)) (node (lf 10847144907794593103878) (lf 1135007169977540662) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117111747322053) (lf 864776898818342940) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892581) (lf 137997836484616) (lf 1892581) (lf 1892581))) (node (node (lf 9731948684) (lf 3195235) (lf 78068547059726) (lf 9731948684)) (node (lf 61026184060943) (lf 819740903752515612) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306960629957) (lf 819750800967778350) (lf 130306960629957) (lf 130306960629957)) (node (lf 59930162339885) (lf 1130531059349127182) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 118208171532423) (lf 734173610880778264) (lf 6789149499130388987926) (lf 118208171532423)) (node (lf 65424633159703) (lf 954875280852942924) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384979) (lf 7527082325669036064814) (lf 14564384979) (lf 14564384979)) (node (lf 8523800691) (lf 118753161642011) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 9463472261) (lf 3195149) (lf 972885282054144068) (lf 9463472261)) (node (lf 86441664369572614550765582) (lf 11275624574) (lf 9076861025044543668262) (lf 86441664369572614550765582)) (node (lf 16980123837) (lf 9298113859841822457880) (lf 16980123837) (lf 16980123837)) (node (lf 8389369941) (lf 8265096213702441074752) (lf 8389369941) (lf 8389369941))) (node (node (lf 9887652997285959254020) (lf 3359035) (lf 828737101985218568) (lf 9887652997285959254020)) (node (lf 128104447402149) (lf 105561572532288) (lf 128104447402149) (lf 128104447402149)) (node (lf 126458200129670) (lf 1134992876461064220) (lf 126458200129670) (lf 126458200129670)) (node (lf 7852630117) (lf 1130534357481406472) (lf 7852630117) (lf 7852630117))) (node (node (lf 83418980840614172431630340) (lf 3285391) (lf 738671705165398036) (lf 83418980840614172431630340)) (node (lf 167129056133164) (lf 86871083302942) (lf 167129056133164) (lf 167129056133164)) (node (lf 53331750395977) (lf 1008911880922333248) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298226494919463764140) (lf 828747553519894548) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 48930482233367) (lf 963853888912908312) (lf 828752495148040224) (lf 48930482233367)) (node (lf 9076653869361651826838) (lf 7084252369413516525592) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348809) (lf 900815591442022446) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986913337) (lf 882795697320525860) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 2617368583) (lf 3522841) (lf 129752774836304) (lf 2617368583)) (node (lf 53330676293657) (lf 810743601377476654) (lf 8707746009480191049784) (lf 53330676293657)) (node (lf 8523341871) (lf 774711505353801756) (lf 8523341871) (lf 8523341871)) (node (lf 6510338135) (lf 9298122893429356281928) (lf 6510338135) (lf 6510338135))) (node (node (lf 112711552966797) (lf 3375437) (lf 1107960283043332104) (lf 112711552966797)) (node (lf 11745468587) (lf 116559172321364) (lf 11745468587) (lf 11745468587)) (node (lf 15638143177) (lf 8264952079822667284510) (lf 15638143177) (lf 15638143177)) (node (lf 1892455) (lf 76974068727820) (lf 1892455) (lf 1892455))) (node (node (lf 6641530511650192507012) (lf 3441023) (lf 9002758786880050085908) (lf 6641530511650192507012)) (node (lf 31339638579237) (lf 900814493138354220) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726248130400632900) (lf 123156577632352) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 15973843176) (lf 747682760361295894) (lf 15973843176) (lf 15973843176))) (node (node (lf 84628054252200188107210760) (lf 819740898585133084) (lf 882806686598234144) (lf 84628054252200188107210760)) (node (lf 106115288719529) (lf 774711505085366296) (lf 106115288719529) (lf 106115288719529)) (node (lf 119311441764553) (lf 9298023803242437673012) (lf 119311441764553) (lf 119311441764553)) (node (lf 7047159865) (lf 1130522264866586662) (lf 7047159865) (lf 7047159865))))) (node (node (node (node (lf 155655) (lf 8523849793) (lf 129752774836272) (lf 155655)) (node (lf 253979) (lf 810737553727979550) (lf 1108015258624950304) (lf 253979)) (node (lf 1548459) (lf 783709906502271000) (lf 1548459) (lf 1548459)) (node (lf 778323) (lf 7527172402059630149686) (lf 778323) (lf 778323))) (node (node (lf 92918464454791) (lf 3162407) (lf 1071984265065775208) (lf 92918464454791)) (node (lf 125905424130181) (lf 98966986276916) (lf 9076897093423981297774) (lf 125905424130181)) (node (lf 12953551032) (lf 8264952078723155656732) (lf 12953551032) (lf 12953551032)) (node (lf 123709958095064) (lf 1135024762298269782) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 10671497359) (lf 3539287) (lf 828739301008605196) (lf 10671497359)) (node (lf 130303739125901) (lf 900803498022076440) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928820162629) (lf 9298113863140357341214) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257833) (lf 738675560569667598) (lf 15638257833) (lf 15638257833))) (node (node (lf 100615582834835) (lf 112159850332195) (lf 9076897043945958047764) (lf 100615582834835)) (node (lf 9002857885867424759972) (lf 100065222836278) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834406036) (lf 9298059827641410191404) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727329169461) (lf 90170355646496) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 729663413244969092) (lf 3350935) (lf 1044936279022436408) (lf 729663413244969092)) (node (lf 990878240020267148) (lf 94569275613228) (lf 9003074047650059616292) (lf 990878240020267148)) (node (lf 4362575917) (lf 9298023787849274884120) (lf 4362575917) (lf 4362575917)) (node (lf 1728715) (lf 7527172407557188288576) (lf 1728715) (lf 1728715))) (node (node (lf 7379454317793297612932) (lf 3391797) (lf 1108016360619688046) (lf 7379454317793297612932)) (node (lf 127005338443943) (lf 918839888039215168) (lf 127005338443943) (lf 127005338443943)) (node (lf 954875284611965060) (lf 8265042150715703230492) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1925351) (lf 882790748243132424) (lf 1925351) (lf 1925351))) (node (node (lf 10134659219) (lf 3178857) (lf 738668409583337486) (lf 10134659219)) (node (lf 96218744414351) (lf 954848892573876252) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062970472097464516) (lf 1008901985317683246) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13429788191944442740780) (lf 1130534357884059662) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 7895918115861830975622) (lf 783715955561054232) (lf 1098960780235505686) (lf 7895918115861830975622)) (node (lf 93696104703966975552176150) (lf 112159850741836) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804250415255) (lf 7084369475098456277038) (lf 135804250415255) (lf 135804250415255)) (node (lf 69826975031351) (lf 129752774836256) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 10000375941) (lf 3244303) (lf 1062957274601717828) (lf 10000375941)) (node (lf 999903581552459926) (lf 819749701120606252) (lf 972878680487821360) (lf 999903581552459926)) (node (lf 12684992669) (lf 963853891597418520) (lf 12684992669) (lf 12684992669)) (node (lf 8389369885) (lf 9298122889031309770816) (lf 8389369885) (lf 8389369885))) (node (node (lf 86321394720907) (lf 3522875) (lf 1071931485487104008) (lf 86321394720907)) (node (lf 101716168319113) (lf 109962102554696) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120437257) (lf 900812295054622750) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564517) (lf 1130538755527983112) (lf 7852564517) (lf 7852564517))) (node (node (lf 99516339626131) (lf 3449251) (lf 882786895388737556) (lf 99516339626131)) (node (lf 3691421747) (lf 105564391735360) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 954873083440300104) (lf 5839167571) (lf 5839167571)) (node (lf 1648386740300103782) (lf 972862741596012564) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 18143619751945) (lf 1134990677303123992) (lf 1107975676205760544) (lf 18143619751945)) (node (lf 31339772813337) (lf 9297861658262689251352) (lf 31339772813337) (lf 31339772813337)) (node (lf 5973401625) (lf 8265096203806836424750) (lf 5973401625) (lf 5973401625)) (node (lf 7986815065) (lf 1044925283906158628) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 11208302727) (lf 3473693) (lf 134150821412944) (lf 11208302727)) (node (lf 319523) (lf 1008901984982138926) (lf 9076897063737167347768) (lf 319523)) (node (lf 12953575583) (lf 900812294920405020) (lf 12953575583) (lf 12953575583)) (node (lf 6376054815) (lf 1135017065716875336) (lf 6376054815) (lf 6376054815))) (node (node (lf 7527046286980976582794) (lf 3490125) (lf 9076861008551869251592) (lf 7527046286980976582794)) (node (lf 15772016811) (lf 1135024762163740739) (lf 15772016811) (lf 15772016811)) (node (lf 119310502109321) (lf 8264961087021922041886) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986864231) (lf 882790748511567884) (lf 7986864231) (lf 7986864231))) (node (node (lf 7822230220957683957892) (lf 89620399390744) (lf 1098959680723877908) (lf 7822230220957683957892)) (node (lf 64325255864357) (lf 1135001673762045996) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726246480931749908) (lf 783720901618548780) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1933544) (lf 1130504671606538262) (lf 1933544) (lf 1933544))) (node (node (lf 119307280507029) (lf 900805692213452828) (lf 1098979471933243424) (lf 119307280507029)) (node (lf 106115288703129) (lf 900812294651969560) (lf 106115288703129) (lf 106115288703129)) (node (lf 119311441666201) (lf 9298059832039456702516) (lf 119311441666201) (lf 119311441666201)) (node (lf 2072827) (lf 1130533259983028262) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 286739) (lf 1024097) (lf 138005084799024) (lf 286739)) (node (lf 1269899) (lf 864777994370547742) (lf 9002758795676143108132) (lf 1269899)) (node (lf 1564843) (lf 8264952076524132401176) (lf 1564843) (lf 1564843)) (node (lf 1007699) (lf 900819989488533558) (lf 1007699) (lf 1007699))) (node (node (lf 84122371432581) (lf 3309863) (lf 1108013062084804712) (lf 84122371432581)) (node (lf 8412526040113757855906) (lf 900819991971561526) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1613893) (lf 8264961085922410414108) (lf 1613893) (lf 1613893)) (node (lf 15101313240) (lf 698136016694919176) (lf 15101313240) (lf 15101313240))) (node (node (lf 10671480967) (lf 3490139) (lf 8707691942095406694412) (lf 10671480967)) (node (lf 1062952877763674276) (lf 1008889889079164952) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939109294114947140) (lf 9298167906335885885470) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1925227) (lf 882790748645785614) (lf 1925227) (lf 1925227))) (node (node (lf 118208171548823) (lf 123154966773827) (lf 882787994900365334) (lf 118208171548823)) (node (lf 9002857885867424645268) (lf 1008911879311720512) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 9298077842039919706156) (lf 1761367) (lf 1761367)) (node (lf 139104664461493) (lf 10402267168) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 2483101701) (lf 3383707) (lf 1071957876786708536) (lf 2483101701)) (node (lf 1302559) (lf 105564391891008) (lf 972868784883105830) (lf 1302559)) (node (lf 4094074909) (lf 8265042148516679974936) (lf 4094074909) (lf 4094074909)) (node (lf 1663131) (lf 9298059838636526469184) (lf 1663131) (lf 1663131))) (node (node (lf 1006739467) (lf 3522869) (lf 666607513789169672) (lf 1006739467)) (node (lf 127005338427527) (lf 963875884313002048) (lf 127005338427527) (lf 127005338427527)) (node (lf 1761481) (lf 8265060165114212745244) (lf 1761481) (lf 1761481)) (node (lf 1925283) (lf 972852292208517128) (lf 1925283) (lf 1925283))) (node (node (lf 1220629) (lf 3342697) (lf 1107963581577953294) (lf 1220629)) (node (lf 131403384938639) (lf 92369581113374) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854107422429315212) (lf 1008905283852566580) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484325) (lf 1130538755930636302) (lf 16980484325) (lf 16980484325))) (node (node (lf 7896026205551422750854) (lf 864780748853870616) (lf 1098960780235767830) (lf 7896026205551422750854)) (node (lf 101717107859607) (lf 1008923973939626070) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967038103) (lf 9297978763947629002798) (lf 14967038103) (lf 14967038103)) (node (lf 135805928259766) (lf 134148203479067) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 13221666949) (lf 3277077) (lf 1098986071620747332) (lf 13221666949)) (node (lf 35736342749213) (lf 954857684640227372) (lf 134148203872304) (lf 35736342749213)) (node (lf 4362592311) (lf 6346391615862070296604) (lf 4362592311) (lf 4362592311)) (node (lf 15101304989) (lf 1135012667670364224) (lf 15101304989) (lf 15101304989))) (node (node (lf 112710479093899) (lf 3547567) (lf 9002749773083725561864) (lf 112710479093899)) (node (lf 828755251310133384) (lf 1135019264605519939) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57730333810761) (lf 8264916051025648255006) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638241477) (lf 698140415009931276) (lf 15638241477) (lf 15638241477))) (node (node (lf 99516339658901) (lf 3416479) (lf 1062930883167911956) (lf 99516339658901)) (node (lf 12282405043) (lf 117659019640918) (lf 12282405043) (lf 12282405043)) (node (lf 14295916691) (lf 109962438099016) (lf 14295916691) (lf 14295916691)) (node (lf 1958123) (lf 1130533258775068692) (lf 1958123) (lf 1958123))) (node (node (lf 48929945329673) (lf 711654507528044572) (lf 1107976775717404704) (lf 48929945329673)) (node (lf 35737953542169) (lf 6715326495137909162008) (lf 35737953542169) (lf 35737953542169)) (node (lf 5973385289) (lf 1135002772065714222) (lf 5973385289) (lf 5973385289)) (node (lf 958553) (lf 1107975678689460260) (lf 958553) (lf 958553)))) (node (node (node (lf 1171591) (lf 3408159) (lf 1044953871208480856) (lf 1171591)) (node (lf 1400995) (lf 819754099167117364) (lf 8560262135479863541828) (lf 1400995)) (node (lf 864796144030826654) (lf 92369446748188) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101321375) (lf 8265105227498765598796) (lf 15101321375) (lf 15101321375))) (node (node (lf 25840603750411) (lf 3342675) (lf 9002677717688710758412) (lf 25840603750411)) (node (lf 26941055131661) (lf 1135030259721961539) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 7527136360068471586846) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 1130531059214909452) (lf 16040927463) (lf 16040927463))) (node (node (lf 30238650343447) (lf 89620802043934) (lf 9076626827968315326484) (lf 30238650343447)) (node (lf 93091568025198314593337380) (lf 819754097892048948) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470319301) (lf 7822230229749414133804) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662547) (lf 85222218137622) (lf 16443662547) (lf 16443662547))) (node (node (lf 101715094446217) (lf 963859940924637212) (lf 1044942872669356064) (lf 101715094446217)) (node (lf 864792845495992472) (lf 92369178312728) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123709622395033) (lf 918833288486420532) (lf 123709622395033) (lf 123709622395033)) (node (lf 8389566573) (lf 1107976778201088038) (lf 8389566573) (lf 8389566573))))) (node (node (node (node (lf 1204357) (lf 3162371) (lf 138005219033136) (lf 1204357)) (node (lf 85835946946058649289785356) (lf 954849988058832926) (lf 882795692287361060) (lf 85835946946058649289785356)) (node (lf 1466523) (lf 7379517368183718068248) (lf 1466523) (lf 1466523)) (node (lf 1810643) (lf 8265096208204882935862) (lf 1810643) (lf 1810643))) (node (node (lf 110512261111941) (lf 3457325) (lf 1099008061853302892) (lf 110512261111941)) (node (lf 1368103) (lf 1008906378532012067) (lf 1368103) (lf 1368103)) (node (lf 97926090784102505085681668) (lf 7527136358968959959068) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 876647) (lf 738675560167014408) (lf 876647) (lf 876647))) (node (node (lf 79724190736521) (lf 3408225) (lf 666610812324053006) (lf 79724190736521)) (node (lf 1433647) (lf 92369446895644) (lf 1433647) (lf 1433647)) (node (lf 100344827939107644646129676) (lf 810742502201393196) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726091) (lf 137998239399950) (lf 15906726091) (lf 15906726091))) (node (node (lf 100615985488019) (lf 10939924606) (lf 1107967979624333334) (lf 100615985488019)) (node (lf 65424767508503) (lf 954873081829687368) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215151126) (lf 9298167914032467279916) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135041812513849524) (lf 107762541953056) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 4630618117) (lf 3260681) (lf 1130538758749208632) (lf 4630618117)) (node (lf 86440483642843358226989070) (lf 117659019796566) (lf 9076626837863919976486) (lf 86440483642843358226989070)) (node (lf 8389107741) (lf 9298077831044803428376) (lf 8389107741) (lf 8389107741)) (node (lf 6510321741) (lf 8265060184905422045248) (lf 6510321741) (lf 6510321741))) (node (node (lf 1155085) (lf 3506487) (lf 675614714117668872) (lf 1155085)) (node (lf 8486322021408760414342) (lf 1135012667535654947) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14430052487) (lf 954848891365916700) (lf 14430052487) (lf 14430052487)) (node (lf 7315726437) (lf 1130531058946473992) (lf 7315726437) (lf 7315726437))) (node (node (lf 46731190542357) (lf 3309933) (lf 675621311187435540) (lf 46731190542357)) (node (lf 1071961176664260750) (lf 900806796556959774) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1958111) (lf 1008906383364194358) (lf 1958111) (lf 1958111)) (node (lf 16980484269) (lf 747682760227078164) (lf 16980484269) (lf 16980484269))) (node (node (lf 31337759301653) (lf 918817891968114712) (lf 9076861016248450646038) (lf 31337759301653)) (node (lf 7010591510958326464662) (lf 123154967019616) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348821) (lf 9298023799943902789678) (lf 53332287348821) (lf 53332287348821)) (node (lf 1112522164304265398) (lf 138005219033120) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1006706695) (lf 3375385) (lf 118757658394704) (lf 1006706695)) (node (lf 53330676293663) (lf 1135001675037114412) (lf 1108015258624950320) (lf 53330676293663)) (node (lf 4228309039) (lf 7895918118056491204636) (lf 4228309039) (lf 4228309039)) (node (lf 16980353229) (lf 918844283602698312) (lf 16980353229) (lf 16980353229))) (node (node (lf 95118293082253) (lf 3260741) (lf 8560172030501967134728) (lf 95118293082253)) (node (lf 1044936279962468488) (lf 1008922875703066708) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12101532535098123517960) (lf 8264925058224903012382) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15906676901) (lf 738675560435449868) (lf 15906676901) (lf 15906676901))) (node (node (lf 117110136316053) (lf 3539325) (lf 738671708118220820) (lf 117110136316053)) (node (lf 16308953267) (lf 783720902826508332) (lf 16308953267) (lf 16308953267)) (node (lf 48933972369477) (lf 112161461354572) (lf 48933972369477) (lf 48933972369477)) (node (lf 1958063) (lf 85222217744406) (lf 1958063) (lf 1958063))) (node (node (lf 48932092911641) (lf 783715955829489692) (lf 118753161773088) (lf 48932092911641)) (node (lf 11511056563710617616408) (lf 7895918115857467949080) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 53332287234073) (lf 819754096684089396) (lf 53332287234073) (lf 53332287234073)) (node (lf 7852466233) (lf 1130511269750145062) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 1122313) (lf 3211553) (lf 1130533263338471512) (lf 1122313)) (node (lf 55528894341157) (lf 918833290969448500) (lf 1108004263508508752) (lf 55528894341157)) (node (lf 4362543137) (lf 9297933718055750565916) (lf 4362543137) (lf 4362543137)) (node (lf 1843297) (lf 1135019264740130892) (lf 1843297) (lf 1843297))) (node (node (lf 1215997190170861574) (lf 3473749) (lf 972854491231813644) (lf 1215997190170861574)) (node (lf 26941055082509) (lf 138546921832515) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772262603) (lf 7822320294045380313118) (lf 15772262603) (lf 15772262603)) (node (lf 1958119) (lf 1098963530625744908) (lf 1958119) (lf 1958119))) (node (node (lf 30238650327047) (lf 11275468867) (lf 1098959680724140052) (lf 30238650327047)) (node (lf 134702322573461) (lf 1008905282241953844) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704738771141) (lf 8264961094718503436332) (lf 134704738771141) (lf 134704738771141)) (node (lf 2007157) (lf 1130531059885998102) (lf 2007157) (lf 2007157))) (node (node (lf 828746454143238280) (lf 1134996726765027356) (lf 127550328799264) (lf 828746454143238280)) (node (lf 1007677) (lf 8264916047727113371672) (lf 1007677) (lf 1007677)) (node (lf 977398781112287384) (lf 963869284760207412) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 1139548161054703804) (lf 107762541953072) (lf 1139548161054703804) (lf 1139548161054703804)))))) (node (node (node (node (node (lf 90117) (lf 115457101795695841518534718) (lf 138003205521456) (lf 90117)) (node (lf 972878684850651272) (lf 774708756708950046) (lf 1108004263508508704) (lf 972878684850651272)) (node (lf 94905178124558540946620442) (lf 7084333434206809341976) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761931) (lf 8265006136212335362102) (lf 761931) (lf 761931))) (node (node (lf 1188989885655097350) (lf 3260709) (lf 1130538760896692312) (lf 1188989885655097350)) (node (lf 125905692598437) (lf 1008905283517022260) (lf 9076861061328427384936) (lf 125905692598437)) (node (lf 106115624304824) (lf 7379508363183486566428) (lf 106115624304824) (lf 106115624304824)) (node (lf 6510288929) (lf 1135023662786642004) (lf 6510288929) (lf 6510288929))) (node (node (lf 96216999387271) (lf 3424599) (lf 8707601870102859120652) (lf 96216999387271)) (node (lf 90673421238059478307651620) (lf 810731505474502680) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388921925) (lf 8265060166213724373022) (lf 44535388921925) (lf 44535388921925)) (node (lf 1908841) (lf 698140415144149006) (lf 1908841) (lf 1908841))) (node (node (lf 84023517546404981246148614) (lf 100066498052150) (lf 9003074038853966594068) (lf 84023517546404981246148614)) (node (lf 134702859460773) (lf 918834389206007862) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704470204565) (lf 864785694911365164) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852564565) (lf 1130537656955863062) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1204363) (lf 3260675) (lf 138001057972280) (lf 1204363)) (node (lf 103914386137229) (lf 1134993975838007326) (lf 1098968476817162276) (lf 103914386137229)) (node (lf 9224227824150015983770) (lf 7822284261949826400280) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827019) (lf 9298167919530025418806) (lf 1827019) (lf 1827019))) (node (node (lf 6198790635083801870468) (lf 3309873) (lf 1130538762238869612) (lf 6198790635083801870468)) (node (lf 10847144912192639614982) (lf 100066497904694) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125908377247941) (lf 7527172387765978988572) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 828747552714588168) (lf 1925349) (lf 1925349))) (node (node (lf 9731948680) (lf 3309923) (lf 828740400520101902) (lf 9731948680)) (node (lf 25841409253391) (lf 864776900026302492) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793800333) (lf 900815594260594734) (lf 121509793800333) (lf 121509793800333)) (node (lf 68726792233005) (lf 1062934733740933134) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118209782210711) (lf 711652308504789016) (lf 9002758787979561713686) (lf 118209782210711)) (node (lf 93694038668630720082395158) (lf 963882480107700300) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14967054551) (lf 8264952088618760306734) (lf 14967054551) (lf 14967054551)) (node (lf 8523800663) (lf 118755510911008) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 10000343173) (lf 3244301) (lf 1130522266879852612) (lf 10000343173)) (node (lf 86441664369572064459407374) (lf 783720904101576748) (lf 9076897053841562697766) (lf 86441664369572064459407374)) (node (lf 12685058221) (lf 954846692342661144) (lf 12685058221) (lf 12685058221)) (node (lf 6241820701) (lf 9298113881832055013440) (lf 6241820701) (lf 6241820701))) (node (node (lf 9887797112474035109892) (lf 3391803) (lf 882780298318970888) (lf 9887797112474035109892)) (node (lf 101716168335497) (lf 918844280247222339) (lf 101716168335497) (lf 101716168335497)) (node (lf 1646665) (lf 783718704742776862) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 1098963530357309448) (lf 7315693637) (lf 7315693637))) (node (node (lf 86321931657363) (lf 3342703) (lf 747678904554356756) (lf 86321931657363)) (node (lf 167130062790702) (lf 94569275457580) (lf 167130062790702) (lf 167130062790702)) (node (lf 184723389907016) (lf 1135012670488936512) (lf 184723389907016) (lf 184723389907016)) (node (lf 1957999) (lf 828743703551475732) (lf 1957999) (lf 1957999))) (node (node (lf 31337759301641) (lf 1008895936929988632) (lf 882795691481792544) (lf 31337759301641)) (node (lf 9076653868811560468630) (lf 7379400274593406222360) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288983) (lf 8265060175009817395246) (lf 6510288983) (lf 6510288983)) (node (lf 974953) (lf 90170356006948) (lf 974953) (lf 974953)))) (node (node (node (lf 2617434119) (lf 3375389) (lf 130852286480464) (lf 2617434119)) (node (lf 10625756967207516225560) (lf 819750800632234030) (lf 1062950674377605176) (lf 10625756967207516225560)) (node (lf 8523341855) (lf 783718704608559132) (lf 8523341855) (lf 8523341855)) (node (lf 8523620447) (lf 963880279876485192) (lf 8523620447) (lf 8523620447))) (node (node (lf 6346382602072256233604) (lf 3391821) (lf 8560262102494514708488) (lf 6346382602072256233604)) (node (lf 11611234443) (lf 116556688949315) (lf 11611234443) (lf 11611234443)) (node (lf 14564270217) (lf 9297969747952281223198) (lf 14564270217) (lf 14564270217)) (node (lf 7449944167) (lf 137998104920076) (lf 7449944167) (lf 7449944167))) (node (node (lf 7822122132367603810436) (lf 3506559) (lf 828743699055116308) (lf 7822122132367603810436)) (node (lf 29140480991253) (lf 918828891647868972) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762089264516544363790356) (lf 138549740421244) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 15973843176) (lf 85222217875478) (lf 15973843176) (lf 15973843176))) (node (node (lf 84628054252200188107194376) (lf 864780749122306076) (lf 101160438923296) (lf 84628054252200188107194376)) (node (lf 106115288719513) (lf 783718704340123672) (lf 106115288719513) (lf 106115288719513)) (node (lf 119311441764505) (lf 864790092957876276) (lf 119311441764505) (lf 119311441764505)) (node (lf 1024123) (lf 1044926383417786406) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 286727) (lf 1040481) (lf 138004547862576) (lf 286727)) (node (lf 1286299) (lf 810734798842003486) (lf 1108016358136594464) (lf 1286299)) (node (lf 1548443) (lf 6715425574329711493144) (lf 1548443) (lf 1548443)) (node (lf 778315) (lf 7896107283534492270646) (lf 778315) (lf 778315))) (node (node (lf 110510650499207) (lf 3211559) (lf 1130534363923857512) (lf 110510650499207)) (node (lf 99517413499013) (lf 98964502765620) (lf 99517413499013) (lf 99517413499013)) (node (lf 565315) (lf 9297969746852769595420) (lf 565315) (lf 565315)) (node (lf 123709958095064) (lf 1135030259856408672) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 11745239183) (lf 3359067) (lf 1098955282677366796) (lf 11745239183)) (node (lf 103915460010125) (lf 918817896531591192) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388872717) (lf 954849990877544478) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638241449) (lf 747682759824424974) (lf 15638241449) (lf 15638241449))) (node (node (lf 118207768879251) (lf 112159850332227) (lf 747680004065984534) (lf 118207768879251)) (node (lf 9002857885867424759956) (lf 900825488254632000) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9002984002601856041108) (lf 900814491930394668) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664576213) (lf 90168208162848) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1089541) (lf 3449251) (lf 1130531062167699512) (lf 1089541)) (node (lf 990895282651873428) (lf 95668787241006) (lf 9076861023945032040484) (lf 990895282651873428)) (node (lf 4362575901) (lf 864774699795087384) (lf 4362575901) (lf 4362575901)) (node (lf 2056403) (lf 7822320312737077985344) (lf 2056403) (lf 2056403))) (node (node (lf 7379454317793767399558) (lf 3424565) (lf 1130538762373087342) (lf 7379454317793767399558)) (node (lf 100616656707719) (lf 918839882200670272) (lf 100616656707719) (lf 100616656707719)) (node (lf 1026932878649892996) (lf 9298059818845317169180) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1990887) (lf 1130511267736879112) (lf 1990887) (lf 1990887))) (node (node (lf 12013707411) (lf 3211625) (lf 9002749776382260445198) (lf 12013707411)) (node (lf 131403384971431) (lf 1008892088102420508) (lf 131403384971431) (lf 131403384971431)) (node (lf 990904631520952460) (lf 95668786937902) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16980484331) (lf 1098963530759962638) (lf 16980484331) (lf 16980484331))) (node (node (lf 7896026205551489900690) (lf 810737553325326360) (lf 1107967979624464406) (lf 7896026205551489900690)) (node (lf 93696104730989123407757334) (lf 1008922874427998292) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16577650899) (lf 7379517380278345973806) (lf 16577650899) (lf 16577650899)) (node (lf 135805995245751) (lf 129750627352608) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 11074117765) (lf 3293455) (lf 1130533261996294212) (lf 11074117765)) (node (lf 999903581552459918) (lf 864785690951942188) (lf 1098979471933243440) (lf 999903581552459918)) (node (lf 16980091053) (lf 9298167903037351002136) (lf 16980091053) (lf 16980091053)) (node (lf 15101305045) (lf 963875881829974080) (lf 15101305045) (lf 15101305045))) (node (node (lf 95117487743115) (lf 3350935) (lf 1098953083653980168) (lf 95117487743115)) (node (lf 128105521160357) (lf 954875276826345539) (lf 128105521160357) (lf 128105521160357)) (node (lf 57730333745221) (lf 1008898686111711262) (lf 57730333745221) (lf 57730333745221)) (node (lf 6778560549) (lf 698136016963354636) (lf 6778560549) (lf 6778560549))) (node (node (lf 117108525670547) (lf 3187075) (lf 81369229426708) (lf 117108525670547)) (node (lf 3557187603) (lf 109962438246472) (lf 3557187603) (lf 3557187603)) (node (lf 102158438002440724053245970) (lf 963880282695057480) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1648378493627318318) (lf 1044920335634071572) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 31338296188949) (lf 89620399243288) (lf 91262686642208) (lf 31338296188949)) (node (lf 3825655861) (lf 702645113209454616) (lf 3825655861) (lf 3825655861)) (node (lf 53332287332425) (lf 963865986225324078) (lf 53332287332425) (lf 53332287332425)) (node (lf 7986815033) (lf 1062939682415673380) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 1122439) (lf 3490077) (lf 138005084799056) (lf 1122439)) (node (lf 417827) (lf 1008901980485607470) (lf 972885277557784644) (lf 417827)) (node (lf 12819292335) (lf 918826693429919772) (lf 12819292335) (lf 12819292335)) (node (lf 8523603999) (lf 8265096220299510841420) (lf 8523603999) (lf 8523603999))) (node (node (lf 7527046286980775231620) (lf 3178833) (lf 9002650696090946486284) (lf 7527046286980775231620)) (node (lf 8633859947400709554314) (lf 117656200593475) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595131529) (lf 9297978755151535980574) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927719) (lf 85221547048972) (lf 7449927719) (lf 7449927719))) (node (node (lf 7822230220957885309060) (lf 83572547936280) (lf 7231952420594004721684) (lf 7822230220957885309060)) (node (lf 64325255864341) (lf 94567664697388) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400518164) (lf 7084360466799689891884) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1990771) (lf 882790749182656534) (lf 1990771) (lf 1990771))) (node (node (lf 101715094462601) (lf 918820090991370268) (lf 1107986671322202144) (lf 101715094462601)) (node (lf 101716973658265) (lf 918826693161484312) (lf 101716973658265) (lf 101716973658265)) (node (lf 123709622493385) (lf 900818889976905780) (lf 123709622493385) (lf 123709622493385)) (node (lf 2056435) (lf 1071947981182058534) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1024065) (lf 135247849455643) (lf 77978150488493595035746308)) (node (lf 1286173) (lf 900809546275553310) (lf 90165322580004) (lf 1286173)) (node (lf 1564827) (lf 9297969744653746339864) (lf 1564827) (lf 1564827)) (node (lf 679963) (lf 8265060179407863906358) (lf 679963) (lf 679963))) (node (node (lf 92918464454789) (lf 3326247) (lf 1130538761970434152) (lf 92918464454789)) (node (lf 8412490009117514285188) (lf 900819985864613942) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 46734412161093) (lf 9297978754052024352796) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101296856) (lf 698139315229851656) (lf 15101296856) (lf 15101296856))) (node (node (lf 11745222791) (lf 3539291) (lf 9003056020057410568204) (lf 11745222791)) (node (lf 1062944631225090188) (lf 1134990678645768216) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344237589254090412032012) (lf 1008893186406088734) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449976939) (lf 882783600545136654) (lf 7449976939) (lf 7449976939))) (node (node (lf 100615582834823) (lf 138549405024380) (lf 82468741054486) (lf 100615582834823)) (node (lf 1499191) (lf 1135012668878323776) (lf 1499191) (lf 1499191)) (node (lf 65426915254295) (lf 8265096202707324796972) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664330421) (lf 101165472088096) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 4630585349) (lf 3178761) (lf 1130534360702631992) (lf 4630585349)) (node (lf 18144022421519) (lf 109962438402120) (lf 1098969576328527910) (lf 18144022421519)) (node (lf 8389107765) (lf 9298059816646293913624) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956932425629850) (lf 900825487046672448) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 9597722763) (lf 3359031) (lf 666607514862911496) (lf 9597722763)) (node (lf 127005875298439) (lf 963875879145463872) (lf 127005875298439) (lf 127005875298439)) (node (lf 1892553) (lf 918820094346887196) (lf 1892553) (lf 1892553)) (node (lf 1990819) (lf 972862740790706184) (lf 1990819) (lf 1990819))) (node (node (lf 15944596496403) (lf 3539307) (lf 8781623034677966864398) (lf 15944596496403)) (node (lf 855780147877691534) (lf 774706006990356510) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1062970472097415308) (lf 98967321821236) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 15906676941) (lf 698140415546802196) (lf 15906676941) (lf 15906676941))) (node (node (lf 1253401) (lf 864774695835664408) (lf 9002983967960930648086) (lf 1253401)) (node (lf 135802102669479) (lf 1135024763506229334) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577650839) (lf 819750798149206062) (lf 16577650839) (lf 16577650839)) (node (lf 135805928128694) (lf 135247849324571) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 13221798021) (lf 3162391) (lf 1130537660042870852) (lf 13221798021)) (node (lf 53328528793629) (lf 963864884029186092) (lf 1071975465952673840) (lf 53328528793629)) (node (lf 4362592303) (lf 7084261378811794538524) (lf 4362592303) (lf 4362592303)) (node (lf 14832804045) (lf 7822338331533634011208) (lf 14832804045) (lf 14832804045))) (node (node (lf 86321394720901) (lf 3178821) (lf 1098953083654111240) (lf 86321394720901)) (node (lf 1044936279962468516) (lf 112161125810252) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 48933703852041) (lf 774706005782396958) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638241445) (lf 85221546655756) (lf 15638241445) (lf 15638241445))) (node (node (lf 117108525703317) (lf 3441021) (lf 1071938082556870676) (lf 117108525703317)) (node (lf 12148170899) (lf 123156577779808) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 954875282463555660) (lf 14430134419) (lf 14430134419)) (node (lf 16040943791) (lf 1071941933398343700) (lf 16040943791) (lf 16040943791))) (node (node (lf 48932092846101) (lf 92369916755996) (lf 101158828245024) (lf 48932092846101)) (node (lf 4362543157) (lf 7084261376612771282968) (lf 4362543157) (lf 4362543157)) (node (lf 48933972287513) (lf 7084369478396991160372) (lf 48933972287513) (lf 48933972287513)) (node (lf 958521) (lf 91269867372582) (lf 958521) (lf 958521)))) (node (node (node (lf 11208417415) (lf 3440927) (lf 1044953869060997208) (lf 11208417415)) (node (lf 1466531) (lf 864790095440904244) (lf 9076843027138708570180) (lf 1466531)) (node (lf 1581121) (lf 7379472334386467536924) (lf 1581121) (lf 1581121)) (node (lf 1827031) (lf 963882478899740748) (lf 1827031) (lf 1827031))) (node (node (lf 25840603750407) (lf 3375445) (lf 828739301008474124) (lf 25840603750407)) (node (lf 59926672416811) (lf 123156242088032) (lf 59926672416811) (lf 59926672416811)) (node (lf 7181279307) (lf 8265006123018195828766) (lf 7181279307) (lf 7181279307)) (node (lf 16577798375) (lf 1062934733606715404) (lf 16577798375) (lf 16577798375))) (node (node (lf 47830836387863) (lf 86871082819614) (lf 7969876226739257507860) (lf 47830836387863)) (node (lf 93091568025198314593337364) (lf 900818891184865332) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 117112149942421) (lf 8264952087519248678956) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662515) (lf 137998776270870) (lf 16443662515) (lf 16443662515))) (node (node (lf 119307280490633) (lf 963856087936163868) (lf 1062957271447273504) (lf 119307280490633)) (node (lf 833265998702641304) (lf 6641602569237720039448) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1008925627905638600) (lf 8265096207105371308084) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 114852565098911132447113276) (lf 1130538757541249062) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 882806692436803640) (lf 1335429)) (node (lf 85837127537679366701088780) (lf 963857187447791646) (lf 972867685371740196) (lf 85837127537679366701088780)) (node (lf 2056371) (lf 8264961083723387158552) (lf 2056371) (lf 2056371)) (node (lf 1810635) (lf 9298113876334496874550) (lf 1810635) (lf 1810635))) (node (node (lf 92919001391241) (lf 3506477) (lf 1130537662727225452) (lf 92919001391241)) (node (lf 30239724199943) (lf 1008906383028650038) (lf 30239724199943) (lf 30239724199943)) (node (lf 97926681079912863791333380) (lf 7822284264148849655836) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843843) (lf 747682759421771784) (lf 843843) (lf 843843))) (node (node (lf 79724123619464) (lf 3473761) (lf 9002677718788222386190) (lf 79724123619464)) (node (lf 26941189316623) (lf 774704907478728732) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114897932) (lf 918828893258481708) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726059) (lf 972862741193359374) (lf 15906726059) (lf 15906726059))) (node (node (lf 118208171532435) (lf 9664708675) (lf 6789140491931134230550) (lf 118208171532435)) (node (lf 30239992635415) (lf 1008916277358231624) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104419557713788950) (lf 1008900882987483180) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1103514964915290292) (lf 107760394469408) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 2483200005) (lf 3293449) (lf 107762542051396) (lf 2483200005)) (node (lf 86441664234464075638292494) (lf 123156577935456) (lf 7969876236634862157862) (lf 86441664234464075638292494)) (node (lf 12953559221) (lf 918817895323631640) (lf 12953559221) (lf 12953559221)) (node (lf 8389402717) (lf 9298077853035035983936) (lf 8389402717) (lf 8389402717))) (node (node (lf 24740957888523) (lf 3522871) (lf 9002686722688942260232) (lf 24740957888523)) (node (lf 8486322024707295297670) (lf 1135012670153392192) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1892567) (lf 963856090620674076) (lf 1892567) (lf 1892567)) (node (lf 7852597349) (lf 1062934733338279944) (lf 7852597349) (lf 7852597349))) (node (node (lf 46732801155093) (lf 3162479) (lf 7231799298206673846292) (lf 46732801155093)) (node (lf 1071961176664227982) (lf 918821195066474526) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1826959) (lf 100066833449014) (lf 1826959) (lf 1826959)) (node (lf 15906480301) (lf 1130494775867523092) (lf 15906480301) (lf 15906480301))) (node (node (lf 48929945346069) (lf 954852741401444376) (lf 9003083047152732979222) (lf 48929945346069)) (node (lf 9076653869361651925158) (lf 138548129808508) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106603593) (lf 864786794422992942) (lf 48934106603593) (lf 48934106603593)) (node (lf 974965) (lf 747687708499165220) (lf 974965) (lf 974965)))) (node (node (node (lf 1543577607) (lf 3408153) (lf 138003205521488) (lf 1543577607)) (node (lf 35736342732825) (lf 1135001672419401772) (lf 1108016358136594480) (lf 35736342732825)) (node (lf 4228309023) (lf 8264852999531353325596) (lf 4228309023) (lf 4228309023)) (node (lf 14832738461) (lf 8265096218100487585864) (lf 14832738461) (lf 14832738461))) (node (node (lf 112710479126669) (lf 3293509) (lf 9076680864566774104072) (lf 112710479126669)) (node (lf 1044936279962452104) (lf 1008922871206674499) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14564270277) (lf 783713205037154334) (lf 14564270277) (lf 14564270277)) (node (lf 16443547845) (lf 747682759690207244) (lf 16443547845) (lf 16443547845))) (node (node (lf 99516339626117) (lf 3359103) (lf 8707601874500905631764) (lf 99516339626117)) (node (lf 16308920467) (lf 810742500590780460) (lf 16308920467) (lf 16308920467)) (node (lf 64327403610181) (lf 1008922876038611028) (lf 64327403610181) (lf 64327403610181)) (node (lf 16040911023) (lf 82471626735638) (lf 16040911023) (lf 16040911023))) (node (node (lf 48932092846089) (lf 810737553593761820) (lf 130849266073632) (lf 48932092846089)) (node (lf 106115288719541) (lf 8264852997332330070040) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510288921) (lf 7379562419573154644020) (lf 6510288921) (lf 6510288921)) (node (lf 860249) (lf 91269867634726) (lf 860249) (lf 860249)))) (node (node (node (lf 1188963496369373188) (lf 3244321) (lf 1071975468972752984) (lf 1188963496369373188)) (node (lf 10773132750418740527108) (lf 954862087988478004) (lf 1108013059601662032) (lf 10773132750418740527108)) (node (lf 4362477601) (lf 774704906270769180) (lf 4362477601) (lf 4362477601)) (node (lf 6510338129) (lf 8265105231896812109908) (lf 6510338129) (lf 6510338129))) (node (node (lf 87420906365067) (lf 3490133) (lf 1044912086343483404) (lf 87420906365067)) (node (lf 59926672416805) (lf 702645114417414168) (lf 59926672416805) (lf 59926672416805)) (node (lf 13758980235) (lf 7896107270340352737310) (lf 13758980235) (lf 13758980235)) (node (lf 16040911015) (lf 1130537656284774412) (lf 16040911015) (lf 16040911015))) (node (node (lf 47830836371463) (lf 94568939913260) (lf 8707836061681529323540) (lf 47830836371463)) (node (lf 103916265447589) (lf 1135006071808557108) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311307415701) (lf 819749698637578284) (lf 119311307415701) (lf 119311307415701)) (node (lf 7852679253) (lf 1062934734277804054) (lf 7852679253) (lf 7852679253))) (node (node (lf 972861642219094152) (lf 1134992876326379548) (lf 129749620490272) (lf 972861642219094152)) (node (lf 516147) (lf 9297933715856727310360) (lf 516147) (lf 516147)) (node (lf 1008925627905540248) (lf 9298167918430513791028) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1139548161054572732) (lf 138001863180336) (lf 1139548161054572732) (lf 1139548161054572732)))))) (node (node (node (node (node (lf 155653) (lf 1040509) (lf 127553751547952) (lf 155653)) (node (lf 1269787) (lf 774706001822973982) (lf 1099005860212703264) (lf 1269787)) (node (lf 1564861) (lf 8264925054926368129048) (lf 1564861) (lf 1564861)) (node (lf 1007709) (lf 9298023804341949300790) (lf 1007709) (lf 1007709))) (node (node (lf 1188989885655097348) (lf 3309861) (lf 1062977065811017832) (lf 1188989885655097348)) (node (lf 99517145063557) (lf 1008905279020490804) (lf 9076870070726705397868) (lf 99517145063557)) (node (lf 12953567420) (lf 7527082315773431414812) (lf 12953567420) (lf 12953567420)) (node (lf 6510223393) (lf 9298167937122211463254) (lf 6510223393) (lf 6510223393))) (node (node (lf 9731956871) (lf 3473751) (lf 9002749775282748817420) (lf 9731956871)) (node (lf 90673421238059478307651596) (lf 819738704729260056) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 42336231399437) (lf 918821193858514974) (lf 42336231399437) (lf 42336231399437)) (node (lf 1621353597059760200) (lf 1130485979371716622) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 84023517546408279848181766) (lf 105564056191040) (lf 9076861015148939018260) (lf 84023517546408279848181766)) (node (lf 134702322458773) (lf 1008906381753581622) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406084) (lf 7527172396562072010796) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852564533) (lf 1107970730551590934) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1335435) (lf 3293443) (lf 972878684984377400) (lf 1335435)) (node (lf 121506572181645) (lf 89620801896478) (lf 1107975676206120996) (lf 121506572181645)) (node (lf 1548349) (lf 7896071238244798824472) (lf 1548349) (lf 1548349)) (node (lf 2056415) (lf 1008906380545622070) (lf 2056415) (lf 2056415))) (node (node (lf 7379382255801213173892) (lf 3309875) (lf 1099009161364930670) (lf 7379382255801213173892)) (node (lf 100617059377319) (lf 900825489529700416) (lf 100617059377319) (lf 100617059377319)) (node (lf 117111747289221) (lf 7822320292945868685340) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 1130504670667014152) (lf 1990885) (lf 1990885))) (node (node (lf 9731932296) (lf 3342691) (lf 882783596853854222) (lf 9731932296)) (node (lf 34637770711055) (lf 900805697045331996) (lf 34637770711055) (lf 34637770711055)) (node (lf 130305886822541) (lf 918829992770109486) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429788191944845590604) (lf 1130533258372415502) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 118209782145159) (lf 92369916723224) (lf 9076545764274534137878) (lf 118209782145159)) (node (lf 93696104730989123407855654) (lf 1008918476381487180) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16577667287) (lf 9297969756748374245422) (lf 16577667287) (lf 16577667287)) (node (lf 8523800631) (lf 127553751547936) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 11074084997) (lf 3162383) (lf 1044942876092203076) (lf 11074084997)) (node (lf 855771350710796430) (lf 810742501865848876) (lf 882806686598234160) (lf 855771350710796430)) (node (lf 12685058205) (lf 8265105198911463276568) (lf 12685058205) (lf 12685058205)) (node (lf 8389369933) (lf 954868682575216704) (lf 8389369933) (lf 8389369933))) (node (node (lf 9887797121270128132100) (lf 3440955) (lf 74772159660040) (lf 9887797121270128132100)) (node (lf 128105521160359) (lf 1008916278633300040) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933703852101) (lf 810740302507048990) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315693605) (lf 1130537656016338952) (lf 7315693605) (lf 7315693605))) (node (node (lf 99516071190675) (lf 3482023) (lf 81367081943060) (lf 99516071190675)) (node (lf 167130062790700) (lf 95668787085358) (lf 167130062790700) (lf 167130062790700)) (node (lf 184724396580936) (lf 105564391587904) (lf 184724396580936) (lf 184724396580936)) (node (lf 69826438324271) (lf 882790749048438804) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 48929945346057) (lf 1008889885857701912) (lf 90165322481696) (lf 48929945346057)) (node (lf 1515577) (lf 7526974227183351070744) (lf 1515577) (lf 1515577)) (node (lf 53332287348761) (lf 9298077843139431333934) (lf 53332287348761) (lf 53332287348761)) (node (lf 974937) (lf 137999715794980) (lf 974937) (lf 974937)))) (node (node (node (lf 9597689991) (lf 3391773) (lf 138004682096720) (lf 9597689991)) (node (lf 10625756967207516209176) (lf 864786796906020910) (lf 9076770962947600744504) (lf 10625756967207516209176)) (node (lf 12953575607) (lf 819747501627588636) (lf 12953575607) (lf 12953575607)) (node (lf 6510338079) (lf 9298167929425630068808) (lf 6510338079) (lf 6510338079))) (node (node (lf 7526974222789667537028) (lf 3440973) (lf 9076842994153359736840) (lf 7526974222789667537028)) (node (lf 15772000427) (lf 1008923970718318659) (lf 15772000427) (lf 15772000427)) (node (lf 15638012041) (lf 810734802801426462) (lf 15638012041) (lf 15638012041)) (node (lf 7986815079) (lf 828747552983023628) (lf 7986815079) (lf 7986815079))) (node (node (lf 7822230220957885309074) (lf 3539327) (lf 1044916484390125588) (lf 7822230220957885309074)) (node (lf 64324987412517) (lf 954857688666898476) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632852) (lf 6641611587432091074604) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1949932) (lf 82471626866710) (lf 1949932) (lf 1949932))) (node (node (lf 84122774184073) (lf 864776894858919964) (lf 972878680487821344) (lf 84122774184073)) (node (lf 101717107875993) (lf 819747501359153176) (lf 101717107875993) (lf 101717107875993)) (node (lf 123709622509769) (lf 7822320306140008218676) (lf 123709622509769) (lf 123709622509769)) (node (lf 1040507) (lf 1130531060959739942) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 548871) (lf 1040449) (lf 130852286480432) (lf 548871)) (node (lf 1302683) (lf 819744752982736926) (lf 1108019656671526944) (lf 1302683)) (node (lf 2056381) (lf 7084360455804573614104) (lf 2056381) (lf 2056381)) (node (lf 778267) (lf 8265042165009354391606) (lf 778267) (lf 778267))) (node (node (lf 92919001325703) (lf 3227943) (lf 1099005862830047336) (lf 92919001325703)) (node (lf 125906229502117) (lf 864791194952532022) (lf 125906229502117) (lf 125906229502117)) (node (lf 614467) (lf 810733703289798684) (lf 614467) (lf 614467)) (node (lf 123709958095064) (lf 698134917183275016) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 10671480971) (lf 3391835) (lf 7231952416195958210572) (lf 10671480971)) (node (lf 130303739076749) (lf 954846693550620696) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162573) (lf 8265105202209998159902) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638012073) (lf 85221681004558) (lf 15638012073) (lf 15638012073))) (node (node (lf 87421443301511) (lf 116557896908867) (lf 82466593570838) (lf 87421443301511)) (node (lf 9002839869819446395028) (lf 918839886764146752) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002017000365523092) (lf 7822338316140471222316) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664576181) (lf 91269867290656) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 872488965) (lf 3514795) (lf 1062950677531951160) (lf 872488965)) (node (lf 990895282651873420) (lf 98967322124340) (lf 9003083054849314373668) (lf 990895282651873420)) (node (lf 8389140541) (lf 7527172385566955733016) (lf 8389140541) (lf 8389140541)) (node (lf 1728667) (lf 7896107289032050409536) (lf 1728667) (lf 1728667))) (node (node (lf 7379454317793767399556) (lf 3473717) (lf 1130538762775740532) (lf 7379454317793767399556)) (node (lf 127004935774343) (lf 954868685058244672) (lf 127004935774343) (lf 127004935774343)) (node (lf 1026937276696404100) (lf 900805695837372444) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1892515) (lf 85221278613512) (lf 1892515) (lf 1892515))) (node (node (lf 14161191059) (lf 3228009) (lf 7969741115451901263886) (lf 14161191059)) (node (lf 105015105872015) (lf 1134992877669023772) (lf 105015105872015) (lf 105015105872015)) (node (lf 1062962225558880396) (lf 900818892795478068) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906726093) (lf 1130537656418992142) (lf 15906726093) (lf 15906726093))) (node (node (lf 7896026202252887867526) (lf 810731500307120152) (lf 9076626829067826954262) (lf 7896026202252887867526)) (node (lf 101717107957927) (lf 1135023663994601556) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430134423) (lf 7896026214343152943150) (lf 14430134423) (lf 14430134423)) (node (lf 135805189939383) (lf 138004547862560) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 13221601413) (lf 3326223) (lf 1071964473856475204) (lf 13221601413)) (node (lf 8191210140077751713934) (lf 900814488306475052) (lf 1107986671322202160) (lf 8191210140077751713934)) (node (lf 16980091037) (lf 1008889887871205400) (lf 16980091037) (lf 16980091037)) (node (lf 15101305037) (lf 9298167925027583557696) (lf 15101305037) (lf 15101305037))) (node (node (lf 112709673787531) (lf 3375425) (lf 1107960283042938888) (lf 112709673787531)) (node (lf 128104447385737) (lf 963882476215304259) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933166948361) (lf 92369580965918) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906709733) (lf 698139315498287116) (lf 15906709733) (lf 15906709733))) (node (node (lf 117110136283283) (lf 3219847) (lf 972858889278324756) (lf 117110136283283)) (node (lf 7717953587) (lf 112161461502028) (lf 7717953587) (lf 7717953587)) (node (lf 14430150867) (lf 1008916278968844360) (lf 14430150867) (lf 14430150867)) (node (lf 1648386740300103726) (lf 1130531059751780372) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 48930482233365) (lf 83571339976728) (lf 828753594659684384) (lf 48930482233365)) (node (lf 4362543159) (lf 756691609017630744) (lf 4362543159) (lf 4362543159)) (node (lf 6510288981) (lf 9298167915131978907694) (lf 6510288981) (lf 6510288981)) (node (lf 7986683961) (lf 1071946881670430756) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 10134610055) (lf 3522845) (lf 135250333057104) (lf 10134610055)) (node (lf 1351843) (lf 1135002774548742190) (lf 1044942872669454404) (lf 1351843)) (node (lf 12819292319) (lf 954855490448949276) (lf 12819292319) (lf 12819292319)) (node (lf 15101321431) (lf 9298113888429124780108) (lf 15101321431) (lf 15101321431))) (node (node (lf 7527046286980976582788) (lf 3244369) (lf 666609712812425228) (lf 7527046286980976582788)) (node (lf 1417261) (lf 1135030259721961507) (lf 1417261) (lf 1417261)) (node (lf 128107668906121) (lf 819742002056183838) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986798631) (lf 972862741059141644) (lf 7986798631) (lf 7986798631))) (node (node (lf 1237015) (lf 89620667826204) (lf 7969822183543728963604) (lf 1237015)) (node (lf 64324987297813) (lf 864786795630952494) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307530437) (lf 7379508371979579588652) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986913395) (lf 882787998591647766) (lf 7986913395) (lf 7986913395))) (node (node (lf 119307280507017) (lf 954852741669879836) (lf 107757508788256) (lf 119307280507017)) (node (lf 106115288604825) (lf 1008898685709058072) (lf 106115288604825) (lf 106115288604825)) (node (lf 123709622493337) (lf 7822338320538517733428) (lf 123709622493337) (lf 123709622493337)) (node (lf 2056427) (lf 1098969578946330662) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1106053) (lf 8389402689) (lf 135250333057072) (lf 1106053)) (node (lf 18143888187405) (lf 918823944785068062) (lf 1098968476816900132) (lf 18143888187405)) (node (lf 2056383) (lf 810731504266543128) (lf 2056383) (lf 2056383)) (node (lf 104576584825608356753915930) (lf 9298077847537477845046) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 110510650499205) (lf 3375405) (lf 1071986464089030764) (lf 110510650499205)) (node (lf 8412526037914533249156) (lf 954863182198366262) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 46734412128261) (lf 819740902544556060) (lf 46734412128261) (lf 46734412128261)) (node (lf 843877) (lf 698140414741495816) (lf 843877) (lf 843877))) (node (node (lf 11745353871) (lf 3318163) (lf 9003074034455920082956) (lf 11745353871)) (node (lf 1062952877763674252) (lf 83572548419608) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100344827885064449117683724) (lf 1134993975972691998) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 109412288176133265261412394) (lf 1130511268139532302) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 118207768879239) (lf 138548129792067) (lf 972859988789952534) (lf 118207768879239)) (node (lf 31339772698647) (lf 105562780975168) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104422856315822162) (lf 954857687458938924) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1135041812513980628) (lf 101163324604448) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 1409392645) (lf 3211529) (lf 1130537659237564472) (lf 1409392645)) (node (lf 34636696838159) (lf 112161461657676) (lf 1107976775717486630) (lf 34636696838159)) (node (lf 4094009373) (lf 900803496814116888) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 7822338327135587500096) (lf 1810525) (lf 1810525))) (node (node (lf 11476770955) (lf 3408183) (lf 9002677715489687502856) (lf 11476770955)) (node (lf 6715398561535624495238) (lf 1008911880586788928) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1646727) (lf 8265096193911231774748) (lf 1646727) (lf 1646727)) (node (lf 1089999768121016482) (lf 1130522262853320712) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 46731190509587) (lf 3195245) (lf 9076861011850404134926) (lf 46731190509587)) (node (lf 1071961176664260774) (lf 783713206245113886) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1958091) (lf 900819992307105846) (lf 1958091) (lf 1958091)) (node (lf 15906676909) (lf 85222083526676) (lf 15906676909) (lf 15906676909))) (node (node (lf 18143619768341) (lf 900809545872900120) (lf 9076770944255903072278) (lf 18143619768341)) (node (lf 135802102669463) (lf 117657408880726) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571222) (lf 7527136368864564609070) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1112522164304265398) (lf 135250333057056) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 7231862348606289805445) (lf 3227927) (lf 1107993270875504708) (lf 7231862348606289805445)) (node (lf 35736342749209) (lf 1008900885470511148) (lf 1099005860212703280) (lf 35736342749209)) (node (lf 4362592287) (lf 7379409283991684235292) (lf 4362592287) (lf 4362592287)) (node (lf 16980353237) (lf 8265060189303468556360) (lf 16980353237) (lf 16980353237))) (node (node (lf 95117487743109) (lf 3195205) (lf 882780299124572168) (lf 95117487743109)) (node (lf 1044928033423917192) (lf 112158642372675) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729796874249) (lf 6715398556030482104350) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443613413) (lf 76974068596748) (lf 16443613413) (lf 16443613413))) (node (node (lf 99516071190661) (lf 3473789) (lf 1098959680723746836) (lf 99516071190661)) (node (lf 16308936883) (lf 138549740568700) (lf 16308936883) (lf 16308936883)) (node (lf 16309182611) (lf 1008918477992099916) (lf 16309182611) (lf 16309182611)) (node (lf 1958119) (lf 1130534358286712852) (lf 1958119) (lf 1958119))) (node (node (lf 31338296188937) (lf 92369446264860) (lf 107756703318048) (lf 31338296188937)) (node (lf 3825639449) (lf 7379409281792660979736) (lf 3825639449) (lf 3825639449)) (node (lf 5973385241) (lf 7527091336166825705524) (lf 5973385241) (lf 5973385241)) (node (lf 7852597337) (lf 1130504672680280102) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 1237127) (lf 3490079) (lf 1130531064315183192) (lf 1237127)) (node (lf 1351717) (lf 864790088998453300) (lf 9076861041537218084932) (lf 1351717)) (node (lf 35737953509409) (lf 7527046286976412385308) (lf 35737953509409) (lf 35737953509409)) (node (lf 14967038111) (lf 9298167931624653324364) (lf 14967038111) (lf 14967038111))) (node (node (lf 9961448981879698046982) (lf 3391829) (lf 882782497342226444) (lf 9961448981879698046982)) (node (lf 24741897609229) (lf 123153758814275) (lf 24741897609229) (lf 24741897609229)) (node (lf 5167996939) (lf 9298023791147809767454) (lf 5167996939) (lf 5167996939)) (node (lf 1908967) (lf 1071941932861472780) (lf 1908967) (lf 1908967))) (node (node (lf 47832447000599) (lf 11275468835) (lf 9002893894868871446548) (lf 47832447000599)) (node (lf 93091568025196665124454420) (lf 918833289694380084) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 121510599237829) (lf 810742499382820908) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577880275) (lf 1130522263792844822) (lf 16577880275) (lf 16577880275))) (node (node (lf 119309428007061) (lf 1008895937198424092) (lf 1098986069003108384) (lf 119309428007061)) (node (lf 864792845495894168) (lf 7379472332187444281368) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 8265118743802991411352) (lf 954862085505450036) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 139104664527069) (lf 101165472088112) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 1138823) (lf 3195139) (lf 1130511270958104632) (lf 1138823)) (node (lf 85837127663781805736280084) (lf 1008895937332641822) (lf 1044925280483409956) (lf 85837127663781805736280084)) (node (lf 1400987) (lf 9297978751853001097240) (lf 1400987) (lf 1400987)) (node (lf 2056413) (lf 954863185017077814) (lf 2056413) (lf 2056413))) (node (node (lf 110511187435657) (lf 3178801) (lf 1108015258624950299) (lf 110511187435657)) (node (lf 10846928735012479320070) (lf 1008906378532118582) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926681115941660810297348) (lf 8265006121918684200988) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876579) (lf 1130494775062216712) (lf 876579) (lf 876579))) (node (node (lf 79724123619464) (lf 3514795) (lf 675618011578810382) (lf 79724123619464)) (node (lf 61026184060967) (lf 783712106733486108) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886871749) (lf 1008900885806055468) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224444023324234301610) (lf 1130522263255973902) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 118209782145171) (lf 734172511369134104) (lf 738672807629848598) (lf 118209782145171)) (node (lf 65424633258023) (lf 1135017066924834888) (lf 65424633258023) (lf 65424633258023)) (node (lf 12618104422856315822102) (lf 1135001672554086444) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 1135041811574325428) (lf 138001863180320) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 4630683653) (lf 3326217) (lf 138001863278660) (lf 4630683653)) (node (lf 86441664369572614550798358) (lf 123156577386563) (lf 8781623047872106397734) (lf 86441664369572614550798358)) (node (lf 12953559213) (lf 7896161310237346398232) (lf 12953559213) (lf 12953559213)) (node (lf 6510321693) (lf 918839885556187200) (lf 6510321693) (lf 6510321693))) (node (node (lf 42333143932939) (lf 3178809) (lf 738665108095631368) (lf 42333143932939)) (node (lf 101716168335525) (lf 1135012667535679552) (lf 101716168335525) (lf 101716168335525)) (node (lf 1761415) (lf 9298167905236374257692) (lf 1761415) (lf 1761415)) (node (lf 7047258181) (lf 1130533257969762312) (lf 7047258181) (lf 7047258181))) (node (node (lf 46732801187861) (lf 3211631) (lf 675621313334919188) (lf 46732801187861)) (node (lf 35737416622125) (lf 1008893187614048286) (lf 35737416622125) (lf 35737416622125)) (node (lf 1958031) (lf 900825489865244736) (lf 1958031) (lf 1958031)) (node (lf 139104127590573) (lf 85222083657748) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 18143619768329) (lf 954846689523949592) (lf 9076897045045469675542) (lf 18143619768329)) (node (lf 9076653869361651925142) (lf 5829873772398985314328) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401685) (lf 8265042160611307880494) (lf 5973401685) (lf 5973401685)) (node (lf 7986913385) (lf 90170355744804) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 2617319431) (lf 3424537) (lf 127553751547984) (lf 2617319431)) (node (lf 53328528777241) (lf 94568939765804) (lf 1108019656671526960) (lf 53328528777241)) (node (lf 8523341879) (lf 9297870667660967264284) (lf 8523341879) (lf 8523341879)) (node (lf 16980353181) (lf 9298113886230101524552) (lf 16980353181) (lf 16980353181))) (node (node (lf 112711552868493) (lf 3342661) (lf 972852292208951304) (lf 112711552868493)) (node (lf 3154485291) (lf 1135023665269669972) (lf 3154485291) (lf 3154485291)) (node (lf 15638012101) (lf 7379508364282998194206) (lf 15638012101) (lf 15638012101)) (node (lf 16443547813) (lf 1130494775330652172) (lf 16443547813) (lf 16443547813))) (node (node (lf 117108525670533) (lf 3383707) (lf 9002749779680795328532) (lf 117108525670533)) (node (lf 8929043885775664726162) (lf 819749699845537836) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48933972254741) (lf 117659019493462) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040960233) (lf 137998775877654) (lf 16040960233) (lf 16040960233))) (node (node (lf 84628054252200188107210772) (lf 810733699330375708) (lf 134148203610144) (lf 84628054252200188107210772)) (node (lf 101717107974313) (lf 9297870665461944008728) (lf 101717107974313) (lf 101717107974313)) (node (lf 5973286937) (lf 7822284277342989189172) (lf 5973286937) (lf 5973286937)) (node (lf 860217) (lf 137999850012710) (lf 860217) (lf 860217)))) (node (node (node (lf 9740205143286557491204) (lf 3178789) (lf 1130537661385048152) (lf 9740205143286557491204)) (node (lf 10773348923200854310916) (lf 954862082686738484) (lf 1108015258624950352) (lf 10773348923200854310916)) (node (lf 96716463925156082222497824) (lf 6715398554930970476572) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 6510321697) (lf 963886876946251860) (lf 6510321697) (lf 6510321697))) (node (node (lf 96216999387275) (lf 3539285) (lf 1062926485121400844) (lf 96216999387275)) (node (lf 59926672416781) (lf 711652313672171544) (lf 59926672416781) (lf 59926672416781)) (node (lf 1925323) (lf 8265042151815214858270) (lf 1925323) (lf 1925323)) (node (lf 2023655) (lf 1107970729880502284) (lf 2023655) (lf 2023655))) (node (node (lf 47832447049751) (lf 94567664214060) (lf 9002983966861419020308) (lf 47832447049751)) (node (lf 101716973625493) (lf 98965711208500) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771093) (lf 7527136367765052981292) (lf 134704738771093) (lf 134704738771093)) (node (lf 7852679221) (lf 1130533258909286422) (lf 7852679221) (lf 7852679221))) (node (node (lf 972878684850667668) (lf 89620667678748) (lf 134148203872288) (lf 972878684850667668)) (node (lf 1007679) (lf 774702707247513624) (lf 1007679) (lf 1007679)) (node (lf 1008925627771322520) (lf 1008905281033994292) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 1139548160517701820) (lf 10402529328) (lf 1139548160517701820) (lf 1139548160517701820)))))) (node (node (node (node (node (lf 90119) (lf 8523849825) (lf 138004279394352) (lf 90119)) (node (lf 237595) (lf 783715955963707422) (lf 1108013059601661984) (lf 237595)) (node (lf 1548467) (lf 9297942723055982067736) (lf 1548467) (lf 1548467)) (node (lf 761883) (lf 864791192469504054) (lf 761883) (lf 761883))) (node (node (lf 84122371432583) (lf 3326245) (lf 1130533264412213352) (lf 84122371432583)) (node (lf 125906229469349) (lf 1135006073083625524) (lf 9076897092324469669996) (lf 125906229469349)) (node (lf 12953567416) (lf 7822230220953321111580) (lf 12953567416) (lf 12953567416)) (node (lf 106389051217826615441096736) (lf 1008923972731666518) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 96217938927759) (lf 3490135) (lf 9002758782482003574796) (lf 96217938927759)) (node (lf 90673421238057828838834188) (lf 864774701003046936) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 51132727140421) (lf 8265096195010743402526) (lf 51132727140421) (lf 51132727140421)) (node (lf 15638257865) (lf 85221680873486) (lf 15638257865) (lf 15638257865))) (node (node (lf 87421443301523) (lf 105562780491840) (lf 9003083046053221351444) (lf 87421443301523)) (node (lf 6936804533563976614036) (lf 1135007171320184886) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8117540287063797563540) (lf 8265042159511796252716) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852433461) (lf 1130538756467507222) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1335443) (lf 3326211) (lf 1130522266074546232) (lf 1335443)) (node (lf 846763051944411276) (lf 86869874860062) (lf 9003056033251550101540) (lf 846763051944411276)) (node (lf 4362575925) (lf 8265006119719660945432) (lf 4362575925) (lf 4362575925)) (node (lf 1826971) (lf 1135007170112225334) (lf 1826971) (lf 1826971))) (node (node (lf 7379454313395251101828) (lf 3375413) (lf 1130537662861443182) (lf 7379454313395251101828)) (node (lf 96218610196615) (lf 900825483422752832) (lf 96218610196615) (lf 96218610196615)) (node (lf 1026937276964864197) (lf 7896107269240841109532) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1876131) (lf 882780298318929928) (lf 1876131) (lf 1876131))) (node (node (lf 1543675923) (lf 3539303) (lf 1107963581577822222) (lf 1543675923)) (node (lf 61026049777679) (lf 918820095554846748) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629901) (lf 963865989043896366) (lf 130306960629901) (lf 130306960629901)) (node (lf 13429720636300764741676) (lf 1071941932995690510) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 6715326495144419672198) (lf 774708756306296856) (lf 828744798566744086) (lf 6715326495144419672198)) (node (lf 93696104730989123407855638) (lf 1135019265948090444) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384919) (lf 810743598894448686) (lf 14564384919) (lf 14564384919)) (node (lf 7986667575) (lf 138004279394336) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 13221568645) (lf 3211535) (lf 1130531062973005892) (lf 13221568645)) (node (lf 999886538786652302) (lf 810742495423397932) (lf 101160438923312) (lf 999886538786652302)) (node (lf 16980091061) (lf 9298122867041077215256) (lf 16980091061) (lf 16980091061)) (node (lf 6241755165) (lf 8265105220901695832128) (lf 6241755165) (lf 6241755165))) (node (node (lf 9887797121271134789636) (lf 3506491) (lf 1044909887320227848) (lf 9887797121271134789636)) (node (lf 128104447402121) (lf 1008916274136809539) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874309) (lf 864783498035593246) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564549) (lf 1107970729612066824) (lf 7852564549) (lf 7852564549))) (node (node (lf 117108257235091) (lf 3252619) (lf 828743699054985236) (lf 117108257235091)) (node (lf 1466419) (lf 98967321968692) (lf 1466419) (lf 1466419)) (node (lf 1513262256791060552) (lf 918844286421270600) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 69826438291503) (lf 85222083919892) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 48932092846103) (lf 1134996726496591896) (lf 1098968476816801824) (lf 48932092846103)) (node (lf 35737953558581) (lf 8264843990133075312664) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973401673) (lf 918829989951537198) (lf 5973401673) (lf 5973401673)) (node (lf 974905) (lf 972867689868099620) (lf 974905) (lf 974905)))) (node (node (node (lf 10134560903) (lf 3440925) (lf 134148203872283) (lf 10134560903)) (node (lf 303139) (lf 900815593925050414) (lf 9076861034940148318264) (lf 303139)) (node (lf 12953575599) (lf 864783497901375516) (lf 12953575599) (lf 12953575599)) (node (lf 8523604055) (lf 1008916276150272072) (lf 8523604055) (lf 8523604055))) (node (node (lf 7527046280383705464964) (lf 3457357) (lf 9003074032256896827400) (lf 7527046280383705464964)) (node (lf 11745452171) (lf 1135024764781297750) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906181) (lf 7379517371482252951582) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274535) (lf 1130504670935449612) (lf 7047274535) (lf 7047274535))) (node (node (lf 7822230218758660702340) (lf 83572547674136) (lf 1062930883168043028) (lf 7822230218758660702340)) (node (lf 31339638464533) (lf 1008900884195442732) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974708232082422267924) (lf 7527055302971760164908) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1949928) (lf 828744803063103510) (lf 1949928) (lf 1949928))) (node (node (lf 101715094462613) (lf 900809546141335580) (lf 1062950674377408544) (lf 101715094462613)) (node (lf 106115288703145) (lf 864783497632940056) (lf 106115288703145) (lf 106115288703145)) (node (lf 123709622509721) (lf 8265042163909842763828) (lf 123709622509721) (lf 123709622509721)) (node (lf 1007723) (lf 1062940781927301158) (lf 1007723) (lf 1007723))))) (node (node (node (node (lf 286731) (lf 8523620417) (lf 134150821412912) (lf 286731)) (node (lf 1269907) (lf 864780749256523806) (lf 747687703466000420) (lf 1269907)) (node (lf 1564851) (lf 7379508360984463310872) (lf 1564851) (lf 1564851)) (node (lf 680011) (lf 9298059833138968330294) (lf 680011) (lf 680011))) (node (node (lf 110511187370119) (lf 3260711) (lf 1130537662458789992) (lf 110511187370119)) (node (lf 6641602578041397330052) (lf 864791188510081078) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 680003) (lf 7379517370382741323804) (lf 680003) (lf 680003)) (node (lf 15101313244) (lf 1130480481410842632) (lf 15101313244) (lf 15101313244))) (node (node (lf 11745222795) (lf 3440987) (lf 828739302619283468) (lf 11745222795)) (node (lf 846771849111306380) (lf 963853892805378072) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928551661581) (lf 963857190132301854) (lf 59928551661581) (lf 59928551661581)) (node (lf 1049465172316979368) (lf 1130504671069667342) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 100615985504407) (lf 117657408553027) (lf 828744798566613014) (lf 100615985504407)) (node (lf 9002857884217955877012) (lf 963875883037933632) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834291348) (lf 8265060173910305767468) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139104664461525) (lf 137999849668640) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 1130533261190987832) (lf 1409359877)) (node (lf 8117414155484147122316) (lf 100066833752118) (lf 828753594659766310) (lf 8117414155484147122316)) (node (lf 4094074925) (lf 7822320290746845429784) (lf 4094074925) (lf 4094074925)) (node (lf 2056395) (lf 8265042170506912530496) (lf 2056395) (lf 2056395))) (node (node (lf 1138699) (lf 3506485) (lf 6789032397843495747592) (lf 1138699)) (node (lf 100617059360903) (lf 954868679756505152) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026937276964839556) (lf 7822338307344378200092) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1990891) (lf 137997836746760) (lf 1990891) (lf 1990891))) (node (node (lf 7748434236364146507923) (lf 3309929) (lf 972855590743572494) (lf 7748434236364146507923)) (node (lf 131404458746023) (lf 85771571675164) (lf 131404458746023) (lf 131404458746023)) (node (lf 1062970472097464460) (lf 954862088324022324) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15906726061) (lf 1107970730014720014) (lf 15906726061) (lf 15906726061))) (node (node (lf 7896026205551489900678) (lf 819744752580083736) (lf 9002893895968383074326) (lf 7896026205551489900678)) (node (lf 105015777091751) (lf 116557897252948) (lf 105015777091751) (lf 105015777091751)) (node (lf 16577716439) (lf 8264961095818015064110) (lf 16577716439) (lf 16577716439)) (node (lf 135805928259798) (lf 130852286480416) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 11074183301) (lf 3195157) (lf 1130534361507938372) (lf 11074183301)) (node (lf 18144022470681) (lf 918828892922937388) (lf 1098986069003108400) (lf 18144022470681)) (node (lf 1564735) (lf 1134990677437808664) (lf 1564735) (lf 1564735)) (node (lf 16980386013) (lf 1008911878103760960) (lf 16980386013) (lf 16980386013))) (node (node (lf 95118293049483) (lf 3408193) (lf 738665111048454152) (lf 95118293049483)) (node (lf 128105521160329) (lf 1008918473160097859) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259970569) (lf 7379472335485979164702) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 1130484879725854732) (lf 16443580645) (lf 16443580645))) (node (node (lf 86321931657349) (lf 3375485) (lf 1044916484389994516) (lf 86321931657349)) (node (lf 92487031301390908245950482) (lf 116559508013140) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16309199059) (lf 1135017068535447624) (lf 16309199059) (lf 16309199059)) (node (lf 1648386740300070958) (lf 1062934734143586324) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 31337759285257) (lf 734173611149213724) (lf 1071947978161569824) (lf 31337759285257)) (node (lf 3825655833) (lf 6346391613663047041048) (lf 3825655833) (lf 3825655833)) (node (lf 53332287332377) (lf 1008901982499110958) (lf 53332287332377) (lf 53332287332377)) (node (lf 958569) (lf 1098968479434702884) (lf 958569) (lf 958569)))) (node (node (node (lf 11208351879) (lf 3359007) (lf 138005219033168) (lf 11208351879)) (node (lf 1368227) (lf 95668451393582) (lf 1107993268392165444) (lf 1368227)) (node (lf 12819226783) (lf 1008898685977493532) (lf 12819226783) (lf 12819226783)) (node (lf 1843423) (lf 954875279644983372) (lf 1843423) (lf 1843423))) (node (node (lf 1171471) (lf 3293521) (lf 8707529812508821061644) (lf 1171471)) (node (lf 26941055131685) (lf 1135030262339436640) (lf 26941055131685) (lf 26941055131685)) (node (lf 1044953874296242312) (lf 7379562407478526738462) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 13208400242012188368934) (lf 1044920335097200652) (lf 13208400242012188368934) (lf 13208400242012188368934))) (node (node (lf 17044108140563) (lf 85771571191836) (lf 9002839851673342902292) (lf 17044108140563)) (node (lf 93089501971846011145191444) (lf 1008901983707070510) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311307530389) (lf 7527082324569524437036) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577896691) (lf 1130511268676403222) (lf 16577896691) (lf 16577896691))) (node (node (lf 119309428007063) (lf 954848888547205148) (lf 972885277557686304) (lf 119309428007063)) (node (lf 864792845495992488) (lf 1134999475275661336) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 119311307448473) (lf 8265060178308352278580) (lf 119311307448473) (lf 119311307448473)) (node (lf 2072701) (lf 1130537658029604902) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1138821) (lf 794689) (lf 135248185573424) (lf 1138821)) (node (lf 51129505521685) (lf 918821190502998046) (lf 828752496758816804) (lf 51129505521685)) (node (lf 1466539) (lf 7084369463003828371480) (lf 1466539) (lf 1466539)) (node (lf 1827037) (lf 918834387998048310) (lf 1827037) (lf 1827037))) (node (node (lf 92919001325701) (lf 3391789) (lf 1130534364192292972) (lf 92919001325701)) (node (lf 8412526040113556504708) (lf 963870381587324982) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943860034904130) (lf 7379562406379015110684) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 876645) (lf 85221278220296) (lf 876645) (lf 876645))) (node (node (lf 6420178585566483398790) (lf 3375457) (lf 9076861010750892507148) (lf 6420178585566483398790)) (node (lf 1062952877763625100) (lf 711654512695427100) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100344827939109294114947084) (lf 783720904437121068) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960235) (lf 85221681266702) (lf 16040960235) (lf 16040960235))) (node (node (lf 118209782161559) (lf 9664708643) (lf 1071939182068498454) (lf 118209782161559)) (node (lf 65424767508519) (lf 918844284810657864) (lf 65424767508519) (lf 65424767508519)) (node (lf 12617996333166656897046) (lf 963864886713696300) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 1135041812513980596) (lf 107756703186971) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 2483134469) (lf 3227913) (lf 1107986671658254392) (lf 2483134469)) (node (lf 52228882882575) (lf 116559508168788) (lf 7969822193439333613606) (lf 52228882882575)) (node (lf 8389107757) (lf 8265060162915189489688) (lf 8389107757) (lf 8389107757)) (node (lf 6510321749) (lf 7896125303430559924288) (lf 6510321749) (lf 6510321749))) (node (node (lf 7453250302387237781643) (lf 3424567) (lf 675614713043927048) (lf 7453250302387237781643)) (node (lf 8486285992611741450374) (lf 1008911876090257472) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15503909065) (lf 9298113862040845713436) (lf 15503909065) (lf 15503909065)) (node (lf 1876069) (lf 1044920334828765192) (lf 1876069) (lf 1876069))) (node (node (lf 29139004497941) (lf 3244397) (lf 9076897040647423164430) (lf 29139004497941)) (node (lf 1071952929991475342) (lf 864777999537930270) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1663119) (lf 963870387090407478) (lf 1663119) (lf 1663119)) (node (lf 16980484301) (lf 738675560972320788) (lf 16980484301) (lf 16980484301))) (node (node (lf 13745439023113) (lf 900803493190197272) (lf 9003056025554968707094) (lf 13745439023113)) (node (lf 135801968320663) (lf 1135030261064368224) (lf 135801968320663) (lf 135801968320663)) (node (lf 1777753) (lf 8265006131814288850990) (lf 1777753) (lf 1777753)) (node (lf 135805122822326) (lf 135248185573408) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 1105927) (lf 3277079) (lf 1130538759554515012) (lf 1105927)) (node (lf 53328528793625) (lf 1008900880973979692) (lf 1099008059235991600) (lf 53328528793625)) (node (lf 8523358271) (lf 7526983236581629083676) (lf 8523358271) (lf 8523358271)) (node (lf 14832803997) (lf 9298077857433082495048) (lf 14832803997) (lf 14832803997))) (node (node (lf 112709673787525) (lf 3227973) (lf 7969876220142187741192) (lf 112709673787525)) (node (lf 8560118005452542083208) (lf 963886874261880899) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57730333745161) (lf 7379481342685233922078) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676933) (lf 137998104789004) (lf 15906676933) (lf 15906676933))) (node (node (lf 117108257235077) (lf 3506557) (lf 1107966880112705556) (lf 117108257235077)) (node (lf 12282388627) (lf 11275468926) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 1135019267558703180) (lf 1744981) (lf 1744981)) (node (lf 16040911023) (lf 1098963531162615828) (lf 16040911023) (lf 16040911023))) (node (node (lf 48930482233353) (lf 774708756574732316) (lf 5369102368) (lf 48930482233353)) (node (lf 4362543129) (lf 7526983234382605828120) (lf 4362543129) (lf 4362543129)) (node (lf 6510288969) (lf 8264961099116549947444) (lf 6510288969) (lf 6510288969)) (node (lf 7852597305) (lf 882796796832153638) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 1368199) (lf 3522847) (lf 1062968269717995608) (lf 1368199)) (node (lf 29140078338053) (lf 900818892459933748) (lf 1044953867785797712) (lf 29140078338053)) (node (lf 4362543153) (lf 8264916049926136627228) (lf 4362543153) (lf 4362543153)) (node (lf 1826975) (lf 1008918475173527628) (lf 1826975) (lf 1826975))) (node (node (lf 1215997189164187654) (lf 3424597) (lf 76971182915596) (lf 1215997189164187654)) (node (lf 33538393350181) (lf 138549404876924) (lf 33538393350181) (lf 33538393350181)) (node (lf 1679563) (lf 864777998329970718) (lf 1679563) (lf 1679563)) (node (lf 15638257831) (lf 1130534357749841932) (lf 15638257831) (lf 15638257831))) (node (node (lf 30238650327059) (lf 11275624592) (lf 972858889278717972) (lf 30238650327059)) (node (lf 93091568025198314593222676) (lf 954862086713409588) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 121510599237781) (lf 7527091331768779194412) (lf 121510599237781) (lf 121510599237781)) (node (lf 9224480056519836713138) (lf 1044920335768289302) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 119309428007049) (lf 1008892084880957468) (lf 1107993268392067104) (lf 119309428007049)) (node (lf 864792845361676440) (lf 7527046284777389129752) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1008925627905638552) (lf 8265105214304626065460) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 1139548161054703836) (lf 138001057775664) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 101165472284728) (lf 1204359)) (node (lf 85837127663781805736280076) (lf 1008893184392585246) (lf 1062939679261327396) (lf 85837127663781805736280076)) (node (lf 2056363) (lf 819738703521300504) (lf 2056363) (lf 2056363)) (node (lf 1810587) (lf 8265105215404137693238) (lf 1810587) (lf 1810587))) (node (node (lf 110512261177481) (lf 3211569) (lf 1108015261108060268) (lf 110512261177481)) (node (lf 10847144912193109418018) (lf 1135007172595253302) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 97926681115943859833552900) (lf 9298023790048298139676) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106994141370981130044981282) (lf 85221278351368) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 79724123619464) (lf 3162467) (lf 9002686725987477143566) (lf 79724123619464)) (node (lf 34637904994319) (lf 810733704497758236) (lf 34637904994319) (lf 34637904994319)) (node (lf 112713566560397) (lf 94569275310124) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 1044920335231418382) (lf 1941613) (lf 1941613))) (node (node (lf 100615985488007) (lf 702645109250031640) (lf 747680004737122326) (lf 100615985488007)) (node (lf 34638307581975) (lf 109960827486280) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104422856248672278) (lf 7084360467899201519662) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023543) (lf 10402529312) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630814725) (lf 3178765) (lf 972885277557686299) (lf 4630814725)) (node (lf 86441664369572614550798350) (lf 138549740724348) (lf 9076770953051996094502) (lf 86441664369572614550798350)) (node (lf 12953559197) (lf 8265096191712208519192) (lf 12953559197) (lf 12953559197)) (node (lf 6241820749) (lf 7896161332227578953792) (lf 6241820749) (lf 6241820749))) (node (node (lf 42334217805837) (lf 3211577) (lf 74770012176392) (lf 42334217805837)) (node (lf 92919941079177) (lf 105564056043584) (lf 92919941079177) (lf 92919941079177)) (node (lf 1892487) (lf 1008892086894460956) (lf 1892487) (lf 1892487)) (node (lf 7047258149) (lf 1071941932593037320) (lf 7047258149) (lf 7047258149))) (node (node (lf 83418980732527781374738436) (lf 3244399) (lf 9002686729286012026900) (lf 83418980732527781374738436)) (node (lf 1369129474381430828) (lf 1134993977180651550) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 130856783528078) (lf 918839888374759488) (lf 130856783528078) (lf 130856783528078)) (node (lf 139104127393965) (lf 137998641790996) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 31338296188951) (lf 963859940656201752) (lf 747687700647411744) (lf 31338296188951)) (node (lf 9076626847213796245654) (lf 6346382606463792283672) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106603545) (lf 9298059828740921819182) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986913369) (lf 828752501791981604) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 1543626759) (lf 3490073) (lf 138004279394384) (lf 1543626759)) (node (lf 53330676293661) (lf 94566456254508) (lf 882806687403638840) (lf 53330676293661)) (node (lf 4228243487) (lf 711654511487467548) (lf 4228243487) (lf 4228243487)) (node (lf 1826911) (lf 954873080621727816) (lf 1826911) (lf 1826911))) (node (node (lf 112710479093893) (lf 3457353) (lf 1044909887320621064) (lf 112710479093893)) (node (lf 7181033515) (lf 1135023662652096579) (lf 7181033515) (lf 7181033515)) (node (lf 13490495625) (lf 7822230222052832739358) (lf 13490495625) (lf 13490495625)) (node (lf 15369543845) (lf 85221546786828) (lf 15369543845) (lf 15369543845))) (node (node (lf 117110136348821) (lf 3408255) (lf 7231871355800711905300) (lf 117110136348821)) (node (lf 1482805) (lf 864785696119324716) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 1135030262674980960) (lf 64327135043605) (lf 64327135043605)) (node (lf 15973843176) (lf 738675561106538518) (lf 15973843176) (lf 15973843176))) (node (node (lf 84628054252196339615170568) (lf 819744752848519196) (lf 135247849455648) (lf 84628054252196339615170568)) (node (lf 101717107974297) (lf 711652312464211992) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709622509781) (lf 8265006135112823734324) (lf 123709622509781) (lf 123709622509781)) (node (lf 729145) (lf 972868789379727398) (lf 729145) (lf 729145)))) (node (node (node (lf 1188989884648439812) (lf 3195173) (lf 1108004263508508699) (lf 1188989884648439812)) (node (lf 10773348927598900822020) (lf 963869287243235380) (lf 9076861052532334362712) (lf 10773348927598900822020)) (node (lf 106115624304824) (lf 8264925057125391384604) (lf 106115624304824) (lf 106115624304824)) (node (lf 6510288977) (lf 9298167936022699835476) (lf 6510288977) (lf 6510288977))) (node (node (lf 9731956875) (lf 3359063) (lf 1107962482066194444) (lf 9731956875)) (node (lf 59926403915789) (lf 92369178460184) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663115) (lf 9298059819944828796958) (lf 1663115) (lf 1663115)) (node (lf 16577781927) (lf 1130538755796418572) (lf 16577781927) (lf 16577781927))) (node (node (lf 84022336846697872777953286) (lf 95668451541038) (lf 9003056024455457079316) (lf 84022336846697872777953286)) (node (lf 134702591025317) (lf 864791193677463606) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705007206597) (lf 8265006130714777223212) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389566549) (lf 1071941933532561430) (lf 8389566549) (lf 8389566549))) (node (node (lf 7969822186296669536392) (lf 85770363232284) (lf 135247849717792) (lf 7969822186296669536392)) (node (lf 417835) (lf 6641611576436974796824) (lf 417835) (lf 417835)) (node (lf 778333) (lf 1135006070600597556) (lf 778333) (lf 778333)) (node (lf 9335178535360133824700) (lf 16844980272) (lf 9335178535360133824700) (lf 9335178535360133824700)))))))
set_option maxRecDepth 524288 in
private def p38084 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x487c9e7921b0dea09bc9e99217058a0ae41d993df8f8a48929eec86510e14f4e9e9921ea7b714f4091532da65a23529ecc22302d14f5e01993aca7ab00cc24e93ad0aae488c36787b6a7a74f3c9e8c7df24354f3e37a84e10982169c2d2919d244a016c9e3883d1076232c48a894311224f3c90782690dda0e8415153cf8dea138426085a5244a09bc3e39217058a0adc18c875924421c4c374874aa78701449e153cd8dee4bfa9e5c47523894f2623b8342a78b00ac019802f27894f1e041807f036e00ac01993c5a2b248642bd86d12787139c256533b84d2070c1ca933b01054f0618d82a0a77f24a438253bd802a1b6c2bc84aca777005400f93b98afa0e040b353b78f8648929dac12722b14ece31185288d3b1a7434c93b1863a0a829d7c6af0f294eb624586c70ab612729d5c7d924454c7e26f931ea753178c2a685b4a74f042c89453a58ede1b6c35a53a38aba12729d0c5fd096217da9cfc1bf23894e7636d857926414e6e0de91c4a6ff0e849bf5399806200b4880539781024e5648a883aa72707b403380a887831bf403584c0877f0efc20783c0a6b3010408c93588303017c1198180a7231b3c387538f80be02c4009530984ce4c229bfc26926fd4e360d681ab00320424052538b84d20c6c15080f5271322349c3c94710914e162d384c0a707006400a81a6a70300540d4537f8dce018c151537d84d2049c0dc83950546060c447937b9282215a1c8c2cf09da02aa1c6c391080e0e329bcc64b0cda1a2a969c07725a5432e0c886750b6906be337868e835706bc00f81aaa17b42c4865836d21794dde09481608f3b192c2f5868a8f331e743528798a6eb008c06892a8a6e7193c3474899928a22629b8c7810f0e390a9b7c6df052d4db62b98632a6d702cc071410d821a00a215dc46d08de0aea9b4c46b07714d9e09481a8a6cb232c498536388d2120a13ec267006e0bfc13e53618252059a9afc15f07154d760598116a6b719cc31953598166039a3dbc76f0f351ece3d986ab0f6d4d5e23484848297052c9a6535584de1bfc15d53538c9a4c32349cc29100a30aa348c6930c2e1a42464c40311a2232245bc949116d4d463d387a3183d4d3e36d84af0cae160c946534d8cae4a32125c46f049508b6105822ca69702cc072534984e20b8c0145347a52a0fb40b05345872e0a8a5b6c31b16d94d0e233847ea6830414091528180421ad2934d2690fae1f549325269a4d21f84940533f84de1bec35a533d84d206f41d0807b26770a8c99cc91f10654cde16186fb00d20ada99ac0a9015601940905333a6662dec3bf8b76a6671e043c38baca66315b4990532f80fe21fe43f932d929a20d2450c94711414cae38282a12653247c49448ef922a23ba993c94b11394c963de906ea647254c47bc94911ed4c86274931f808e12b23bac6b50fd61dd4319449b8916126a98ec61f0c6214aa98dc00701894c66133827ca62f325c62a825517854c5603380a4966308cc5985313839206f4799530b8fd64c2a988c48b0d7a131c24d530f90862202986c66f0d154c2e3b88632a6130d9c35f803b04fd22f6444894b11794c1e3c987fa81db04a40b140e981d2005c07652a388da4a8a301c20908b605c411e451b8f1e1e2c35a4249841a092228ac5150c06146a982c5990ffb20ac43944898cb21ff20b5c7e90ff61ff43b786d50d6905960b2801902d5121e13680450dba0dfc1648294815b12242028486815702b400a80aaa6070144254481f8026207c40e485d92922172980c6d1094d4bfe13783b1058a0ae297ec6bf04f94bee2be85f6a4731694260435986b2108a91bd2370f9248e291fc7e10f9648fa97cc35107754bde136805300514bd62a68632a5e71b5c29084a69e53194c319484f929a213a49dc94b12753c9e7948f270c654bc636f805309554bbe48a88daa5db253443f52eb8ede1ed2443c35f07e120a64148886816f084405b52e38c9a13dc295486fa5c621ba974c26f05754b9e09481a6a51f194494752e5889208aa971c95d122d05760ae814b0051055e0a3815700514b8617083388457195c115424b8cee083408a824aa59b082c96652df84de1c0415d52dd887e1212421c94710854b6e2208484a597082c96552d99282214249bc947126d22c63b78794905f20bc45852d78fd21ff296ac94d11a94b4e38082b8801b003400086c30e4e126c49b894711ad23fe4ae88fea5a3219448c489792a2225a483c91d120d20ae4158902a59f241c48e88b8a587082c96152cd8cb64b2e21f822ca593236c48a888481c3196c07052c79156252443352c38cba4b0a962c8d5129a24aa961c44d04594b06455894912a5255e4168956a57f0fa494952bd84e209cc21152bb85c20c5295cc8cf10cb254443252b78502110c18748a992a222a295ac34906e54ace2de85490ac94ac62a48598a55f0d44170844308454ab6103864904394aae2228151251920c641888ff0b314aa61168229088a059a953c349074d4a961f28200a54708340c78248a5431b6c256491f9296222240dc81b123e1a7a94fc12900514a76106824aa53715342c4529992ba21ba94bc96310eb247443a495b92ba256a94ac3e7252710ec23f529188860c42070c20b01c24a3e224822c905b20b4435422b8416054c115528d841608aa27cc4f90a514a2e38e841d0c65) (ReplayFast.packedGroup 6 0xe4c15b83190982164497f919d284e1c3c9ef92190eb21b342459221243e1ba4389874b127a24fc4a1894d128e232c4908855109a1a7c005800f00221efc0c1921b03664fbc1c8497580ee487437a808525fe467402d869d09860b149c8922304de0ae41d992250eda0adc18c93f70e1e4f7c90c87590d9a122c910921f0dd21c4c3a5893d128625344658921109a1a7c00780f7274e25d246ac6530b1102169f8921d11aa01ac91c9225242e50cc042920f243a23540358573233a018c91c92250dea1a7426184c10b22485c9c8937d268a484c8ac888910a2252c44e93c92796500618d9128a757014425684ab0b0250e246ac8d5243a1b3ca1d48d5810a487437a869d09860b44387458fa82a4402042c69d0986487437a8077242e0214163870f0d9e488ca18921d0d3a130c37a858e810b485c46a90cf2436021490d921d0d3a133490c84c31f863f1437a8077098219cc2d593ab04de50049d287190e5a18cc2bf930091ab487403b923911a9511611980f8926b253449a54419112252c419807aa877488c3e99216a87313dc319541b81ee21164a58844a7ab251c49f48db85fa1b0c287941a8e531a74261921d0e1e4e4435b86cd2446487c17e850f27aa236c48a89390fe21ca2a1bd327068150be134942ea85707cca04c0430151224e3a588931196250a9e1c6d127854fce05780f6a7ab1b4490c86b727e600f424f53d1808244029e5c119238a440423a8343068a0c7417e943724414f269e58342a78f042c05548d591aa48929e1c57b278523563e39216918325744608402907320ec48a88a327911c9642b894110711a7690e869d281201c4894806b219e01d48ce8077241e015c00a9213278e486c0e2831b280a4f4404183a1106a20ec912894d122a24d446a889111464f0434c86950dd64f54910921909ba12ac280875d0686487c4098724a78f484c134831b278e20ec48a889127820a743768393244a50a62d287b2a81301d40358077219e015c0389129241e485c8ce81c3072a484ca02c2690636020c99c829ca7d3157401e8140a78309a49e053bba2b24eec9f453f98ede1eba9f9c6d10d9e501490c53e787661eca9e8c6d10d9e48649f992228b1f4e442c7537d858e483c03186ed26f921460f9804301491a7634e90cf10a248729cfc26f25a5214637a84e5098221442b985b3243648949cf9217059e4e449fc539f8dea139426088510b6648942b9942891b3079405448518dea13942608591233a4e7c167939127ee1c3c90c86b710a202a4021804122b24f9c90d81bb2871214690c848b244606cc0fb81f1243645642c591c50ab6049c01e8b99093a234c46c894b1282214c4288181287644a408c9100a73f485c9e89409242e467437a84e524724e7c0549391008645640dc9440a73f467490b922507320b1c1df939f1831502690b919d09ca511490783952856026c5c09409077d511690b86f509ca0b1c38786cf2446163ca18c7d92435163e9119217247250c22c5c58b0c32163aa21c43d061d51068ac921724460e341b58c0ea87f192ca1ec6710d1d50ee01c81270aba085409f5439a2b244047e191c52872085490d8bc30aba08a432b8c2ea87345648808fc3238a08545e182290cae19442fe54378eba487aa1ac657045150ce3e09222a857471490b921308ea34d4a158d3ca8631f04912542f854250b61a19327a64e2222a15c4650772101c23f54298f9a486aa13c6f7058e4fd627593f4a84b00f42ae8127093a060c46994239296214aa10c5370c654f7e37a86b704de0b14969870f076613849ef541f872a0a8aa06c04d2819507627b853ea68b09a49a245238a464e62a0dc7130e4d50661c08164a7cf1bd49f3474990021d22a0bc12703054f9e270923927224f9a9c2c049253d15ce37a93848a471bd47e28fc3005600cc017921922b21b4426e84ab095a148c28f84c10ae64d6a9c2c4e127095056368804d09ba12ac25685230052154431954138aa616d2a08c6ad0051503e366804d09ba503629284aaa817148c28f8632a81348e49e854078b5618caa02c55f244548e637984e124714f7e9ef921aa8071dcc211540184de4e943a88764a7ff193429793fd8c461a3a9f9c1c500b64fca9fdc26f05714fe63df9222a7ef1bd426e93f58da21c3a9f9c033275a4cb403e53f1a7a2485a9f7c0f7274d4fb600180f6a7d31eec91153e7a4461eec91253d3839247129e7c02301d51a7690e93cf27a6486c34e93dea68b1bb49a240858f9a4892041c0830002021234ed3d324364fa4907805d27ce20f441d88cb122a250c448875d2442484c375869d063a1d2a9f4c6f504de4fa490b82c527d70ecc15c53e9a7a64f429f2c48b006612729e9c6f509c213042d385a5233a016c9e3883d1076232c48a894311224894366870f0eba488490988010dd21d243e3869d242e0b1490753cfa43a487c9e7921b27a6483c02e93e527cd4f869f0831d24414f9641d891511224f941c9805d04d21bd49f492250dda0a849f09221063a484a9f4c7b10ede1f4491153d589164f529f3c6f51f8a3f0c041807f038a07440158033273246748ac921909ba1b4425684ab098215342c0851f0b6218ca9f2c05d04d220ec48a889127c70a8c14e86eb27c248829eac033093a4eb42ae93d524460e048ac53e18a7a44a418d9212a7a7)) (q (ReplayFast.packedGroup 6 0x20864108012903320640094825904a004a413c827002548961059434a447177c9bc522184da4dba90fc26f266d09f6362827c89131fa4244521d84164a3a097c20f025d1dde3f5877685d709c417542b784de0ada113c20b044d08a61058228845f082c117429784da0a5a14ac26d05290a461368290852709b414942b584de0ad238ec7ed0e391fee3f487fa8ff31fa43fc47f78fd21fda1aec27306b90a3e136828e848f0834123424d841a0932122c20d04891ffe3f487fe8edb1bf43b6521b80e64f32907c07725bd1a760c38028800b0214002869d241e486a90cc6970e950c5e161858e86270c4c2048316a42f186c29f4571808e1b6c98f84ab0afe15c4a1c49118eb21d8a0fec13103f90cae30a840306562442909c0b101ed24c601e8930a41f4edc1e0c4e30b4a0f028e2c6d72819467623592ae90d721ac201832b923a231a15cc2c300d209bc99b86fb06560cbc15c515986be059a15cc2b9075b0eb4211512989ee14ba867c269063a4caa7e2d3290e093f0e02384e927250aee13782bb04892fa633985b487eb0ecc1fa49758cb64dd2426c26f1099250648c88f592a223d249fc35f028124c624586bd2745215e95c847c90a71bfc1d992ea907716049b6449d8916127240ec6bb0e090a8e13482a28fa309a4373941e810b484c042869d8fb60012007c05b0ade1c94007458f84de1f422b7c02f03a20202291c2692761021690d869d219e001404284c3099e4864291856f0b2216942d39225233a4e6c42b858f22b200bc09391c5000a1b9499e807b241e20cc13792d312960e4c42981828b1f00142bd8051095a1b6c2c7456f8a46433c0028085099e4864261921b0ade45649e990cf243602142618005099e4864291856f22b200bc34e88571f8a3f0c8e2881d233a07bc2fd85f915fe19bc2b6864b2842048a40ec07b10762454448881d09821b8437e8701244a4cf4907481d800a01dc038920f220244a22b7c57b03ea17e2291c0052436485c4ba90cf000a021426792190986486c90b80050a46130437e89408a4700149de87d72445021690d856f219e02148ac881d242e00bc9e9852290af01745f4826f241d148e90d869d219e24c44d28be90a46215c0404931a4361a7486781ef233a016c041852310af1bf442b920f04de0ecc96949038b2a0ed630a89031292243a042d21b0ade486c40e921703ea433c042939b233a01d409481ad076a148a42bc0050dce20f441d88cb122a24c4448893f10ad021690d881d242e07d434e90cf134a02145f4c05d00b6483c8ce87d187624b4a042d0cf2436207490b81f50d3a2fa426d92190fa2021491286fd127e048c57f51018dce4f024bac5a512831f2c912493f80e2001426084db0a7a486491089218d7a2226371870490af4f04894485588761212426c6ff27d520763ee80048fa300cc394c92f122a20ec03f469d800a1c0c16d82d5010a48942d293e68b5f20f49b287048b1f1ef49114573a6ca20f22b7c5a50a474894042c7c30009003e09381bb03050016909869d0986021400290cf00d64874167800b22b24fdc90c848b0dea003c0fb872927a202a2007d21d0d3a130c37a8085000a433c167939124461f4490d400b83e25022002c00b00ba09a490e86f50d3a130c7e28fc3000a467403a876d0982148c2b992250ce616b490d86ed099a486436893ab22b2484c0e8856f28820a82002c0050726002c02e921d0d3a130c7e28fc307424894007921b099a071490c86d12426163c00a8071095a12ac8948653063620743d985af280d207628f851d22024e6490f807b05fa16ae41d8341122a228a2c7d21d0d3a001400583a1244a003c90d84cd2432484c36881c50726017413486f509863f147e184c10a4619cc2d593ab22b2049c2b7807b106a20ec4a68915103a2244150869b0dd6004c91080af0a7a14d489487b1271e1acc2c7456fa7c2002a007c005072650a2002c69d243a484c00286d12432133490d800f233a0e4603a8572801f487490980050da24864019800b00ba09a4007807122520c6c14e8889129620cc9cd807a802315bc319400f8d3a487400286d12432133490d800b00ba09a491c92250dda0044151400580160174134921d0dea1a742618fc51f86003c91286ed054622244a588330722486c2669219000a467403a84c10a4619cc2d693ab22b2074403d4005801609a402e86ed0546223c4a088571112252c4198593038a060c002807a909314ec3194391801609a402e800f244a1bb41518889129620cc90e8085278a0e4403a919d00f606cc0db93ba8723002c134805d001e489437682a3243a15cc8ce8011a73648749e28889129620cc005805d00f5003e34e84c3243a1bd4005805d04d21db48ce800f243613340e29219002201c4894831b053a2224446888f1296251c4a088331092215c1c840118d3a130c90e86f50eda467400582690022215c4a0888f27c5003e005805d04d2487491c800f00e2500414e476d80ea16cc26043918d3a133490c800b00ba0714008807122520c6c9f6807a8023487437a869d09863f147e184c10b2219cc2d5818327564ed2007c88d128e2124444894b113a20cc005805d243a48e49e2807122520c6c1a1807b01f209548e2400ba41e25d48678085243a1bd434e84c3058a4e44911807704de0ae41d992250eda) (q (ReplayFast.packedGroup 6 0x445c020813f014e25742728762856b1afc382413fa4fe46e415a922b24b21f7c93382c3059e490494180630d7e028c49294328147134493e408f863a50ca009d1b924fe004c89a808f014604fc15ac2c9059a515a09fc0a300ca02e492c922b062600dc17c8b6128a249d402380a503660ad493382cf03e24a0c9049185121608542e8812711064b6409f42b58366011c15a92a10fb24a1a15ac3c524564614093836716b609ec1c688830db64b642568557028107f6365931925921272051c065017249640538047008a49d4915831305f251445b0408f8172023c26f9275289249f2047d27f0142130c8dc9259011e4904051926705920b3c9159283006e0be435f86e7121606ee976817f92561c12051c3c5038e0e541df8b04811f02e40519258802702e48dc927f24b202c40fe89890462004c03580350142023c92080a385860afc933922b0626071c17c8b00811f496449986e709ca4a0a01ac043014603bc92c808f03e2482415a824524ce11d4920846f08d22db2009c23124b202c48dc9185024e06ec01a801301422c72009c05f12ce25ac009882126f64e1c0bf80f507260c6418d920f24812c768c2925901de02e40479209056a091410a9241080a11bc18d8227163926260fe91b913120284a33546b8dee1b4ca34d3fb056e0a548ce8292a8cf2cc4904498983fa02c48dc805f13112e3e0e0920896171b7c14a49898172137c2729275250649f4296848b0072142c954898916762c2c46985c182de20620fed259017246e493f81fd00d60294022804324560c4c8c282f903762c020fed25901de46e493f81fd230a07c4904926708ea08cc2e080ad166d17061228247266e11a433a8b8b172217045c741fda4b202c48dc805f0172049c01a81fd24120854a33922b0626099c17c897d0182210c410546785925196022806b014d4f269e49208a8c71b7c149546184664822a2fc4df2849339e9838ce6a8bb1f74941545b8ce65072a2cd3c324e9515ea109282a8ab01ac27280a6a86b50d48c254538cee0922a28c4c524f9513e96c888289d7011c27580a6a89b1f84941544ba4fa124488b94498a5a142c5a6544783d65082a22c151088a196c946543b807e1afc382892b25aa4bb424d93190a020bb49ac54358fc207c493354338a7a4a12a18c6e7286650c408c80a701464b4c495892925aa247c271927f11a246140f881e524ce4eec8dc5433808250c62bb9116a84b49d489a92fd24b150863f09266a2b300fc24e827f0aae456297ec6e725f9507e3ea9286822b0ec49078115273d505626184d5128e4a0aa06c8230a6722d41d3452d8a5a186c29953c5807a4f12a04c70102160ada198c331258b1bec974495d8662257208ac2a5022a06aa2bbd2c5255100462bb8010a80f049c0dc817ea8030f8c23f471b884602d6184871b01694fc62328480a7df0d441c353ed8672105c1738029025e1884314853e8e970c843a553eb8b0612ba9f3c33f01ee0bb405780e6816b02d417553e380be51129f0d2a90a164f2a9efc58502cd4f4e325930c8303049c0c053d18a124c429e6d31127974cf42a153c98d0215129e2c55d09314ef6204822ca777018c3e853b9870216123cec66f0f394bf697e9100a76f1934294414d829a04ba954c03925514ed6363849ca76315ec25653aba60e2f529d3cc31266e2f529d1c46d04992f3602386d1095506fe0df8233260e2f329cdcbcd266e2fb291fc31b247d1bce379870ea71f11d40568d3c856b0914236846f05694e3621f928ca71711a4122538988da09129bec353025d4de61638069014d4dd637993f8a6df09bc014536d8abe394a9b2c69509354cf647688d6a66f19c4123532b8dae44a2950c58325414ca60358946a60f19dc12352ff8a16126a962d2c525a54bf699492d2a5d74b4c35e803d12564b5424e510180c2440296fc6e705414b4e35e8704a55f1be426040f980c20c6c150938901f14aa62859310929704a44a5528f819200a2945c671253948fe07b9389054148de37d8759056d433e3408d4c92bb1bec15b49518c9606ba4a6cc2717b609445e3494b835206b423686772539252638084c0928f1bd4260481f81e2207a4a2c1bb284915c626f8570926701849c5493180da4e32493c20b2551249637390ce92471ae438242bb841a0aea48ed23f246d24563f6928a922707d49dc490f80b24402486c05d2781242e13392fc91f71fa4983421d840e087211cc209047108fe104823e8fe71f8c3f9427b84ce09ea13fc26704fd087e103821e8443081c1104219840e086210dc2070435125e24584968933122c24c449f8916127a121c209048508f6104823c8477082411d429d84d20a72150c26905410a7e134829e90071f9440148d1899624c245dc8d1117521de468887690db2344436486191a22182474c91d11f5232e48e88e890bf247442f48279196209a41ec8cb1079209648a88249097245442548e7928a239a46fc94511bd22ae4a488aa91872544461482392a2208a471c95111c523164ae88c49167257445948ed928e23b243dc94710f521064a688409033252c40c471592661c52377c9270ddd1a7e492869e91e3248c34f461592261852463c90f0c29231648586149187243430a454b91e2152a201c8c70805229646284029047230c201434f914a0d3a009c8230025) (ReplayFast.packedGroup 6 0x2c49c39117163a010403580a487b3004ca2e84ed1312496403284eb008204640539379014a214490482cd248206cc0f6918508ea48ac8dc8367072a21e445e83d889d7019493e801328ba13b41e29259222e220c428918509d60b34915831305f20d9c5ad8b6116ce0e342a0939d0a5a2d8a275d45d09d6512c93a4883a22e0194009945d09da49649048b6d28564614441821524560c4c17c836718c23464222822696db445c009945d09da4964851909f059a026c91583130bf617f417c8673039614dc00841cba412445c8c29225039608545df4883a412445c8c2821528ba0f1400990a3213e01140e086d311060a54149924123720efc2218395044e319258ec01303da2c3e90493e3237105fe0bf849a9313517493e801324b2262458792410dd64a141c8853d237244d4031839506360a72587c01309da1b8434a83c52146427c0349427058e070493a942b272248ac01f9185071a4a1c47783670abe34b44428d2f25de127c4a485410bbe34c24c4c01309da1a54851909f111622349769387131249040349427058e070493a942b245623bc8c24989802649643759285072214f48dc913506364f8c9044967806e0be498c48ef807a0d9c13f488389da0114166939290f3018c1ca82a28d2f004c35e86bb24ea4e74943418591ee231a0c0c6dd0529028e1a8846b0779004e851909f24fe004c915804500d621e44779283014649049cf81810e020adc8ce8184830323bc9418879002648ac022927f03020a52051c69709be23bc94180a310f2220ca1249338c2e16d234bc06b11de21e405187630df249643b189110a7a0adc89a8697248123be43c8013245623ae36984e5117f1bd438740a390f201ac009922b008a49fc851909f098602a405192830da64ca414a867324fa131493a92f1095a15c4329888f82b24a6a051c0a324fd062e0c5812e90f3004c91582cd250649fc16494208d2f0c6c69145b180ce07ac05441c1859a0114034946a830b0a4c0c0c6dd283d004e00981850302046402384df0a7a1d8c3688bcd038e12b20c0d27d038246e489a818524fe060434092088303137c03381810b624a0a0c0d27f24b213442a288eb123e44040c045b1808e428c84f86d1179a16b6256865309ee251c18bc54d26b507060c2804702da137c0e092830da212b4994854d17d107060098185226a49f493f920909be08cc0e0816d09a24eac983809b1991071e3299128830b49d493f9451241249fc0e38013030a026c04e927d062e433a0e3c18503e2071a18bd27524fe46142ae8d490c96161c310868a830b06148dc927f24fa2e3c18b41c7a4fa06148dc927f24ce071c93a801324b2131418b809d01364e3c9044317a4ea49fc26281852372004c0e68119226a482411986812736027c9d341cda4ea09d492c9117062614b417c850b17ed061693a801324fe496403381cd0b5a445c08c9135241249f42628681062e499c23a81d9030a21e445f85b104c6084c1188821230a079434b4821807e1b2c19f83670e972374414827e8d2f4ddc973835f07260f620c2c03f0d964b54976833f093a09fc8c2855706be06149b0431783d649d493f927d098a019c34b831724811a5e92c92fd2506139416780a88b6311d40ec82648b5b496401f86cb05f24c6444292ef0b5a126c285927c8b5b514493f41cd84ea004c93f9259008601040498091230a445c18982f917c2073490441fd85f207f219fc55d093906160f281eb24ce0d9c8c2417fa5aa05fa009d27f24b2004c0158047008a010c02092752456461488b855d05f251440fe4035899607f2009c01324fe00d489a8067030a490419f84c309be139493a928324fa1af437387050aee24ac88b92d5016650ec468922b230a09b494f433f830a49040339259014a029c0d981e503d64614933920908ea0cfc94182cd245649f429e836700761a04942831d0dd60d0ca17889f1146002442788ef028217442a2433f80ce511c0524185830a4de415cc53d0ec5061618b926709ca513201ac01324fe03bc01a84e5250624cc0c0d241062e508201ac067014a07ac9338035289904fe030831b0dce50ba01ad25900ce02940f59267241211d40f29185014e428c84f9379128e0b3492085ad0b6248ac030831b06ce00eca1693c10d2a1bac13f928510fa220429a8845114218cc07b80350162445a01ac33f05da03dc05793e70cb6038a009d2592372004c88b8041027e44d402f806b006a4a0c2729379128e029405392410b2206cc167831b24ce0e5414e888f26f651840c24035827e49fc01a86e70dc649049429421226a46e4851909f05860ae4202824528cd00d68dc813f226a017c93f80350302490441084c309be49d493e92d3125a23b49e441818b2201ac89a927f24b20c6c49982a1255e223494293d50e961a5c2e38924806b01ac8dc813f226a017c0099117008249fc92c803524820c6c150888b111e4b549bd8933014a06cc4b39275030207c4950926892cf2344a1a49338986517a01ac06b237204fc89a805f24fe208426184df24ea122c35e8933273e0e4c4a29185006a519a499c0a10586499c0e384b1161d20860358013222e010493f8821014d06069048181230920861619420827f004c88b804100ca04fc05388212482220e261806509be139493a9283286249f2410c0650026)))) (q (q (ReplayFast.packedGroup 6 0x14c25645af8b5e01fa587c5a30b4218ca2bfc4d524f905060a0827e8577140424d400380061d8a0f9c6cb067d023e02892a08007000c92c801321d2428c84f807124fa023c000805b00ba46e4920839103e649fc2698083106a20dc2bf92d525da23b493a8b0f24562e3c02582bb222d2c3e93e801321d20e4493f84d304de01c45f28b0f222e46140599384811f4964942800324fa01c437a801321d2428c84f808f230a00bc34b807b106620dc48f942311420cb49208c650986505426984c90b2249fc93a83910b421b448dc8523024e060c2ba8393095a4ba402680530632445c9158fc385f20d02632d28524b2004c874808f230a00bc34b807b1066247c1969241106e23b441a92ed25aa000c93e80712146427c2bf92750576445c587922b00962e3a587c01321d200bc37a86cb04fe0cfc477836d24fe499c94384e1058a4e422bfc83711da20d4976927d00e2428c84f86d109ba251c29b85430a024c0497881bf062e48ac026857f222e4a1c3648966811f000c93e8071002643a4851909f161e023c0158031006600b49159275222e1b4c26e84ad25e2251c2c0851f062d2c3e00990e909a61324a2c927e811f4964942800324fa01c400990e900fe20d4419883725aa247c45088ed065a49041378b0f222e02cc024808f005204a48dc4b0f961e013c028922b17ca49d2587cb0f0a852e3e160946a961f1404285927510931b440df408f82da4a1492c832d248209bc001927d00e21bd40598049011e4ba415b8029058204b41ab82c510920ef420284110622150c28080ea9093428c84f82250a4714dc424432d8dd6148a047c04924b24a1400190a3213e0c641a0834305da11cc047920908ea499c587832d171d2c3e1118049016601c495e80290256050c0a4842306520f0c1f8408f82164daa001d259250a004c87491350642000c933808f123e2114632924124362c3a6bec5431a3323b441b408f8006499c6be801321d20164419807f00f6004c8748697230a023c93a93c31a3249fa047c01321d2133493f8391011d35f600990e9005600c4017922b230a332616586d30e9f0df414a4003802643a492c92850e9e000c019802f24ea46149e1927f03b6332441980831a33134c93e4cc9802643a4190805928353196375890c86d30da4632474fa4b24a14190801321d2016441c83d88e9b1d3434c874e87b3004c874807b03b6070c1ec4cc78a023316365849a92971bac016894a98cb1b2413f4be986ce34b25f2c6cb25fd2f861a883bc8283513c0a04b8fa4822db637582a096631f7c93f4b1d89ce1c3a582c6f509ba4e424c4c6eb00ba252e19388bd80fe4ce41504883899a49fa428c6f5107f13843874697802643a40db81d107b346e41c8927e8577142c2a141f3802643a490d839124ce076c93f41cd8dee1c3a047c08f237106fe26e84aa81f31c0415b408f837a4822009c013011e01ac02080f924ce07dc27180a524fa02a4167928324b20b0c92086e70d2e046489a9101123e24a438284c724ea4e74943888d270e222c976806106360b249159209247e4f8c00191b904fe169c1b6894b230906e603480a8811f06fc07c92670586490492c81b92372018c16792830dce0b249159117006e0be4485887d123e4f0489a808f054106fe93e801301f2499c0fb81bf008e13a499a41bfa22e06e48dc9275091600e428581bf039a44d4058805f00d606e48dc9117002603e493381f724b2002c0549185008a049c915826705f2206441f80c4839b004c07c926703ee06e48dc8065001602a49049185008a06d40e6922a837f138c00941b9a22e004c0dc8fc324ea06fc26184ed24fa4f8494141cb91da150a0dfd117002606e47e1927524b24e4c022922b06260be493e850b0a5a346a0dcc0f924ce496416482cf058648ac94192410d7e0be44b3887d1102247c4509101226a023c1a040f98026517407c81b9072246e207cc0f90576072a0dcc16d24b203e488b81bf28ba0f1416682c724560c4c92083bf05f20e545ae40f9837e03e4009945d09da0f14020937924820f6416684eb23720efc1ca81f324ea4e7436893c326424a1c8c2838d0bda0dac0dc8c0a89d707b498a41f3a8ba01041ec82cd245600fc36581bf002613b49bc924113120f140b6839510f20efc44592ed11de09fc8c283d503e62c121ecc1bf01f2004ca2e84ed014e4e4c03291b9241244d499b8b30837f03e4009945d09da0f1492c81bf0576072c0208119272644d499b9209015a46e423a8233198d0aee07c945d078a004c36893c3284e4c847e1918524820efc2f691b903720e545f241cba22e03e493e801328ba13b493a852d0a1601ac1c89329285646e42f3918503722faa0dfd27d28ba496416682c7013648ac92081bf226a046488b831324120be423a81cb24ea14b40e6850b1afa0f3c1ea8d6f1aee119494a41cba8ba004c36893c303964c820dfc98924b2018418d920908ea50ba07cc01328ba262492c83d9226a06fc163924101f248241c88233237106fe90484eb28ba004c27683d9226a26241e292592146427c0908041272646e40df8233010e07cc07c91852482070437b82bb24564e441b3838d198913aea2e801309da0f6489a84eb015607b49839209166246e2275d45d002613b41ec913524b22624163924100c20c6c9e0923f111a) (ReplayFast.packedGroup 6 0x511e2f3930c82b305641c554358c9617b4986541b8efe1e046f24c8f93ce2c2421e89e7191e506c61994338c9e508639c92d6a837201461a4c8f887a30d461882531786428432e88071865279e0d98255049e095c9f394212836279c65480d9015a06cc24284112865279e0d99425015a1214207841108ca50cc06a80cb01b21a442db80ad078a19ac23189e7191e05c4a1a88b910ea217c12180ef024601e433781af03be186430d806b026214fc01492af0b4e04baa1ac3c518d20f9c64187a5254d50ce0908125061e0194874c2c921d150c639d80dd062950b63d283a6a8374c5ca0d86511c5d509665680d9183150861278b2504ae2e6ca0fc651035d506e9f3931721422e2ca00cb3904aa2c229f3c43d08924c5e98b93e704b609445ea53e79842093c67753e38ce24a8a9dac25304a238ba66bc46108c6335a9d8c44124fd4ca61a492c188661e2409e8373115e22ac416895304421fcc05c871f06294a7e09b821ca5274b041b9528782be4a32941c8f70ac149fe2338484a4fb19449c6527582ea0e9a933c349118149661b28306a26b19b489a5241885e18fc05f922b827a0882904c5ed2373192c346515987da02b289ac5df0d19445e0838338a1d3011405450a3920e258a850c0d904594276432885a99cf11941ed929299930a941994c198ca24b2a4aec6510459220e232940090f71b2c4b347d18d2e13940cb80a88d2f1394994458180b201ea2bfc1cf11de0e7e43f8082870b01b494f433191e615a2192d32f12cd0c8e0378330863f00c499786ee802719d41244003802614f400142638dce0ad20eac55f2769030e037895c80270754191801321d244d402c80c324ea00cc03f8833123e1a5c18f924104c648ac0278cc92506243c92c4263802643a4061927500660c8c89a805900fe20d496a81d50d2e098c0fa927f275a0e140f391b903660f149768131063e490484e90a1263209fc217925905de50141cd839f11820996453837284c70c8c00990e9226a01640619275006601fc419891f063e49049d881d50646004c874913500b2030c93a803300fe20d497692d50d2e0c7c92086950dce126c9418501273648ac98c82ed24b2259c88b804922b2008c09180e683d301249bd8169257a4a3a0ead267002643a489a831f248207a490481d504ca098c8dc839504664c1c5e8426383d2004c87492672412075413290a3064a08c434b8129064644d402c80c324ea00cc03f883710f601d40d685a724fe15fc1e68262864b1a5c0948323183201d425881ac84cb004c874926724120754191913500b20c7c9208393280a49620f4d2670646004c874913500b2030c93a803300fe20cc48f831f248207a48dc83bf072a1f449419209046608042708ce683d306cc9338323002643a489a8059018649d4019807f106e21ec41a92d50d2e04a40f4920924fe4eb49438385064a220c2bf858108f209922c0c697042616040b450a38d2e04a403a81a6864b0e14191801321d244d402c80c324ea00cc03f883525da1a5c1af83248b03004c87480c324ea00cc191913500b201fc41a92d509364bb434b804f009248ac88b80bf263115fe340927c870b0c8c00990e9226a01640619275006601fc419891f063e490434a93b0864b09fc1c2922a8647004c87480c324ea132493e40c38d2e0c7c920801321d244d402c909d2142030c2c0927f27864a0c851922b006215fc35f80310dce016441a883325da247c485827f121e4b7c1518349085e0c8c19292a19182225418250a38d2e01442c0927f0dbe0d822c0d3e30186445c34b80510006428c84f86d109ba06fc256851f0a7220ea061c69700a2160494193e725424a1c06187d524fd030e2c092830d2e01449f392a1250e1aec00990e9226a02c401680590af612b425486df0a0248ac06188350afd030e00990e9005a210497680c306d209fc1099267282b0d7ca03c1f502c94f9e9f384db24fd4f9e2c093e38fb64a0a2c0c6d10d2e01440df84f70d2e1b4402884dd095a16040df80b90a5d4f6601784cd067d207e4199423123e20d41348879072a049c34d829d103e501a9e4c4db09594ec69e09258a66f0d9c13d518589aa1c1234bd1850d2e4a0c99b925898cb1b7c63253ab874e4b3c2cc5337863e490400990e9005e44d402c910111224e542bfc57f00fd1a5e34b801321d200bc89a805900f60c7c9209135106e228492c831b266d4e9e364836d00f621fc13f539b809e33228acc6cb22b14e3e33a929ca70b048c0744883802643a401985570afa220c24e47738ee60d729bdc04927b14dae36f805328d14d6e03983b127f54c5602786dd070a0a52598c9010b291c5602684a886c3136c9d8431fa26a496498a8361063d1bbe35f896687b31b7c02984ae86c31c0c3b4431f802643a414c805900061d0c84e90a125061c3438582c1058a49f4915926704ce00c423b83d9106a20dc9ca92d525da22841b4834506864a1c17782f905ee0c7c88b8b3124ea122c26486cb093a09fc24d855706be0d84281879b11921dac38a86ef11e12cc602684ad0af22cc299bc34308f6482298ac0030eb24c5299ac8a106814c5600186fb00ee0ada96cc6bf0b5d0bae1758422a52b1abc351879a83771afc37181bb12cd4a1635f8888a4d300b491fc05900fd467615e858ea19f169c26d894898cb)) (q (ReplayFast.packedGroup 6 0x9643bf8e5b045611143c08de6a99b2e6ca3e8d4ca8f71974a3d54c78dba0a5aa38c65d289d2e2e5c58aa5276a531c718865d2586503406480d3028651c4014437587ca0aac168433b860e0ffc1ba43378676104419b54cb82a64892a4fc445293d532608587590671531e4088e2e992f34d46478c9704a206bc3279246a98b0b7418254c38ca21a3a64bcd35283e325aa60c1530b0d325ea428c96a97f1e8c6ed54bd8ca24aaaa27c1512819513606d92c2a81b11349464d4b901a39a264bd44f192d34d6647940d22b252c46a58441087602b41f18d350d2217b42f381ef289952ee3c087871cb9352ea0692c11a9552e62f386909a97323ca0694b122b252e444180ad1a6b1a441e281f70bce048c0778d2d1a6a352c1a4946aa9732e7ca0694b1035e193ca28544d8f321ecca268b9ea96f0f8c05654b5a96639944028e66a967202c4088e68a9634564a57cd4d10163542a56c78906e552ae2a9812ea95310fc44154a788824b5aa4bc66b08c61ea4a4b54a5817e0c12a51c1970779528627f80b6a93f0544113549d886a49043c4886d12b251faa4cc2ef06dd52561d8807325cd50366479495281a32b41278c34a81b323ca4a80cf281a5264327949b049e2014655549b900a30caa4cc0cf191e06bca06549782fa4a5e4019297048552560678c8f283e5032a49c7a723795036a4a94931862361c733940d100a3992a06c43f1cce118c3f282090cba1fec93f80ad090a4a346de83c50702119416e8de71c1a10bc3d2817106925032a4ac257101630d2a49d4931786094c6185493849e095c6545483916e2292647d483191e33faa48d47f12ae08829a6c43f2699523e21f8131044d120e21f8482a91b0f9c056548b8dba1b643ff54898882521e39b8488a59b036c9665483a90633f4a42c64f035d184e1b988a7115e230447486130ac9520e4058d00a90317342b2547f8e4619143f9547b889a4b5aa3cc4f70a5151d6226822aa8e71c7c96b54598206048aa2bc3e505a150ce3ac810b0a7d509609885629bb715242de859899df19b43474c5589fe376a067c0cf19de31544098cfe98ab33bc067844b286633f412f8c5528be2ce2397c7350e5e1ad2677c0cf1a0233bc4058cfc99df033c677843d284a50cc67f5425819e323aa00c3e108fd4eae32e92cf887a5082960c3e90159323e4028d00819f323c06792c11c5e5204a3a52c1a83e4ed48849247a8fe38c2884c44b2865380606a80cb0051376e07f80b693cf188c29740cf84a2033c64793b51bb6112ca2743ef8dae12b2067c9e7019e0fbc9f39424994f20bc47e43ef81c2112412c825128b230c472a822725ca4c0c23c847b248a44242859246819f323c067825104b24b040678c8f07de4c5c9f3940087df033c1288e0107de0d246538c830886376e4099456994f11249f38651251a05445b943ef819e094470083c507de4f9c348845b0b6e179c2f68ca7194a19a40be87a70a924eaa69ed2cf074d0fbe0678251164a1124328928d03ea0fbca248b9c87df20245cf40cf991e279c61080cf1bb634f49da948107de4b94a0d8e309bb7110c2258ddb0f0238c269ecc8f019e279c61094731a7a1de42f68e2b0efe1fec7185473991e033c9868d3d8c96193c715877f1c61033e64789e71842033c6ed83eb1a790fbe22193b502a251e2067d473191e279c6108e0107260d7c1f780cf1c564b94a1a93b4819f323c55289e7184251fc718844b2902193ca3d80cf0c86325aa40c44b276a19748508b8aa8f7323c4f38c211c020d24a3f8e31089651ec55283c50c9e033c64b843117160dcc04d88af105a088490ec0b90249033e90e928d0092033c0a18028a8ff2014719547d81360492a3dc131027a325c2249479844e03645c55475902238c2a39cc8f13ce51c4610546b88b619a4a3554719716021c9a0546b82fa1e9c12183a7289722dc4394e01991e512c7008b8aa89738041288259164a2e6ca12c4490ca250844098b9ca7cf1124a2552c1a84a4ed2700cc8f13ce4b047008443089611249f3946b192e38c4a398ddaa8d7112422594709c03279c64792c128964c5ca3586350c96193c700947184a2513a700ce01192e38ac71883df1bb61e24a38546b991e279c960944b262e51ac70083df28ea376aa3bc551025d51d6a258c97284238c4a39c7810c9251c634884310b6e179c2f681f71c5a38ac092813d0a9202e42b2822128df21b447e546ba8960944a10944f902632aaa25c65121414b069608c2104b230c29dad3b5192e096465452c1a76a4b047178ca9284b516496188131cc94b0612c8e0107ca34f2647d46b289e323c21e944b1cd251bc73394250c9202b41e283e307d238446f58349090a104496094351cbd51be21e8253195a03641138151029e10f4056848507da104418a830f28db1b6414a544ba896399c129945f195951aea278b9ea8d310f4242546785020e22a30c43d24fd513ea278c8f087a1214056841107d20fb4a30880b17361ce418a83110ff203540c05461900a202c732545f81b24b0aa2ec4bb0d69516665480d91735513ea278c8ea8af50cc655544fa896513aa28c8051739513e21e8883015a0fa434885e70bda07bc3d9879928994ca63249328a89b2014a264e0b8f4a382aa26ce0f1bd2398472e87a502fa1e1c8de544b887a50caa24c64f2619) (q (ReplayFast.packedGroup 6 0x53dc38092e91aca0b147df9417106e22841a284751f11505e01594a300fe020c02d81db282d528ea6f802b0c62187c26194a300f6016c7af8949032e14bc002850d17ed528e0ed81c3282f3f1c1c88f5e9acb00ac74c82db1f920ec47af805b1aca01fc03d84cf036e3f040288f369acb1ae43898835126a1c9c523c50d00092456362876b1272102c20e831526de15cc24f871329be09f444089370e4e1434756876b0816107418a936f0ae6127c38994df0d8a09f444089370e4e14344508341063a3f6ca7894df26de006c205841d062a0144380920f056e1c047a3861f0c4e18c431689150816104c20c8763058a1b443868947203e0e1c35a8367039e1eaca518bf28ed724e4205841d062a4dbc2b9849f29be187c31386310c5a24540158ed91d1a1b1498c887d123e53a43b58edb10370174196476b8e263b64362802b2632220449b872725da24ac43e9423282e3bbc37b82c529e23b9476c82670036102c20c80510da23b341c386b506ce1dac5238d6510361d1c6ba54178dc61c1426184cf09ae3ba47768051219e25249078ecd1da216441c9805b036e505aa74c40b083a0c54a7494f71db524e6205841d062a4dbc2b9849f29be24e476c86c5008e1c4c01594ed263124e630f863126de011c298840b083a0c542b9849f0e26537c49c86c504fa53b6440893729e21c9a6b3c321068124e60238211041a3f042878d671a360c8404981171e11127ea6f8fcd093e3bd4318820b0c3e318449c8f5300a214c4826850f1a3524e649c8ef4893f1b1477a86310c3e09f444292ef093e01447a9852f20c6143410594ec893f3bd401586310416187c298904d0a1e31d424d849f29f63afc02180971ea604e45fb54fb8992418a2b9d36f0816107418a8631041e082c30f821125ee013c2988573209a3bd47a9850f05fa53b663a8939842a3eba449c6f7056d15ce30f86310422083c97b853126de0114015840b083a0c54389857312723a3444980f91db524e617e94ed0a1e1b0c46d8d6712720c74977849b29ee3a6c2648fdaa9ef0adc37b8762a9db0bf4a7480f91fad53a618e8d168ae7013c0228211041e4bdc015828529d20bf4a768ea91e8a15cc7eb9327863a1bac02e8341264e0a822b9c211041e4bdc15e82c1203641140e786e329de248c2b98082a9df135481d54ed85fa082c28786c311b6359c63a8d6f12720c74977849b093e04f479c8e930582133c7a554e98e260114108820f25ee00ac7748e8d11263b6c1608eef099e1b8c4918eeb12564b549e84893863a1bac02e889305414dbea79936ea9cb01fc2b992d2a6df5394205841d062a083c209821129d253bca76936f066953b6a6f820f04225384a7694f7212a0c749b78fe6a9ef5384527820f04221434831831d26de3f6aa76d4e1041e084477a831d26de3b6aa6fd4ed29be3bcaa76c2f905fa3f2a793cf2706420c6c7f54f278c62189c30f862d1e160c7479354e98816107418a86310c3e4024a748edea9cb102c20e83150c62187ca7290091dbe53cca74c52f1f7a0bfc527850d1ff95396a7984130816107418a94e50a7a0ccca74820f042253dca768028a9f33f5c18d8f10a9ef3b6c7658ed906360beca7054eda9d20bf4205841d062a53a4a728a290d4e18c430f852f149e53b4a7854f3841e0844a7954f5a67201faa79c26d0051293e1078211149e00a2a78d4f10a1a142477454f19dd6143c81d54e98816107418a94e5041e0844779802904da1a9c7e582f9145253a4a769048a9df18c430f852ea9db18c430f94eb0a5e12aaa75c4df09ba0b52a74c40b083a0c541368fcb1de60be4318861f092214c4a718a4ea9cf027c16a54e5841e08449b754e38a164182a70c20f0422290c01454df85f63b6211dc173047523ee32a844711f54dae380807726d553761bf8290a9b702fc10f54d9854a0f9416c472d8e5a1ccc35a54d784e209bc19954d58c7a4a7aa69d2c300923952a66c19b034200a2a60c54d0bc2161aa27c2e706715036398872b0d694ed63c687910d694c5e236867503460922732c6ab0d421e6a6f3c46d031e09126dec6750322091a6c3c675032209226a6c46d033e091269ac6290c4616d264bc5e329813086331866519ed2c8e5918253166d25561528336867719043c487f326462b12067cd35191e033c4aa833b283e4c5a5c5c08902452b162a485bf0ac9255612b825918410cee71782551861033e69a8c8f019e325c9da8b8b04b22e6c19d8d8712aa2b1496194cb0f312b166c389551bce1de456280b90192034ca6388131cca19742268e550262050c0148d4d010e204c73283d308520dd4706834906e622b444c9473256a51646de4e558cba50324aac779085211140a8949f251a02e406d86170c36197472a8e650e4651fc4aa8899256a50cc6de433b97164ed412c8d8708522e6ca6680b901b63954a2794cf1cca1c8ca3f895511324ad46de833b0c2e186ca19433b84b22e6c05c80c901a6513ca678e6501b63954a69928d067605446f354d384b22e6c05c80db1caa513ca678e650e4610a4a3f895511324ad46de94d1880a531620494c8a56b10a419e94c4867710a4a3f89551132254c4558723158a4a340988143067600a46a68275010e0dd470683c72569533e32e844d0ff5513e12c94cf1cca1974226944f0456379c3c38e5aa99f) (ReplayFast.packedGroup 6 0x314003807e893f014c02884e71dbe40247de82ff1e7a102c20e83150c62187c20c852f1ffa4c042868579201e0e3c1b68d6e873f011c74f9001073e134c7fe439f808e3a7c0288f3d200207440298fbd073e09f2142c0091dbe40249b786c30a1e0a1417f8fbd008a013c74f8f3d093e400426681d127b2245646e8531907a020a24fc0451d3e00ac46d849b11ba20f40278f3d008a3a7c107820d010606cc0db8d711ec50a1630f8631092214c40048edf2012143c9b7840b083a0c5424f8045009e3a7c79e89151fea073c5fb8b051ade0a1468d4b059e7a082c63a84910c3e18b46c8813d1b0a363426785870bc6251c8024915922a1b7479e849106fe53746b782cb1b2240142678d84922b3cf4248861f0c5a403c2c694e8893f187c31884910a62002476f90090a1e4dbc015840b083a0c5424f8e9f1f7a143c361827d110a4bbc24d88db89923ff224fc20b18ea010c79e8291842a3e42006c50b16c50026006840b083a0c549b7849f2092002475d804529be187c31885311de64184285891480130034205841d062a4dbc24f90491de600ac99a8fcb009e002484284cf052214f484a86e30aee4182148c00d0816107418a936f093e41240158ef3266a3f2c0278009210a133c7919269106a4b5495490608013412484c9049266a3f2c7a788db106a20cc96a884f123e002436986f50522138491c870f00060b041658fe7268a40b2148cf4f209241dca7193c480131b4c004805d00b63f9c7bd86f505824d6c1c88291205a41dc1af81cf27d1236e46d8939160a41da99ac87b110a4bbc84c8be520c142662649060893f00ac029804700a2537c7e58ebb1e9e127c46d907712723dec84c807b00ba433c7f35099841e08340d98d718b4e06a2582c3911ef524e602d81b700f5236e0e8808309a6418224fcef3106a20cc976891f26321bbc99b86950d9242148169099160a0b147f3805d27820cb4791853d212902f605880c4801b102c20e831526de003405e849f05fa18c430f88db0a5e3ab42868d7091b7127c17e820b008e010c46d8f451f32085458d809318c1236e30f8631008e14c417e89388de3024c68d449f805618c4205861f08323a340238045008614c477494df1db2236c77786f1093e53c499a84ed2722025c1678bf71dca0e1c1ea8d6ea66b3b34774861f0c5a3bb42c3855d1b19127e7668ed91dd2102c30f84190c5a3be41c7858d093d236e485888525de4f4477540bd817a4dbc015820f04223bac46d92f71dd253c436184c91aef4f2c24d48db817a01e4006936f0056102c20e83150416537c76c86c511b6220444288a1272a0d1429e8ecb023e160458d825b1da5236ea6f93191db102f646d82fd00f200349b7802b0816107418a86310c3e14bc6bb850d29e24174029800504ce1bbc43e8885272a14f408f8f1700b202f42c04d778c62187c29782fd00f2102c20e83151ae304945b148db801a4dbc46d86310c3e14bc3628967110a4e54440884310fa099c17e80790056102c20e83151ae201ec05e81338a7a047a05ec02b04162d8c58d897d0a1a53c405e8051103204cc7a34d71800e0164062850d0a7a3c5a46dc00d05fa4dbc205841d062a18c4107861f042235c499a88db25ee013c3698285059614c4a7b94f10816187c96b8d769b23082c63a861f0c5a04f409b8d8d17ee17bc2c34d77841631d46b7861f0c5a36446bb813d026e36345fb85870bda20446c74d779ade104c20c8f410f2e0f2c3b783bb1aed53de30f86310a62102c105862d0ffe1634a788d6f18ea36446c68789027a3d5a46dc2fd00f2236aa76d32d00fd4cd617e840b083a0c54318861f266a14bc002850d1a354cd617e840b083a0c54318820f0c3e084497b8531266953a62af8d8ca66b53c468d4d7185fa01e4006840b083a0c546b880c3023e2d0a6b8c00d05fa01e416088db8a7a102c20e83150c62187c297811f000a14345b148a3842a3e9224fc55f06da35c2006c41d093e0c649b7840b062a0034015933511b63a3402380451dd2537c76c86c31145528e976889e91b70bf41a0889f126a4bb446d827d282f505c02980471d31505e75480451f814cd6318861f1dea3afc17e80470a62413449cc50f122b346c0498b62801b1074209849f066a0c649b7802b001a537c48a86c511474c64389d3351101003620e8413093e0cd49b7840b062a18c4107861f04224bdc298804f0422083c97b83190056083400689390e26291c17e8341113e228c49a939511b601ec7a281b3036e073c7b5901b264f0ec49c147138422083c97b871300fd24e677a904d05fa143c68d8285054a0af46b78d77079640c2006c211041e4bdc49c800d01061c4e41a883725aa22841a082fd1dd21b0ca78849a801b016c108820f25ee08340d99327001a06a402d800d233a505c2d381cf03b63d22006c7131da200347b554178e263b9480d800d85fa143c006532780b63d4c7bf81cf233a40c249cc0071272291a6b2d4fb2099291e77484c91dd524e617e8341113e2104a7880c4922b00aca6f8ed91f9a0d0444f88a3126a21049ca88db1f82014479b876b00f6001c52380c48ed7083c10681b3039e06dc7df8f5f0ae70ec40d3449fa6de102c20e83150ae6537c24f8939122a3a643b593271f751dae2b98939122a1dac74c840b083a0c549b7849f29be))))) (q (q (q (ReplayFast.packedGroup 6 0xb5417c813316853636697908900ba00b428584c900fe20d441992d5123e126c34a887d921a21f2697c05d005a083c108831d065a223444888a1272a0d0403f82f909923f2497b9044968b046c5a241fd805a07f268dc20f0416013c1be81f502c1031698780c490fb14f478f45c18fbe3a8a298c20d1a3502f60038d2f0e2e14c42618055083a083c20584190c5a08446b386d725ee0c3c2e08e8d1d323ab417c80370dde13444408eb310861be429e92af1d22047c2d280bd12f6140435a84a70e821e2c3bb45c188161074108820f0a62359c97b830f1a5e130c02a820d09ae135482c8eeb2732001413382f90dde14f4957887d110a047c78b85a7272a25f459980b100b23dc42e085809a5f14c410782111a5e4bdc6b3cd67099e53ba6b3cead098e3aa2697c53100aa08441068d2f1d1a3afc74c82f90dde22044508d6706823a4418c8d6f824a045a697c20f0422135c26784d520764164775939920c6001417c86ef11022214450939506820c747ed826f219e00a47b8805112723d1a651d07b1242410263ac3691ed530b61d882da8a6331d400380550fb634bc3818631041e082c30f862d042230b482c8d6f1f8e09b497b8029208214ac277804f2552142c2c38f4911ba328c72981390a6135be18f81bb00b241ec29e8f1a985b1c0c003805518ea1f6c6978c2d0ecd1abe3578740985b3634016820f04221c5c37c8d6f106a4e5496a892f185a09b436c92f71b221ad47bf92a925a6075437290690ede41b27bfc7c30f9e41543b79050985b00143e192a9185a3f042d284db09813646107821104da4bdc014804f1e8e4aa47a24d6f805a020c934807f0366016c1b48d6e9b1b1bbc18f81bb110a016402d9395010606cc1b48f7f1adf14f47814d2f9dda34bc76c86bf006235bc41a939525aa4bb4497827f04c63b6c1378d8d0e0a3ba437186e509b63bd461685a5255d36361af8ed900621afc205861f093a248496985570f0e3bd437086e51df21c5c616816b0f3135be041807f0366016c6b74d2f841e084413686d925ee00a4774802b009e3b346978083127206cc6b7c3691da134be41a939525aa24bc0ea892125a63be477a86e50dce1c5c77e8edb0ede4cfa63acc751d523a349f08eac9a37033c74b4c758fb63acc7468055041e084497b8e990d7e1bbc976892b0e0a1b9437387cf0fba3b1c74d8ec31d46214e2d288528ae700b4107820d010601fc0d981db038a01747df8f5f0ae63eea616cefd1fa20c7c0dd8059215214f47974b058e2e4cfa24fc4b1019d09f6107820b0c3e18b40b193b902c1015602a827d0fb6401202ac27d200a2c1402a849f1d3e13547fe449f808e3fe42638ffc86d3083c1068d7080ab09f48028b050f6e00ac8008edf0c62082c30f8055008e01140218ff91f7a3cf47fe852b2552142c46e882904fe4c247fa81f706d204dc635809919450da65f580991859015613e9005160a1edc1b4802b20023a7c24f807f0fba01547fa47b78d7a1afc7fc80531f79015641a92ed25aa00ac3e1901517ee1edc7fc8055009e3cf40ea900f0ede0dfc3cd40558056082c7de8055282a09fa3dbc02b00a601447de8f3d04fe0d7c1b687b7201d2fde97692d50056155c24e8ff900a63ef463a827e893f083c106805d00b63f4c7b185a703620edc1d890150f963fd21b4cb050056006c800827d200a3b7c0038211041a1adc36b86d90daa3fe47de900f17ee3a7c02a84cf1a36155c0ab849d11ba20f441483691fea01fc02e805b093d346e8028e9f099e3ef41058d1b110a09fc1b4835f280e3fd268dd2ef17ca3ff25fbd00f1f7a3fe4205861f083218b40218f3d0b1a0e3c2af836d1a5e024c5bb4b05a00209f48028edf000e083c1088ffd005209b41378fbd1fa600dc35f86e7160a2fdc382892b25da09fc63a84db07dd31d62bd85791e7a0db48074bf78d4e130c26a84ad1d3e15e41e0900f0f7a4052582cffd1dbe3fe448ac4c70aed0a46129854684fb083c108827d052200a2392c1db01010a46392900104fa001c3668edf0c62187c7fe82911ff214ac285875d201a2b4c400923920290a461368fbd0816082c20c93c309ce3cf42568579201e0e3c1b6829113b51c962db840b0416189c209861f041a1a247fe867f13ea3e4424286a9943a094455a439f841e0844a0842858d521d0213ec285200209f47fc8edf073e3a7c2668ffd0a161c9479e81d1122a4f12392c4cd005608340278fbd17ca237441e808300fe06cc0ed81c500ba3fd424fcf63292a3f4a1cfc27d1ff20a1480080431e7a1574316861f0b0e011476f8ffd263a142c1cf8d52850b1bd413e8ff900563b7c1428043009e3a7c7de8ffd09922f9446e8391107a3d8c02d807e850b3cf401580070d9a127c0228e9f09c21c3c14282c11fa5127e13e805509da3fe400386cd1dbe3ff498e850b0e1e0e7e7de8f3d0816106404982cf1fea0e1c1b38b7484fb00ac00386cd08161064029804700a23a7c79e827d09ce1bd41428fd30e1e0b147fa8387073e15e43cc873726010e7e3e9900e850b01741c8894724723d8c2c89015036e049c49c83a10e4a060a13ec4dd008e3a7c8008ffd09a6073610680cf1f21002636884e70399001e9b7800920123b7c1428ff9073e014c7de82ff008e3a7c015827d110222144219395093e40147fe850d09aa) (ReplayFast.packedGroup 6 0x3c1078211018e09b4102c0450051031e06382051f3d031e0638559883a104c108820d022e150e29e8334840b3bac0078055083a083c2058211061e001417c8205042a026c01485058416083450189d7049e269a10ac20f042228a401442058416010c0498f47042a31820fec34105f20014099c04529e5031e7ed8eeb001e015420e820f0816104c10883331e2e0c6c4bf8029008a0c3c00282f916b102f63ae8fcc801f02f402a8007083a083c2058211026609bc014802b03fa3bbc75b905d0a0a1b5c97b8051061e3f247a582f9018e1404102854320e207440418835106e4bb44509337068240a418c920f07260ec41d98f772122164c00745438422083c137802900a23d2c86784db1eee252425381b70bc62fd2102c5010422083c137802900a23d2c97b8fc90816106426184d30a82252425390710af2177c846838f06da35ca063ceef0422083c97b8fc905f209bc01480511e964174015820509a641c48678f77018e24e2102ceef0422083c97b8fc905f209bc01480511e96417401582051eee433c83881d10106031e41a88411146031a282c055017a07f482e8eb71dde0844107813304de00a401590450992142c0ff8fc9009e3d2c28282051eed1416108820f04de00a40158eef20ba07fc7e4804f1e96142c264919d2052073c2b9420580b606dc2a141ff899234bc43d41fd800e1d7400386cd0422083c099826f005200ac318841d0c4e104c30f862d03fe14ac0fe82c50b1e03e4428884d067216d44a39409040a141483190591ee2156483645058c4e18b42da8505209a410482a85591ed51416313862d0b6a170477690810a1614122e0c4c30b823bf47c2850b00b607142a1c5431a3201f22e0c5050a163bd476885598b2620045da450597461e8c5d442058c4e18b42da86310c3e14ac7468ead1d523a547598ec70a16164c5d141fd826607fc0fe8631040a187c29580550816104c24085051d5a3afc7548ea3098a142c23b8eb31c7a48e47e145058c4e18c429f87011aca090491c899725d2042c2ac84c9203e14148364559a0364154282c47710022e52120c2412082132482c4241899a134c81d4205948e3a320fec1ff0266015420586270826187c0fe84e1040a1c34240868901f20c641208eeb1dca3bb423b867f1a810906318861f0a560904282904120b2142c23b8d3e8a0b076c41c80828483187c3138689203e406c812850b0cfe39dc4068e38840b07f427085c11d6507f6318861f03fe14ac02a840b082607f47468ead1d523a8c285848108ee38a20fec6270c6214fc09981fd058242620fec0550c4e18c429f80ef041a033c09989490c3e07fc295820f000e1074102840b04160c3c84c87cd02da0e4458e8bf30366069c1528d6d05f231cc6678d851b16191c3f28cd70cd609046b7850510e207f428588c30ab241626b7d01b03b641026b6cfbf03b63f1a5f9c20d019e020c41a92ed17e621ec7c44bf3841a033c7cc4b1d841a250e0678ed28f9b189c318853f041a033c4a18ed305f21f324a1c6cd0e0209bc209841916c2042c90783bd0f561ad46c5872b100a36223e6c0051f7e3d7c7e081c30a1615ce6be808283ff001c3668211041e04cc137802900aa18c420e840b0416189c20c92f709ba014418789490a7e35bc4a18b1d1df20e1c3e6876d03fe4c3c6b682f9000a3f1c2b98f37106e1dac4768bc3017e150a3e6d099081610641c389490c4e18b42da816d17e6483c0cb930f1ada0be47e38fbf0f9a3f426b6c20b18e635b45fa8137266b3d240ed8f40a61f102c20c83871db23b3477281cf06ce303a5f9c20d019e03bc102820b02160a9459c8b2516c22dcc5cf8b8108620d243f284630cd62fcc120509981f241a60858b4a9df3189c31682c50b1e1bcc2da4b1d8422083c137802900a2137497b87011df20b1458e4ef9841a033c0778701040a102c1058419070e265c974810b16722c945b08b73173e2e0421883490fca118c335823f17e721c441182ef05e23b624a1c0550266102c20e8211041e4bdc1878d6f09ba25242c8826f00520144015870112863bac76c8ecd09a63bb491c83911dfa3b4402d8127036e24e49d388331df2508c9c88183058a0e6477249438c4e18c426e853f12920844107826f0052014497b802b081610644a180051e8e0be4834905903a2426490d8387203e0d9c5ad8bf30216065c90750999ee224e441a92ed266e42649fb50698e020e447b8805b036e24e49d3883520d24bb49c8933721330b1480f494389ba2524108820f04de00a402892f7081610642698943241e03e41628387132e3f1c7a4902505f2073c1b38bf3032e07fa4cbc413083248e41c883bc9287084410792f70216250c7e682f92131250e18c8211041e09bc014805125ee00ac105909905f23f1c79b923907223f447af805b024e20044cd874d165e265c4a180bb104d42665b58b430816104c1628481101a2d7a6b7c211041e09bc0148051092200ac746941705f235bc9fb4fc390023b1a6b7ce93058a3a8c99b8881114211dc1a24133826618c420e8627082608441068d91066a35bc29f4f7f9f863f0278dcfdb09923f5a729c05d28820cb26c8c75d000d3636041893903a23d841c88fde9a5f4b245f24133817a015420e820f081608447778eb720ba3f8c69790891b1a411497b830f1f92)) (q (ReplayFast.packedGroup 6 0x40b4804831b121e223444888a1272a0d0403f82ed005e48841be8f4e90333dec7918fe7083a104c20c84dd05964024199902d07720c6c1ca8daa82ef1a6c7f3817700ae206475d84d50992134c1349085209241dc7bd807127863c8c7a7802f16360b2c49c881f20592c6e3698850903301ac0bb469b80ee05da24fc1c3010505de0038ef3009653ca003c1771e4602e4038800682ef05dc75d80b900d6001a0bbc0b902ee01dc0064177817205dc318861f0a5e1354264908520921b440df8015000d05de05880591fce05dc7bd802d24d220cc07a831b201105de7f3802d00b209a4934883510664b5424f891f05460e4c0bb449f8d2a1b9c3769085213e1db426e92ff209109a626a84d3210a0e4483b4177841e083403a81b1093e3ea207ac269108a247c150829d01ea1a6c0bb8818948f135437392d8928719ac11f47cda67a126a378c25319e117066b394e5207502ee105820d1a8231bc1288cca801f082c10680bb04160834007458f8cfe2d4a2bbcb3d049e2caa2b9cd410a0b20346b043f7840a2e4419dc80d177108164058817172907f67fe9063065a3f6a0ddc1bd1ca505a64d8824f141d03e603b80f8817702ec58b8259165502ee12f825116790266205841301322d4c242881716910266313861f0d1d0256006809500e23a4204bc31d286e0cb204ac00d00ea3a5474f80771d360c6c20980ef083a0ccc077820d02363a5c1198b3480ab00fc36583f710f5003e5918b90801b001c0b4800d001e1d7482e400f801e02ec137820f042208140068eeb00aa02ec0b480950df60adc18c800f000a1bbc44088a103f9025600780bb04de003402a841d041e102c10882c3057e0c3c2828029000a407c20584190086024c7a3838706ce2d6a006c6310c3e003c05d826f169a14ac02a841d041e102c1058419042202540dd82c705860afc18780290086024c04c8097070e228c00684c706763d1458d8b01026e2d6a006d0451f920be400643f7a592126a0ddc0bb246e05a204ac169000e15cc02a80bb02d206ec37d82b70632003c137820f042208141378b4d1dd2131c107821100523b641378b4d1dd200fc35e80431d9a02544268efd0dca4b4c975892b125a157497688a11dda09fc1a181f706be11cc1fb409580863b3476c840b08323b941c383671a5a02545a341bb801e02ec1378b4d1dd208341638eef098e1f3404c894282d3003c05d826f169a0154107820b0aee163c16182bf0376170476c8eef1dea3ba4772803f0d7e131c490892b25aa4bb424e827f2612155c1af8ecd008605a22e0c055001e02ec1378b4d0aee163c16182bf0376102c20e830f0c62187c29582bf04de2d34318820f0416189c108820d0052024c04c88a30a7e045c18c8a47001a131c37841bb9dd640ec831905d203e00140dd84cb20b20f043e5906c8b1f15dc00780bb04de015410782110b82163c775905d01f200a418c8045000a293e38986ee8b1f003c05d826f041e08441028055001e02ec2bb85c10c62187c1378b4d0a5610742058413061e1f34015804301f20c6419c858f148e042c0064a47a08a3f047bf94a30ddd163e7778ee9098e163a3e6c20f042200a22e0c1330a0a09bc5a6833b0b82131c77786f185f23f222e0c26f169a0cec1078211005200ac021858f05f2142c9e68fc88b1f082c76c8eef1dea3b3436586e325d624842ae892b1dda4bb4271827f027a31a22bbc00f0176001c36682c70dee1bc2282ceeb05f2001219dc5c11dd1031e09d833a8177003c02a841d0816104c108820d0b1e0c3c05d80c70a0a0cd42bb81168de313943874577841e082c108820d0aee1bc40148a0713b228ac04d89a9049e1f3476946f18c62082c30f820d008e024c048852b1986318c6928be3017e093c769457796b25382282c53d01750856105820d1402269412789d2818f02ec205841d0b1e0c3c063800f00aa15dc6c880bb00aa003c063858f08161074187820d04220c6408b88390a0a18c430f8a47063a3eec17c82150a561bc47eb4a478c62187c7e682f9042a14ac82686f18a161bc45274577841a084418c81170a7a20e428285771f760c747e6457785f208542bb8fe31fae3fac26381ba8aef0c748269089098e1b9c2bb45059db60c7477a4215969a011c10a809b0a0920e67c6831d1f5d02ee205841d0b1e0c3c063800f00aa001c52380bb1e4e1d7441c82f910961bbc440888511424bbc5cb92a929f12e5e36b8047169a25ec10a809f09562d3439b8a5d14b220241a2484b9e3e0c6c7f148399f760c6c78440bb80aa291c209841d0666102c2c7830f000e18c410586271072290c4ec82f901763eec78480610a7e03dc42588910eba3eec8808fc89073031c02a8a4708261074199840b0b1e0c3c0078007041e08445a6883900522d845ac82f91f82131c7e44b5996b2024c68b4b618c62189c58e4b4d841e084402380289073291c209841d0666102c2c7830f001e18c4107820b0c3e0844295883900512c763ae853e907320e445180931a45291e063800f00aa001c318820f0c4e084476d8ecb0a7e2c7401480471dd2291c3ae92fd1ddd2c76209841d0666015476d8ecb063604844bf4a479dd21d742638eee91472e5c59280bf16c120e604c809516322d3405f8b428f9b0be47c445c185f23f022c7c133001d15ce3ae8eee818f) (q (ReplayFast.packedGroup 6 0x12c35e836900fe098c29e83b79242418a131c0591e2d03d6007881d04c600540268049009603d43db83b70a7a291c35e836912424b4c7e68f530dca15fc854903107664d5418c876b11ae2374450883d10520d0c041827f08e606cc443476b9242075446890a510a6328a1b4c015041a24ac49792d525da4e5424e807f0106016c0d9876b1e664c9c1b493348ed72d643b54a47841a3f047a286bf209a1b8c382892b125e4bb49ca9309010624e480d81b3264e3daa1dbc04d0096012400383b71f823d1478886bf00b201fc41a939525da24bc13f870506da1b94371905120aa291c82643b78096012403c800704160edc9888501024603a41768ba3106a4e54976892f121624849698f370dca07545a24ba380fe020c02c8f0103923c1a1dbc20d11ba4b5441e892b00fe020c969805900b606cc3728f031e5e0edc9c14b59827609fa5a2cfcd1fa23f3c523c7170ede1b5499f47b784c61edc007804b1f7a01347fc881d00923cf403c8007041a3e4406781c909de020c41a92d525da2fdc0ea827f201e0d7c36a879b0ede1f0c80a40f5801e098c0248015103a03d403f808300ba016c0d98f391ec20da40e88fde81eb003c131804b0092013400d881d272a24bc5a280f500ba291a07ad395125e20d496a80071fae03d479c87170df207549698fed0dca1b547f8876f0d692d167e08fbb0b571af4148c6e70e09098e40e800f000e083c108881916b214042928263052201fc41a883325aa247c5a293111f823f5c136890f005201c42d54291841e084402b805d005209b47dd4263801e20745ac80070a4a140440c807904ea0b54131829100fd098e00385250a0220d49ca92d5125e4c441318fd68523083c1058211041a015c02e80291fae274c500931111ae3e34476829096b3206440e800f00f2001c107820b042203ac176830d05aa2d644858885272a01fc041805700ba06cc01482151f192d660038211041603ac18682ed10323ef47dd805d0dce025c03f8fcd10664e5448f892f121e4b4c5d1481d801e01e4003820b042200ac0198031005e206440e86d70a4a471425780eb09b60c347e38b591e6d2e8e29e85aa903b3f047a286d9166a0c3414b837d05b1021640e80eb061a02125a6c501013220725a2c5010a4a3ff49888ff88d37082c108869a90970bb4075481d8a4a40ea2d5c20b04223c442d58f088d3700ac01980311ff23ef42d5c525061a03aa04cc6bd0935003e006807900ee01c400782d5023e026225ac6eb065a0a841938f0c81eb3f8c7f589211fad003e03c800d00ee12d416c807100ea015c00a811f103a003c07a8f1f09aa3c5a07ac4c300f2001c2d584d51ace135c7b88eeb1fb60fbc82c802d01620c6c2bd80f51e8e20cc49c45ab9dde3ddc7f1884b20ba00b405884d301ea41c44198d1b12723d2a007c07100ea01dc02b800f1dde3ddc78f8fe310961a6a007c05700ee01d403885ab0c62189c007853e8b573c5c7b88eeb1fb62d1401680b1063616aa007c021000e1c5c36c86f90d6a01c403a807700ae003c7858f031d961b9c016807f10664e5448f892f26fe1c1479786bb0ede3caa007c07500ee189c30f820d168a20d441992d5123e440476d8f6125523f5c7c680cf046606f426d8afd0d160fb40074b45810649a45a6481d801a01c403b80750042001c7e98f0d200a3b7c7b18ffd0dce00b426a898924d2403441a8833272a1c5c37c92d5123e24bc954937f1ff240549d2881d201d12d60068079168a40147fe84d509692d16006807100ee01e45a2884b174612d603884b5023e2d2a5d1c4d5172f3f6c18d8f16968b104c0068071083a01dc199807916892cd60258b348f8b40543e287bb201d1f1680a86f7272213843e2900096b3160c3ea8fce969b3b4c0de8ed0969308cc7bb4b358db20c341494b239e7a15747fc4b1b8232003240fc01500820032195c6cd10a108de996856e846b08d411b832a800f001c83041418d920db40a0469b805a49a405885ab81ea20ca0ddc2cb10a105de18d81c3072a160499c829c800f207c0038ef30d3601340dd8f2302ee1074107840b0416104c108820d103201ac26f8fe700520e7c26086a7095a0c4480483330b560c6c51589d9140e3ea4911809b049e094c602481f837605dc0038ef3083a102c18881230b552066107821104de01dc014469b82ee187c31885290376001c779869b02461074205820b0422010418880ea8d3705dc0038ef3083a102c18885aa84d31b2c01f932f263106ee80481771f96001c7798631083a083c205820b0c3e084418885ab02323aec7d4803100e21a6c07580290a5209bc7f3881904d214f47bd81bb2129206602e81771f9600c410680cf00fe13749ca9085125e098a34dc1771f96001c779841d08160c442d581191d763ea4106804d009241247a784c90d9607240678083106a4e5496a892f27b241dc27090850a7a248484a45ab8c62082c30f821101d2038c026852882ef001c779820f042209b4025802900ae05dc34d8fe7000e3bcc02586310416187c108806b00e23aec7918819209214a401980eb05da402418d85ab00fd206603a8f7b00e23c8c0358ebb00ae05dc34d8fe7083a104c106881920120ccc18d8cc31a46136c25c90771a4e07140be940490333c8c7bd81770d363f9c0038ef30096206484286e72676) (ReplayFast.packedGroup 6 0x298c3d2942f04a23ed20ebc00716c2003a02bc27d01ea00140078079000e083c10586270c3e08441068819281e015c014826d03fa0aec0f9903b1f32033c27081d7208107ce40c8211041e00a413681f3006601fc419891f065a14f425a41f383e63f5a15dc26d00f2082c313861f041a017402d8fdb1f1a3d841c88fdf03af1a2c0eb8681138628ec4fa8a1d05a209441f68ab483fb001440c81fd00ba016478541fd800a206407a8211041e015c014826d04fa003c003940f0eba07f20f9c20b04223eec19f81f304d1015e13e800f000e503c002881901ea082c108805700ea01c43ae8f2703fa2cd418682cb01d6140415d803300fe20d441992d5123e24ec24d8695054248647f542bb9ed63f5c826901b0dd64cea0fec4b5057640ec0fe803329e912d610582111f9a4134018826900fe0bb441a80eb25aa331a15dc20b04220aec17680eb0a020cfc19681cb11190cfe7dd8fd7006253b466242bb812e3eec1348fd684fb001c00786310c4e07360068071163906a61608b3481eb06a407a80711e1a001440c8fd300ba003c003875d201a12d4193888d270e07349098ede839b503c46d8ff8835303d40388f0d000a20647e9805d001e001c3ae900d12963b7c34d898881eb001440c8fd300ba003c003820f0416084400680290d36503c1368ff91f7a1b2c46d80f5200207340d48f63038a020441a92d525da331498c81f38a02212a0d4d0011ffa09b403c840b0c4e104c30f81a905a211fc7c8868b0d0202ea0d4d0011ffa189c30f862d0352079c2c38b231f221a2c3408ad883534004107861f041a06a413e94c11e7a2c8c0e889ba839b003c003800d281e3fe446d81cc81eb3f4c209841924720e44270901507863d8c1d08a90800b0054006804d000a3fe446d8015001a01240028f3d00963ef40268ff90056003c15d81f31fea208407a900100b60e447b142bb800a0054006804d1ff2012c7de86cb00923cf4015800f041a3f4c02e807f1f2220d406792d509c24f6480041f3858a21343e240f58d12073c9cb8884817b097c12c8bbc810b094c5e04005802a0034024804d0056003c003841d0826001414c808524720e44270875d066a02f46b28e5326263e7c2648f98817b106420982990786083406788391f6a3d641d08daa810b017437a804b00920134015801b002a001c3668241010a02f403f8833123e0cb43ae8f52817b0134120805d0056001c03f883510664b5448f832d017a4f643ae907a817b012c00386cb01790216120805d000e3d147e0904101ea15bc72993a710664134828891f0e2e1ad43b790550dda243429e8f10800b001c0078015001a02e4024804b000a021415d804d00560cfc2c7876b03a2020c41a92d50fbe406c0f98fbe8ed741047e390250aff1b2c2bf46898d9623ba2e0c5c1160604e458f45c1827a04ec57d458f8c5a187c00a800d009a01242c38007083a082c20982c50eba4e7c07c833928122d3c58c8139027a2bfc1ef8b46867f003c00a800d000a021400380b90092012c15d841d0c4e104c30f8f471e920cfc7a082c50eba03e419c86892812163a19fc015001a01247a381db010620dc47685450d023cd215dc0150d9a18c42058627083213843ae81830a7e0e1c4cb80ef241e042c10680cf04162e7c5928b3916e619ac2318431047e21c4432821f043218f4321813717362e642f68b08810b00140078015001a012c024804d005608347eb8f391f761b2c6c6883525aa0cfc7ef84e1019e3e32002c015001a01340428f1b001e0054006804b0092013401580070d9a13241208f47000a0e440c186cb1ee2407c49c887f11dd060e1628850810b00540068049009a3d147eb808501eb074415d9040810b0054006804b009a3f040248f45001e130c0158241128e164437a9239072241547b5805b1272049c9d3883320a2508c9c88183058a0e6480d400f80f2001c0078085098647146b380f4857706cc0db8c7481eb021400780070986471482284c920b9021604285c11fc60174007900501ea41140198007041608443b5801500e20aec78f807f1f9220d4419830d25aa247c07593c10a024d923b5c085001e083c108876b1f9209b402580288ed7003c2e080851fc6401402e80f5208a00cc03f8833123e0cb4844883525aa01e41058269198a0bb428093db01d11706042800f200a03d4822820d103201240258f4b1f921b2c2bf85c12052016c7bb9327036607bc0419071106a4b549ec45c1810a003c80280f5208a20640258fc90d9600cc105807f04d220d417692d509361404074807906d34f6c3b342bb81ea411436580330416084403f8269106a0bb4131d2d5057603aa07ac00704160844026852501d60bb41868fc901ea20647f140f58062017403f883510664bb448f9319065a1a5443e9088810b003c03c80070416084407a8263005600cc018808484c703d4007826306d217043db4369801e03d413183690b832064026903a86d303d42e0820f04220da497b800520c63ff47ed86bf076d170602b807700e23ff43b58fda84c7098c07a85c10f6f3f6c02e8ffd0a7a1dae78b94f5121d1706131849101ea0da21dbc05d12490da603c90630dc63f6c02e85c084c72064007804900961af41b480f500f2001c1058263106a4b549768b4d076e14f4002890b05da4e12131c8190092)))) (q (q (ReplayFast.packedGroup 6 0x328e03492c4992f16fc9584c7d901a3a2a63ac171074d31ce0b68248963b195c58e4c698cd6180a631c67310793186140831297ef061c0864bf58e760c4a5f9c04d0b0d07be0f78248847321c411c4be584e62d225f1c50f24bd255e4ab852093cf185c4f3469d831a1a72088c18728ed0436088810c840317a41004bcda56a2ef644c8868974701cc15b4b978292056c0144b7387ae0f3460d4b1f8ca62c7a58dc70d16352dc6222935e96c353341244b5982ea07725a7cc4502fa2f6a5a6cc1b1c3e05cc674435586aa1dda38ec4fd0e392d261a98028968f2cd41c74b4588aa11446744b3980de4fea592c28105a90a361468312964701342574b1f894214a258ec15f045d1ede32b87b696370a9405082d89633204c7274853888a214a548c17d0cd208f2465c8cb113529a63a88a678eaa1ad2523c27505b528ce222928c942719cc29f49b585c20c424cbc7530eae1ad20bbc05d02ed262637389228e4b017439249758c6e520201ac03f0069206626392fc8e97005c4ba437589ee1d2a0dfc819037d0256364809483ff00c40ff40c78866031a046c08d06e9252e2a68c9692930974a6a423b8cd208ea49cc02f127124ee218929e921f110ca33490d80764cda477c03717c9152e03093c0869f123c2a5426b84d60d3a40fc435103d148621c852091bb00fc66248db8dba537246bc4cd27ad075601e81d4910f079ca4a487d886e51fa42bc4492141214e32b928686c301441b0485180ea433a426c46925150eae21f822a86f31b641d5427d86f209f210ac6db0429212e0299462907b01dc4a4483980a64882414c4691b0d207e32394da903b191c42b94da8f8b19c42f6868c8f6f4a3411680b302b91dce3208139087208723b5c2a526d118a6294852d0c5202e42c6813104311d2e995852a8ddb0a9c16982d10eba019419b46e581b2527a0d1c1a327111a6e982823c8d1319a40b9823c8c4f19dc2d6c1092539163e2358cc88ab3063c23683b88a634a7406745218c92087a28ec65b045912d639f84888833173471543ab80960c3414b43a98a3a1484319439f8daa2c1219fc3ab07f60ea215dc04904464f3c9bd427d82561dca120c05d25bd085602893ea83fb1a5c33984e50da24c7c5e686530a9a50e20f9c03f0d9612720dfc6d109ba06fc03b85ac8363194c27b83168267019c09481e5035902ee1278257165502561b6827e80af3f14150400784a238e2002c005000e02ec5b040058266001402b8eb31d5a3adc2688e9f01763a4404a8007041608440d888191d360c6c97e91011d52223429288a101d60bb41a041b19d663ab475b84d11d3e025400a804d00923aa42778e9325fa07cc2ae8e9b25d61b943718ec71d7e1d641d99354817701c4099800500ae3acc04a86270c3e08347568e970d161a040d88ea9098a033c27781fd00ae001474b840b0826121405d41fd841a3acc75484c50e1a033a0e6c3ed05a106c6107820b0422083402692f7005209bc51d89f5143a0b44128824f156a0fb44e1405780ae06c40328b1a8363001c09981b100d6130c40f8631083a083c31384130c3e084400691c50d16206401483330a7e07340fe8ff920823c447cc8fd70d020c6c53441fd898e13143ae9070839b104c20e8333041608340e68f9f14d2281c12989d88363015c40f820f042201ac0d88029041a033c7c88f07082609bca6b8a6706363e320d8c81f041e084404f809d0052104c13794d7145608547c68f0706363e4202bc05700d6003202bc81f00ae001a099c0070362207c035800d00ae06c403584e3103e2064108820f005204cc0068007238a0e7c26085a70782106420983c303fa18c431381190a7e1d747d28f1f1692082c30f820d1402273c04d89a104ba06bc50e41fd801a207c20e8413041a1c0c0eb8119066607f47fc8f111fae3dac7cc831b048107f613e820d03fa026c26380cf14262a444da81711eb109f6209841d066608347cf81cd1ee23c5c120c233140d07f6209841d066628cc51584c70399075e05280a703ee0b4a0d8c005000e082c04a81fd0986138426d8ead1d6e3aa435e81b1103200ac024804b1d263a640eb8ec30daa090413e892b12421c1475f86e50e2e4cfc3b78ec684fb4b54976931101ea140417680e8848307f427083688363136c75484e11d6e1af474f84c31d361b9c97e92d31d2224a448f853d00e23a6c37384c31d3e083c1068ebf124a0c74031829f09623a541c981b083fb00140fe8eb70722001c36682411d3e104c20c827d00e214f491c8ebf1d2e042c15d8183077a483a15dcec70dd23a5410584130832083474d83c300c60c741d0942f19aa094463e427d800a001c0fe8b611d6d07f60fe8005012a001c8e28d66848307f40028095000e47141208d671d6d090604a80570d9a025400a875d0092012c91c8ec71d323a4c1c88e950c62102c31384190a7e15640c18ea3132e0e1c1cc836716e107f6002853083e73a8c04a840b083201240258e93070e3a6416d8be883af07541b6874a839b2e5c7fe40f5807e1b2c98c405784160844071800f8e760392002c00f000e18c431381cd000a206402b84c3000e471407a805d1e3503d602b84c3000e47140028819001e03d420e820f0416104c20c8211041a075c038853d1e3609046b28029066a0c741c892390dd6281c4ec83c314de) (q (ReplayFast.packedGroup 6 0x1bc2934c4ab00361ad279acf3501d538b62eb8e2c86a7035c014414d86a60532932c6a70d621d020c5c35303150a163508284a4bf06ac0974c99941e094c4f14c5384b2097c4e74be397c6498a5e9c865043d1bc613782d0817b02f43788c98817b096412f8c56810b02f404280bd17a6097462940bd84c202f2042c2570109494e36b84a696471b5c591442d885610a42168c78987b176c61e486f90de08f261ec5c3187938fe2e185cd1c7d48f6222820b16934af45a48422a39f0c8418d91ce973317342eb8b98a46f0c8418d923ca4570c9c92946ab8d561a843ca451d81b6147290cc257136139b62ed92188833175c20c4b378c7618e431b8e6c960f2cdc58352218c3204ba59bc25704c22cda90cc5cd18452c1e57e8259160d30f62e68c3ca42f19842ca52138cae215a8edd3dd1521472e0848dbca24304246f350cf8cd205f412150a988da189a22bc45708aa344a7bfc207027a3dfc7a450a588be1a22850c315009e51b284fccd1049e2fe284ec6550a361fea84cc7872019425663a8349206222d2848c5c902e63bd4344508d989a4226689824f197d421622e90448b5b19dc23485ac969f0d248184b4d969e2d32840c65d02d5412622d9048a0c71b743cb5001a0c640046fd50638f02418a4a5c657129541ee040887f2631402632b822c9a1b402435a4b4f9a1a2d3a7e5c14f044d3ea67e58fa886bb0a5400f86a506b941de09c8df29bef37cc60885bf1bed3d1622d8f448227044c19b42b385660efa838c4310c8648aa836c2070412316a82ac65b029e41527c2c1891f0931ce33b8c7296c319d45b04f0d88ba3c3265ac1371969418e3bf8df2a0c302e4961505d8692403282cc42706e5415606f82289b1b4a4c81442a985523dc2086c10d1b1a00a23bac6fd0ee941462a484930ac1413609d8ac4a08b4114634504990e622dc63a504590e622dc820c7a518e940ee22d84631c4940c616e842f104540b621f935698eb0d241e48c74a05310cc3f9502591520dca80fc3c906e5406e72a94d302cd0d9622693568607225c41183650605405622584229a2f1c2c68b500d88623d047a45009804a008408b500587920e9a800c7871cfd3ff622c926696b317245ac4ff98862081c45388af118220b4302893a9fe34b1c49d486b869221aa7a3c431026e3d1c49d4fed8e723ce43fc4f27993a309c7938137231e3fb48a34fa59fe23e946ef4ff187a60f2c7014feda7064dda1b8c34906e11dde30b92168aab15543bb4d2f8f4a34ba7f5c7eb06b6108a25ac44b09693c363338f0c9fcf4c5c7234cb5827632d27f1d2b91e913d0609e8f409fbf01040724fdb88d251a2748c5b71d213f5e22884571c493f4e0b981dc9fa306c47404fcd8e1a1da27b8c2d31ee20b627e5c3d307aa309a7e4c7871ab53f1e32a87fa9f8b20346db4fc39bbe3f064068dfc9f7f1194a0047858efa1e1434f4fbd827a3eee3c383729f5f1bd435a4fa99bbe0f5c6084fa5879a375a7cfc76f1cca1ec27ccc36306011d8638f87609f1b1d644aa4ef39de6219a7c2c3570ed53dfe4318867118222aca4c4f7b87c202b27bbc40908fd3dc602294c69ed720146fe485f90be22ba7b0c2ef08053d661ab84229ea71b4c14a4f4f832e19cc9d44f4b827a52b27a4c4310c8604f410e4a9188b62a42585c05316153d1e43388ab06dd3d160be8669074e512c11e4f41a58e0dca74bc64908723a5c2904f39862a0c440c0c04b03013cd60258049070d3cce3d287a71d0d3cbe6348f2ba7ba207a793ccf3184e05c47014f238e1a0b6a78bc0ed1e2d3c7e33584630479396e22387930caa1ffa4a1c46312852dce5b98f1e998f3c5c0228386986330c42ee85d51cb530c661f85d118612dce5b98cc69e3f2dcc7014d0d82ea05c468642e785ce528278dc4fd062d3c5e1c38eed05253c4615483369e1b1ea44014239904608e23adc19f033200a219cc75b06713c2e32992f49e13196439b912898fb111ca434b19963231f273dc5d51cf53c1e38687669633201458c4f038f4e49d2780c54d0b1a16242f091c49dfb154c3194ef9879e1e9c9324b718f262dc277ac8731de721740ee4eef8a7e13f4a2e4eed870e1b741c54c7d98fa3932775c1311ca9359633485bf1ac914462e984930ac2183c2884ee985a60b6c03492e89dcb3aa46254edf8086058a76dc6590e6e1ffa5decbbd06093b6633a824c9da711a495f4ed1993a3b364068cbe9d9720346894ec79afe3b0e4068d9a9d7f36dc75dc80d1b9d3ace3218eb29d6f142446e4eb3827217542b54ead8ca614a2754c80518993a8e37e87b09d3f11642308e249d371e9c2a485bd02fa166274ccbbd06013a5e4368d229d2b117c2308d129d2718ac30e85869d2305b40ee4e8d8f4e1a6e2a486690d3538ae84e81e29afb190c6be4e29a6ba00549a54d919caa0e04a674d8d831a4c1a6c2c643085635f609c821c8eb71d6c9fd83329adf04e45624d6d88861e4439e87f89acf10e4956471d8e5e1c7435a4d658a921a6a697c7a31c3d349e1a883b89a4725643f94d1b900a373a007c00f061d01b6124806d253934668e59121064e476a68bc7090d69335e20b830e99ab1e541c74ccfa8de2b12664c8b310c515660c78cc90ab12fde33b824917ee4a72664c3bd0dfe0adc0378244998f0f3c6134cc591ea216a661c06927f5) (ReplayFast.packedGroup 6 0xafc7f282c920560284261876d21260e5c20d84150776401c20f840d0a7a0cd40ecc47f1f4e11d46d441d3859a401c15f8fe502670c7409940a181420b340e9891f059240ac15f8fe5200e07647bc87eb053e3c8418d80610a960a749a286e1072616cc849429f859a0afc16480a1200e074c48f902b1fca1fb431784210c4a1874136853d21161bac18e829f05720e5c3ba909285731b643b141d980c60e54196829d026712dc84540a183a6247c16482bf0d8240d449592d501420764373910102660ae40318879065a150a15ccf691e0a3dd415c8f870fda18bc21086250c3a09b437e87750b261b6436e8f6f1efa3e0c24b8f728267440437381331ed23c141e08f8705730e5c14f831d0a7a3e02099c6e710f24dfc1e0903881430afc164903512564b5405086e10dce04ca050c2c903a61b0448f87eb0142076488082a307260ae437e85b38b661ee215cc1d3123e0cb416482b90a873c3c29e90328573074c48f832d268a24c479841d9857e0b247ea903512564b540ec93cc8267106c20a82bf059207641dd80450fda1fac30e862b04da164c35a8fd90dba0a1c7f781d51e7604cc0f281290b4e4f7a0ecc7ed0c5e1084312861d04da1bf41e087750b263f8436c86dd1fb23f747f484971fdd028616682bf0592074c360903512564b5448f87ed0c5e1084312861d04da000405086fd07821dd42c986d90dba07647f08fd9275a3fba0ecd10105723c7478a93ad1e59028615f82c90142076420a841b077607b448e81ed0a8622c481c454383da0e5c3f0908283b3028415f82c903a61b0481a892d1142247c0ec854322023cc41cb8f0e8a873f541a184751f1d076614d93ce81430afc16481d30d82247c05093cf22023cc43e58f0e8143106c20a82bf05920eec0e9891f083e076414f8fd50a8602846d541d9857e0b2436081d91fe60c74498c53d2155076620d8415057e0b241dd81ed116102860f68fe10c4a18740508fdd1f1e1a2c34081d9183522c63e587c9204d07b627185a703da24c2360cff70f9640643f083c12005074e16482cd0fd2234c0e990071fee1f5c80886dd0f9640643f09003273a3fec45886bd0aae12742be803d1e7d074e49488d305920afc81a81d28b271fb43f5826d0dbe1ad224bc6c10ab6142424b41d3859a0afc16487ed0c5e1084312861d04da4f8482381d321261dd41e086b70db21b7483a9087211e156c24b850920bd074e16682bf059240ac3f687eb082a106c136879f0776074c35a86dd0f82423a25bc31b0a7a3c820e9cfe5072e107c20a86f9066a422c18e8dab096e02842718dad180241d42c981d31ef204cc7a653e19fca40ac3f6841f0c5e1fac2108625082a187420d826d0dbe137c3ba86b521260eec37c8397066a422c18e8daaa06b1fb431784210c4a187413685ab0dbe1dd481a45aba7c23f542d5901ca7c31fb431787eb0842189430e826d27c21dd435a86f927d21f2c82b53e992421f2c85553e18db21b7449186e70fae3fba491c92327af1f5c84d53cf9faa4f363e58ff2a06b40d49e2c7e10f9240e281ad3c5204e40e49ce87bd20694f163eb93c527971f2c84153c5a73a1f2c85647cd8d7a1aec82945478a121b0c3e68546a78311043fd53b985f64c6202bc0610636015a9d7c069008a0afc0534345a632528c1a253a9887e089a02bc6e700ad4e9e09c8ef31af94e9632681aea733026c09153978492033a9c4c67108d209229c2c1710c060f2477a4f2989ee3ca283dc2fb20f506061bf818091b3019c02188d8a6374c6c03d40db81b614b29bdc02d00fd4dde018807ea6df017403f536980d602a27f1cfe308f9402621f9008a6cb086c9b1d2d10d0d4d7e22087f8a6bb18dc3308ac512821a1a5b0c46916c14a6e32585df25354d6e49d93dd0d1105661a883df02b14d563848762a697202c597532b88620872989c06f112548de23182429d3719a474d4b1b87ca2c6a3a5c20b0e9548c612a932aa19f116c8674f8587ca3e124a4c43f26c504460a381108f8b192c3e2409580760252173c4311291043e08782e68aab0d6c2aa441d883a001438f840b062948aea6b93ec846b082411a49458916251240ec43510393fae1078fea97a72f4c43851338212048a897c5a72625438e9a580eaa1af435c26390e2a25b48ac8969133063a44ba915d237245648c29a5c02302c54cf613089a0a433096490c533b886a087a331c6630cca333264cc5411c65314e6298c98a66f007400a80ea831705140c553358cc619943308d0ea65f198c3328b40a657115434453278c4a18bc29f531380ea13025aacb55100a2d5a987c7010d694c162ed85d71869354e50984c096471494591471d8c7218dc6a942e58d6a0b9438e52ff8d42130297ec40f080a0e2297bd20f034620f2073c0230032039a87bc50f21ed4b6613692d8a5eb19743ff4b1d888a2c7205dc679017505362a8814ca4d7133c93552ef972e4a3296fc5d71aa14a7e18e929ea5b309c41884e358c7218dc71a52c9901638ca962c6d90e814ae6632852ca5632ea42a08b9e8317154c0c54d27832e349a956c6d5275e1d0294fc6eb285d4a4e35784a8a50f1b442564b1782ea1e9c8da4afd8272077257dc46508ce483a05dc0bb15fa097458b40bb8176094c57d5275888e4ed43ff46af888a056c02682268d4b1a9435746f184da))) (q (ReplayFast.packedGroup 6 0x9b436e8775129a0ae22bbc7ed0fd24b12295d06b0f7a1f548378dad20b512de24f905687731ca416c403980720ee214fc6dd053d11d6027874e853f02843f587e9262a3a4c3ca4291814218bc30e852b166a14a205dc0bb0aee2c420e9c4c303a612dc14887b90142011403580a90eda11d40fb83c1053d1db626184b705220284a32841f081a1db23dcc0a128ca1ca420f840d208e1db6425943125e112fe394826d0dbe3bec7f280a10f72212a25bc4b70e52074c823862504da18743f6862f08421b7c3ba909301422c2c25f90750eda1efc847476d86fe1f1c81544bf896e1ca40e990470dbe130c13686250c3a1fb431784210eea31942bc908f0f76424a25bc1d30986135c25b8c650f861894136861d0fda18bc21086df0eea420c2bc87cf215912de3f59043093e247482b449f8f961ef480e894d20a50dae3f6862f0842189430e826d209e1b7c63287750af242ac3de90a6852309b40e98eab0dbe189430e87ed0c5e10843ba8ec90e523ae475784c318ca134475a85790f7a3b120e9c7ed0fd609b414886b5097e0a440e984c70996133c261836b1d5d0a1e7608e9d083e105419a82871d410dae13680a1083e106c315804528ca0a4c82d9393285604bc0148e0118a90a460e984c7099e124426180a10dba3abc23a906b008a01ac05481f70fae408a0e9c729014222c475c804503a61b6436e908f210e130c03580a9092218bc20684150c3a106c82f8529098a142483a9393285607dc1e08f79077a3d34776902b21260e641b58dd483a7028439488b11d72130c035804501521fb431787eb0842189420a861d083609b477d87750d6a424c37c905f098a41d49c981f71ef20ef4815839903a50a1e18e8d2082671fac37e81328143028414882c1050e1c042c9849f096e22c475c44b7899e131c757449f9d56411c26a903c850f09b41488efb0dba0a1c15e82c120be12dc8114287852209b414386dd1df50a1e14882c1050e0b6638f8768851300cc9e84287852209b414386df1df50a1e7678d7705b20a4415e8f050db20a24143902f2096426c491892b125e4b549ca8c0103aa127c04185571ea21db47be4f05852209b477dc7ed0fd64c3a767c29105821fb43f5826d210e1c047674d7785b20a4415e82c10fda1fac13686e10b2635dc77d8ecf210d3bee14882c1057a0b64370859304da35dc3f687eb1d463b3e36c86b49d474f5c8174d779aee371680e90470fae414a6bbc69510f300cc2848d7685b3028414882c11d720af43ee8ea485230b6443c82910f9b1f347f0894d1fde36b43de8ff29b5b1fac48e47cd8fda18bc21086250c3a09b43e48ff30eea1b743e64dab8c4a09b436f861d0fda18bc21087751fe625343de8fee8f9b1f547f7429181420a4443c87cd12631f3c762491d8dfa16943d747cd929a0b62148c291123e24a443c86e705b21fac3f487cd126224746d0c6df0fda18bc21086250c3a09b46d086bb20fa1dd43e490ac926325344984da9a0a61f548214c018d7a133c9f247cd8522247c4948891272a21e437382d904da253460086df1b42017435c86bb0f9a426c26a937b09b6471477d4da1a30a1fb431784210c4a187483587752649300616c894d0522247c494887912631b9c49884cf25a524c63e790528523017443c829109aa3ffc880832d20ca14f478c47cd8d7641aa148c2d90fd61fa448e887912620a4449793950f9a00cc9b747cd80ba0b6443c893118020cb4880904f0a7a3c52148c7cd052130064a687cf202125363f587e9123924c643c82d90fda18bc3f584210c4a18743f4826d0dbe24c43ba90190f7a2474808493180ba21e437382d9065a2534498837f06fa429c7aa86bb005e11fe23f87049263017419686df0fda18bc21086250c3a09b44988775215524c602e832d0fd61fa43de8930929b1be42c94931a0c6429a48ec37f20c521e643c82d90596028475c8fe500ba401c82f891d126214f484549318dd60c74196942f111a23b49ea8545101e1d3248ec2d90596401c7f2905f0fda107c3f584150c3a1fa413683331e424c9c18d86f90b261ad482386d90dba0a1c8439479211e14246e287811b4121e616c82cb01423ae443c90471163132482f48798b260b641658fe501423ae480387b90df220e4845837d1e9a00bc72981c91f4d1ee6176859300ba401c37c809721151db60d9936085b31ca405082d88e5309b436986c18fda1fac7d745b38fda18bc21086250c3a1dd482b45438a623e72287c02d005e3b3a25bc7d720d5125e2bc84db18c911fe02e87288773143c24d41338b4a1ee2050c7eb082a106c15f82c901420ee4751813288eb11d482184c720b511d626584d120790ae683787cb20450a7e82b87cb20390a76042894d03db07b412a824f193907b6679825b18b504ce16481330fba1f0c81c40a18142130c16482bf082a106c033876d07760a742d381ed255e4c9a14ec2c90142130c3b6813303b2028426182c90eda4f1409941d9a796409a0e9d0071fca107c20a833521160c740ec4133859a401c15f8fe50592074c0998fe520563de41ca841b082a0ee420f829d0a7a0cd40ec429d9fca40ac7bc8395083610541dc841f053d074e16682bf1fca0b2481580a10986107c20a841b0eda424c1dd839703a60a7414fc33303b3401c815840d082a076214ec1d3059a) (q (ReplayFast.packedGroup 6 0x649c040bd9016205c71e4007817a340c0038cb090f321e4628825d179d21e61298257177d212e1ef80a28f9b02fc87a47cb820e379a3e4c8f711c91ef62f886908f7311bc88b43b78cea0eda3b1c0ef0ec51e568e8920b064e449a3b6c76d22611dd69449243063a49723b6d235064e496a3b1d1cf1a311d8606c830e8e9f10d46be472988c61a22381c10b066d1bf633886dd88da092235cc40d09091ade3bf91148d1711a496d468188764d5a20fc5cf083d0ede08383b68c67142c28490fc8c5f533c2be8e548c5747b487b91fa8c4b027409145478c7a151a2d9c431274d16ae9b18f488b2735f409c8e2a8aef239c48d454784ba151a2adc73728f5152e09d93848a8f1a1c96882e68a87117c9ad4531826e0772295c0d90241143e32184e98f0e4aca25fc44b0e721fe225bc44b2841127e7a4946f0ac9127632a92ce890f1ce44da447f8e7251ea117c44d045d11ee1ed93f088f30d241e587a71e89107e12e813926c9106e3c3917c87eb11a49c743bb877611e423d92448777478423b91d487730be474b43b788de4a721d9c66f0c650ebe09c914c875b0f7c693438b8a1a47ca1b5c6c520f50ae626a86bd0066126c9968288853f0ebc1d642918a961a64393400b80d2002a144c05909aa01fa143c05b0062070c04041d980ba4dec996803883a710fc93f41598f26056202ac50b00a900e6361803883971b149dc40ab807e1272050c64f2781015e02b80a11616212c029840d0836074c14481cb09d24e742bd92f1071607dc05480ab00ca037409041cb80ae164c37e828703964f1414381d903970a240e980570dbe028430e862b090e072a144c0570dbe4c7c0e9428783a6015c24884df0f71074e02b8289097e09b402b86df1df60a1c6d580570b261be40508b0b051209b436f86250c3a1fb431784210eea0a1c1bf83b90dc2212c176849103a60174148807f272a24bc6d0870509b61aec1b5809720210a26050805716160a1c1bf8ec50e521e5475c428780ae164c36f80a10fda18bc2108625082a187420d826d05123a9477d87750df23a741dd8ec9072e0a1a144c0570b261c0402b84bf0772028415c8b350e06015c2c986e10142212c17686df03a61fb431784210c4a187413687750df20a241d98ff720660a7c7ea43b3a79a01743e59019012e42aa15cc0a100ae212c176859320163fa437c805d012e425a148c70300ae1b7c050802f05122cd40018f510f9611d4817428980ae1b7c050802d0a1e11d47788eff0f963b9a0e5c4750b1104ce312861d0d1d015e13680571df61adc099872903960ae40e9828910f2411a144c0a10266072c15c829103a61fa41448509006635646ab88070a8d0a2613680571df61b743948dc500ae02849cf83b3096d015e099872903960ae40e983b70d720a247fd8fd900ae017478a89250a7a413a144c2b90266074c0e58729076e0a2496a892b13121f342d543b7a08e3f9401986c30a120a8e3b6849a82671ca40e581d30266412c84380330d7a0a8c7f483358dce11fa151c13304da1fac3f682a3212e1be435a86dd2136072c82580330e52421c0e980a101f2030c18c900b1e4a016403f8835106e4b5445088d703aa0d0c3de90791ea211cc0018ea303ea0fd2151c1330e521d0c3b1413382661ca40e582b90522074c05087eb04da2cd436c85770e5e3bec37c82a30a163bc477b8ee31dba1af41db42a384da1b64394849f208d04ce14880a1083e10541368133209614ac36c87431df63fec19a85311fb104ce39481cb0522074c3f5826d006604cc84386d90aee1cbc77d90070dc21be47f2908b053f0c743a74133839600cc03c872905720a7c277829103a6028435e931111a64b5448f892b1ab204cc444855a8267072c2a18fe90dce017415183930f4a04cc001454384da3bec36e85b2853f0a440e980a11a8d072e39482b90142072c2a1829f1d7a3aac59a855b1d1e1b8c48a455b857202843f687eb04da2cd436c86b50dc21be448a8ef68a571fb43f5826d2096413c36c8a66853f09b4295855b05221fac136829f0d021f543e4909b215a15dc37e872e8d031fb431784210c4a1874136907920fa1b643de87752105156e02282b90522074c0508625082a106c27183c1123a156c9c99397273e142c7ae8e091f1e0e847dc455b808a074c0508625082a138c9c993971f5a2cd476b454383960ae414880a10fda107c3f5841504da421c8238b350db23bc477d86b5200e142c7f286f921160cd4298c31d1a49072e15c829103a61fb43f5861d0c5609b43b088b10396411c84585090df21ad436e908f0a6241d42c2855b20ea189430e8fa70d161a0473545318c4a1054271853d0a623e9a0e5c1d30c4a10540e5904f1246138c29e8542924709b43f587ed0df21ad436e8da8923b01ac27183c101524e4c0fb83bc8397072c38f876301421d6407c41cb8572142438f829103a602843f687eb04da1d8c37c86b50dba072c7f7891d0faa3f8248ecfef00d6187431584e328563cec2c6936c917b07dc05441cb8dce142435c8705039624b2458c7610fda1fac1368eb91d821be435a86dd12611e563de87d51d9236b475a47618e861d82120c31d04811db6996936e8e9f017445e45b3a1361ef46d680028a57412c36c849f893e16ca15cc72920be14ac394905f0fda18bc21086250c3a) (ReplayFast.packedGroup 6 0x8401381a7139e05c485d81c9227d09e621d8217004e10fc00d8161077202b41e2842508e600844ab83e112da1adc13c8363138e3ae44d786490fe60d244a78953116622ac7a589bb244606b44df93891d1a26821b1cef5026e1a9c3598797003600948c1916706c60be43da46b78d4e1acc3cb8027003605843588021004a2a1c52289ab049e28249c48e09035a1d040758a79253602fc35b8a7a92db009c00d81610d621a9c136802513ae093c4b68a09148a38243a080eb14f202fc88149d784de09b416a86a70d661e5c75c92112452434490a805d0eba4a7c916496d8d4e1acc3cb826d026e45748ad836324c9255e21d8a2d147e28a44b689a4842f0ee405683c5087e10ec212895707c2085c54189c3132627d45778a9b026e19241a48d8c92af10fc1b68a3a8c433ae412e8ef0827f001495e83b9087e10ec35686a7015a255c09f82cf0e1e13b404e86911476085e10b825d102227e210bc811138d04fe00292bd087610fc1dc8425015a255c09f821714520f1435886ad0d4e1acc3cb89d7013a07c40f581f7296e274c51f8a2f0c920d243c087f3129e254c45988ab1e9628dc2c5926911aa18842a6824914723a3450049d786da26944e98a3f147625b612781370c921e0450088d71c1228d21b6c9a504ba274a10bc43b150e085c0fb869110222a0a10bc43b087e085a09fc005257a10ec21f83b9015a255c1e284730036009c04d83e1268e04fc10bc9db1356093c2d68a08827f1a9c3598797000a4af421286b104da09e410b813f1d723bc41b181370e82456a09fc26f04da489c90a9211027e1d9c29e912a84f3275c52c8eb7149219241a487811b19085e35886a70036009410b8eb906da09e417c8ef106c61d043dac0eb21dd0d8e127825d132638243c08a2084f31f3c8b2421784ee09e435386b30f2e001495e84250d5a09bc10b92572466495493286e70a0249441b18b0b249d0d8e263817e842f1a9c359879704de006c138802505de0be44b6811901d60ccc4f683630f6a26744e389af1352081c10b87e308b2232469149eda2fe458409f911a8f6b1ab401080270d6604dc09d81b513be27b432987691e0206b44f887b5292525b61379107222604fc77d90ea92af1a9c00d80270d6609b401280e312da26044bd897707da4d1c4b487970b9e04dc878915d05f245a21dcc43f08761a9c359826d12ae29dc4e98a2d147e28a43cb8781077129de21f80ad1e1e01e421f843b084a11cc353801b004e1acc13683c5059e0fb41f093470f2e3bdc4c08a87148a26ac538809f14ee17742c98a7b07723c54290886710ba07840ba88110f9e29fc54185df24013c5605c81211df714f43b343b9a3ba0ee48e34ef78d4e1acc3cb826d1dee3bec8ee9155238e04dc17c8e97138d3bee137826d0b9e3ae409b9145228645048a782f921da04fc08c91189def3adc8aa87cf229d255e21f843b084a11cc353826f0036009c359826d1dee0b4416a81cd268e1e5c7878957243a260477d89689e1f27e4782c80513f9255e2398f0f12ae3c12787c9c71df62a1a782c64908e61fcc75c8efb1dff20145444efb84de09b485e8137228a450c8a8805d0eba4a7c8a94ef7887e10ec212897713a628b451f86491dee21b44ac878120513bde51f8649243a087a0e6c26f04da073277ad3a524c93bc63c089f898a7006c01080250416038c006499395061e0457745cf93261e044c043af8b9e0eba354cc530d5227d2773cee713553bb6776826104ba278a776c9f504b62ad2773c13d1339003e21e801b04e209b4012800f25b13b8e09b89ec9dbb026c3784ed78f523a82767c77906e53b2609c813b13b536a633481731b513b1618e88029d83082c3f4844d25792aee55d880d15ed3af6522878114b13ae64d58781138d3ade52289a7026e275a75ac80d14813abe5168eab8f0228fa752ca870f0e2b72751c77f14f53a861a490049d3b0f1c82e488f8f26223a749c2a525f103965dc87a51709007600e801501c93a3e7798d669d1b05f41e587a708b64a9a715c5bd1d19246e3f186411185183e32381391236124c434886711ce23dc289860f0ac538263388bce9bab04249834dc588de041c1224dad8ba2124c31f856a8a2318fc288484d887e19444ae884d2519355e33b87b7a53a01b43db4ac58f0e1592426d389070a21324a0cac51aae1a222dcc5b90a921a1c4a0856491630b849708333257622c41874dab8c9e1a326d4c25508aa368677a823c9aef111c3fd449f8c8604f424f4d6582e635926abc8f710e524b6264892c9a8f0e641ca92349a4f46ac1cb919e854700cc26482a2870b02cc02483849a4b4a74690c4050459345e030832c8e2f0e7c38b878b0e8102ae365855d015525360db894c98a31b2c4a6932d015501ee88093390b0100b602c802d00f50ebe12e83ae979f1934347486f8312064c06643838cca21bc343430b80960c2c1c194c6977f013459184af0db61ffa59ac4c91d6d2c2e023806b09be130498f81b109552c160278b8e846f08dc9ec4a67901a29ba527c62f0d21262602384a8929b00c402d808092631bc468b492d91de4cb49bd492380ba4dda43cc879213e31da45ec2c311792476a5d941b1bd116162a685df0b09246e09c821a91af10e405f949086a70be452740cd819a0d4a469c0d3251d22c636c8b049113)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7940d34265804a038c232948d145d045e40287b501422a7a012c117004a290208bc0e308ca045c0128aa2822f045c012c8050049045e08b8209004a1f8c17e80e308ce113c5448a5d14de10cc1a482dd07962324452899912b222ac0e6887d06e6272c5698137259a27f211cc6ad0d4e1acc3d8879724ba09bc9198021004e0e841cb91a924960fb40d34117804a1fbc17e80e308ce1194234844f140628245128a0d140e045c5068a250d5a1a9c35987b10f2e1e9492e411786920b7421b8971039a26841e481170f4a05e208bc437114e253c1b9887d026e285496689ce804b0bf4071846708ca11a42278021004e00945018a21141228945068a0705ba0d242178a0122b2069c4d083c9022e1e940bc88a706e604c409b8e55139d05e63f2895b116623041d2860d1d89045e2348465141a0f2451287e50692113c35686b30f621e9480991df235623040da8264804b009457b8117148207344cc411781c6119c5378a5d05ba2a24217846515460d2410482fd08d2113c0108027034e272c0b88117068a03bc0bc8f5b04710d162338a6f08ca2a8c4e58171004e008423481a704de05e48c5831b223905e64e5802704ae093c57989fd149e406a08bc4651546272c1e48171004e008423481a7069208242278f651182229c8c68373049e04c472a89fc804b0bf40718467004a045c52183a914d9045e012834501c6119422789830fca08244c0897b12d21e9484a4025868a038c23289830d66038c23286ad0f62082433583450826119c010802508d2045c3f2844f08e609bc4c0897b0f4a0f2c1a4903112be22d440183a7074a1d0c0bc929f0ed9104e071846722b228aa1a2c2fd01c6119c1a28a4314da0ea40e68a2a875311942338a6314c20d2422789a902e20f241d488b528590ea6232846714c60f241a4842f11520dcc09881371caa27621a2c7e50412038c232844f0752104c20a83450b0a009c232802108d2069c35986ad0f62113c31689ab0f4a05c48cc462d8fca08241a49031208a269a20ac415153d0d160e6841301c611941a28585a90a1ed20e6c09b03990d16071844f145a1f941048349290a0d1220aca59169e2a1a209c6b701c60ea443884650b0a1ed4634841508251616071844f08ca18b431881af0c9e2a7a1d4c3a90fca08240718465089e16143f894850d711fc6a428a868b0b1a9c35987f1150e2a0c12b8253135616144ed47f18fca08240718465089e1ed41a48345a0620d123dac80b15351ae652c8b4f153d0ea61d486b7950e202ca428a828753038c232844f0d4e1acc1d4862d0c622a7c4d780a1049e1e6c52789de8c6322d43d28c75290a271a316c0e308ca18b445a8e8d22b21a442f38a388c5b1a9c3598a9f014250d43cd43a98752105640584148b0b0eac294c79b299d10568ac8a3a875322d41d490410827202c4e143a99536095c4d743459016295217ec2fd01c61de40508405068a1fec32a880b15121e1c57043458ef22a0c3c38fc715b10bf63bc80e308ce1194234844f1d7a085c17e926507522bdc5438a21153e29b43f28349041240c445a880b1d1a264c1a28ae687531e0477f43458ca61054209854d0b0a19b41d442fd88d211942338529042e113c20a8413068a0bf4316899310161e04544462da6a64ffca3c866f0ada502a2c5c80b13250d161a282fc8a53085c329864b13260d141b6c80b15ed0d1635986ad0f620d14391800306c71e0454487a514e10d163c08a7885fb2bdc5438a21153e29b43f2842f041219ac1a487a505ba23244b282d9900609e63a1876482c72014579413f8f4a2a7a071c6b9003609c40108273004a038c2208ec108460014006871f091203aa071c13f068a02b435b8163087610fc07186ad0d4e0b64167870f09da1a441b140e3868a02b40b1843f08760db435b813f0e3e1ab435386b303ee0fb43cb80e3042e162c9fa876881c71a9c35987970e3e1ab400d826d004a0bf4071809d0e1e1da20b1c6b7015a0d1409f871f0d4e006c13880210d6609cc01284230c5a187c1058631001a314c075852902c60db43cb827903ee027446a84ac84f309b43f886a70d661e5c105836d00420834013827912a6069c3da8eb892a70f8475747f19f120bec7c847b58f6a0bec79b81b51ebd1ed679e81b51ec5058e353801b0042009c359827304da0f9c1f480a90942058c66a46b794b2201452e436d8036009c0f8816085fb0db417f82fd24290db688282fb22150d1609f8485015a10fc21d834507710d8e013801b02c209b44e98a2d134a28ec09b836d06c50ee651f880514810d16353801b004e1acc0e683e1268e1e5c239826d07720d1475b86b723ba0bec8e346b784da1ed435b90d08f6b0bec86986b7839218864e3880513950d168ae9169216a1b1417d803106890ee6010802704da3af475c87f1150e27e43c3813715ba0d8c310824f15de288491181ad27110d8e8a282fb228109e6013820b00360584136900f1eae3f3c17d8eb6842f3a943c08ea2827f001495e813f077210fc21d8425042e073451681cd13a63aac05683e3039a0f1451f8977145e19241a487f3129e254c45988ab1e9628dc2d68a0104a63a3451d92231471085e1dc80ad087e10ec35886a70036009c3598161042e1e5c13c89db133a3bc44e983e106c638243a091830392439a1b1c9df133a) (ReplayFast.packedGroup 6 0x4744004920722ae00ec029832124161bec18c86bf0dae471487f80b10dde0be406288850a024e542558015008e0adc97490cd05b624e41d8919880a70d4c87f91c50006072c17d8712805b455c016802f00a500b60168053a19a002490386df00a64c7c26f92f103ae01ac16485b105260a54a32814d26920deca18402d8012481c8ab802d039e06dc8f59199233a47448808891272a0a248ff402d9f6a01ec8e8802d134e136c15e89bf240500b603d91d11f6a3ee463292f1036220f2004d1571f6a3ee4004912723be13740fe90cd005e00b48e880612392014c0e88c6500ea155c8cc81b7024e05dc49c91eb106a0b2c427893f1ea500b67dc8fb503fa4334017805900ee06fc0e8804d239243fc17c80b1005a03dc18c80f9058a47ac0f5890d10fe1602016c0b1005e211c9c3884125da20dc060827b026e00b2004c0711f723ed400491c903a3014c26e8947109206c46324009a3fe455c0f291d123be00ec368829903a2480c2739427219a002416291eb03d60d9c1508579094e12b4280804d21fe0be413d8881110a210c9ca931a8543455c8f5836704ea0e34581839103f107468ab81e523a20a6426e81d1219a0b1c02380a683a316dc03c84d303a22d2c58482c504050a667dc9427024a01340df41eb83b6073c90193c322ad079603091de83af47ac3f09203273a025e3eb920c80c74cc429140619f6a3ee415090cd00c247dc0fe920700c6449c29e920b063a025c08c835321fd025e03091f70542433403191270a7a482c8ff8fb91f6a07f4903804709be01ac13a829903ae07ac268920280c70a848668fb91f6a01848fb81fd240e137c18d910106a6223487f88a1238a0d0417d800280c347fc03091270546018489382a1219a1bac031805521fe010408c943b240e13940f2406380c2449c15090cd1f6a3ee426184c7098a481c90186f50d2e44bc2d091990a46018c04b82ed05f60be400190ff0a4e4d62151c53d2415018618d91ff1032481c03082a30e2603d2151c2fb0729018615090cd09ca01ac34b86730dea018418d80ef0532482c19b8d53283a1bac19684fd111a025ca1793d505da0bec3a680030d9a1d04a428477101e47ac1678d2885430a848fb89cf0d2a481c15091f70d9647fc49182a3241614241ca4695854247dc3658031099e0cd2150c05d0542481c3738695065a4404445d20b104314f489346958062222c48f92ed13961bbc0e584c306c343fc8e28002854300c402e84dd06c22084893831b247e20d441992ed123e072c15080030d2a47144b390fe904314f4491920a86c30d8490184d323fd0d8626e86d10dea00c41b0912f22ae466449c81b7106a394c97688212415273e26491fe93971afc9df482183960e563ae800283cb0a640359455014a0b3c8f581e523320efc1ca8b8083cb0e440f292031042455a0f5c06b04ea0a647da8fb903fa137c90380a7014a1afc49282d303d6018c8cc4225844a449c0598fb51f7209bc0378029025a148a491c9232672206a08ac6e304de13542d7870500b624bc8cc9395070a020c8ab81b303a204542d39202861b0afc18691df23a24d6468b9126938f1f6c90149bf8fc247aa2a7c54f1e5126ee22692f493630f8c3d949af848e091430b8d20837301140dc441d841e380420e49ab901e201c61449a988d61d6497048b188d60b8419982af0fd2112c4588e01041e3d62458c44b0fd211ac170841d06b222c206dc73701b5223e2f1888e868b116c1a248d78c8e235a02bc0571609143e09e850e934f015c9b549a580ae2e3a4d0c25b1b090566223815880170b0c005499d8cd648da0e0c0570381264e21a8f7e860710bc18146298ca618a24c1c6731ddd260622292ee85cb29a4172497b879e3c0a192c3cf16b100de01b832492ef214c949497188b631d24b6c1b10422083c25e80cd0052129498e496588ca4b6a38ec9650c7a18dc4b6871d0ab631b24b6c96d12ca18f440b855b2912319a4b6c63d0c7231ac5f583ab102e34fa4b4d1c5013d259631d880b1ac5255e93f8a6f100a29b23b6c44b0ed9254e06e8bf49193101431347618fd24052306c4490ec1031601b80c5263105a60b4860d1191235651889d304a22802464c9cf04aa26720b4c16913c50e761ce8eed1361229651289fd1482093c8ac89ca8fe31c7ca3d47b5878e0d2482c476d8e724b62243c44b090d003e00780248de3179498646b987020fc235bc80d13f918c62158647043918b64068a248c1b096c12889a08b0b0f747494415901a204c57b44138f4a26ba1d4c5e50d210e76776899d04be270a01ac2f900690e5e3328602870f0cf423e434582fa38aa17ec80b157d0bde0b8822e84cb17246d4422f8baa4e9a071c0e31dce26ea071cec91dc629ea04fc65d045d0096132802501c6119c2328469089e10143568021004e1acc3d8839714ba29bc04f82f72582069a17bc26f068a0f9c520409f944a082416e826f04e609b4520899907ce1bc40e6809f070e01e417e89cb159204c40b883cf0bba46848cd91ad1ece077c1ce82f710ba22921cbc6b301c6119435687b104ca00942338469089e09bc0108027015a0f9c1f481a7072e28043358a2b134a1e940b891a506360c7494b4397940226943d2817123550d161a283971a4e469a1cbc3a11a8e48ba1a2d24d1a8e46aa17ec021004e)) (q (ReplayFast.packedGroup 6 0x248fb803327360b2c8ab81b723be020441a883325aa247c0ea881b241a482c0c0875d21fe0764001403f8722480a01dc00b23a2017400491f7006600fc01d8891272a1c94040920303860e448cc403f8012273c8fb403b8016474400491f7006600fc893803b233205dc8ef403b8016474402e800923ee00cc01f803b00fe20cc4229127006e47241c880752406015c8ab8073846e1b0c1ca405784da002c8e8804f025200a405791df063603da01fc00b23a214f4905803d9036477a01dd1d124161e545b640378076002e00491f700160b1c86689cf001247dc00582c7219a00cc16291eb23be0b048e4803d106a20dc96a92ed1142072c001875d241611dc00591df0582472400491f710f643fc01b9157058e43348ff803f06420d0a01ec03722ae00248fb800b058e433401982c523d6477c16091c904de48fc143912723320e1404a91fe806f00248fb800b058e433416291eb058247248ff84c90afd002e02b8037219a00248fb800b22ae3ed48ff84c9007a47ac2bf91c900f601bc98989a50182012c092807280f747fc01b803d219a002c00491f70992015c0918b4b00e72bfc2708202807b00dc866921b2332016c00491f70992015c0059157007a1bdc03e883525aa0754906939100e643fc0c091c9015613849014073801247dc28588ef007212648e480030aae0dfc46d87390f31015e01b90cd0016455c0e781b723d6486c8cc40379f6a07048e4803700ae477c89390ff23fe00248fb850b01621b2c17c80c480af3ed40e091c900d2224c37b8cc30016455c00491f7007a1a5c27293c70366065c8cc8127272248342af8140806f010401b811928a900de020806911261bdc661846b001600dc3ac922a806f010437b8cc300d21f42005c00b0b2200dc34b90cc806f47fc00491f70066132401b919900b6015c8e4939b262a47ac90681c30d8e01f441a92d5093614242858003035243fa02bc00b23fe00dc8cc805723d6016c00491f7099200cc03f8835106e4b544768b3500061b342a2867f0306480a02bc00923ee1b2c26480331f663edc0e1828718a220d441b854925aa23b424d85070a06151433d867f076a485a01fc00923ee00cc365931905da132424d85010092449c059822501d500de8ff86f704de00248fb8fb50252486c0398ba323d6015c18c91c90722480c0ed8037224e0e148ef81ff21fd00de00491f7099200cc02c892d010243fc4198049108a4fcc014400b81f201ec01b90cd09ca002a01bd1ff001247dc03d939b23921b2c01f921b23321bdc7da8fb900b6132404b912716720ca48ef829f006e01fc13490ff106a0bb405980490446098a04bc07901de025c09184b116a1025e8ff80ef001247dc2648079029901ee00491f700f6433404b80c323fe13240a6c1231695030e04b807b219a4c4c8ff80c1801247dc2649068812f47ac27087df240501ee03d84e511b101ee03488930dee330c23580a3077a139403d409580aa43fa03dc04304de01a437b8cc306ae00a420b889308d63ed47dc937901521a5c7a781e918a9014e1668062801300240299207278601ec8e4939b240647ac26e808f0fb2483203dc00900a2014c9038fb9037e00ea031c1e52391014e02984db138d014e004808f241a1f5c004808f241a014c8e48c650af6018a029d1eb0012023c90686bb00a2014c03d81e523a20b0c8ef90cd006202542bd930307de140400181cb05f62204976893712561c9c34c8704812b014c16190cd0062477c03d80091f6a3ee490180952332016c0e2831f06d60d8204ac26f00a204a444381e700e60ec40d680290cea025427f883a812b0144981874b01d901ee029803b058601ec866405380a6433403d81e523a209bc004808f241a014404a80970af64c0c25683ef1a921a8435185fd0c9a1dfc3c38d4f24ea34b204bc009011e018c906409583ea018e3ea920280a70024005803b83ca4742004c00923bd00b63ed92068013014c01d91c9005a449c00492071f6a3ee403192030a7615c43ea920c80c73ee436f8fb5263e137c978865300c5014e01d91c9005a449c004920722ae3ed47dc90cd005e014c04a84c309ae319490185750ada148a04ad0cd23a20174903807f1066247c12082a280a700ec8e4802d224e002490380532416030c15e80778fba47aa029c009240e00ec8e48fb50dc6014c9ca892f23fe135438286bb134e483415e91eb0fc2125c90140538012481c01d91c922ae47fc26a8939010646640e7919d23d500ee01691270012481c8ab803b00c21afc8e88053219a025c00186d700ee24ac97686ef1216025498490ff05da48348f5852516461c5c8ff8115241501de866920700f614f403b4097a19a01848e89207007609d40e5888525da4e54495807b056a253437191992416030c616832280f713548ff405380c247449038fb51f72137c63185710f9e4832016c053005a137c866402d80a6130c01691c900c24744004920722ae00ec02c923f063e01ec41a939521fe000c976892f0dae1494591890b012a0bb4906871700ef4a149054053805a472403091d10012481c8ab803b00a60c64190920b00ee000c04b807b2199025e00492071f6a3ee490f91eb18c615c404b407b8012481c01691c922ae00ec0e58885272a01848e8923f1272135c8cc8851240501de01691c900c2) (q (ReplayFast.packedGroup 6 0x49e15f81b8801f003c6ab4117801e22c208ac00f0839044e007896c821f003c1c2410d801e21ba07bc00f0f6d03d6007884c81c7003c46940cd801e033206dc00f16c1031600786c08187003c4c040c1801e0b92058c00f213902be0078b968157003c84040a7801e1d6a052c00f02190266007869c812f003c4c14095801e29a2047c00f17ed020e007816a8103003c397407b801e265a03bc00f299901a6007815680c7003ca06405d801e1cb202cc00f2769015e007815c80ab003c7004039801e146a01bc00f0d6900a60078028806b500c3fd402d844e08a420280278c2e0922012c4e30d21008638694e6801f003c01b401b8ce2530a007c07b001e006c012807d00d1006e03d800f00360084016803480430094a0f805900ad006e01b800f00f6006c0128a4f00d1006e016826f004e09b480d801b1b220b4200dc027005a406c72a92c3089a0094137801b004209cc1368d9105a60e24386808f014a036c08c947b0eba0cdc01c8a6704de1d8c68c8477224500e61378aad15522a9453284930ec6449201bc07b001e00d601a80258d4e1acc012876d015a0fb41f083e70f2e40b4a3080370042009c0d386b30d4e09c413680250c1a1ac43568d0d0f2e09bc4bf85cf04720154310899902e200e202ad11f0636468a01cc805144100de08b8aa2801f01ec0078037004a10f496c871f00ee02e43b686ad0d663efc05683e700721ec40008f0506c63a5a01bc00f00d2015401a86ad0d664dcc3368abf006e2ac202ad485082900fe3d38000801f01ec02e800f0eda009401f80630eda00944c28edd07ca2a341f58a730692026c1e2864f0246511c0778ab128d601f4507403f8eda00941ce807d02d1003e01f800f006900fe02e807b04de09b4041803f141e1aa402a816901020b441f58a8d078a29cc091834901de51aca5c8ab0807f02b403d8025087a255c136827106220734041805d04de006c010802707c20f9c0d38161114a00fc16a875d0d4e1acc3cb86ad0f6209bc04a87751002104c8c381b5237500fe35386b307ce1e5c0e6801b004e05841f0807704de0b3c08c8117012a08e44f680e312a200fc1b68aee812b085c4a8858a810700d47ed802480bb105402e86b6810301ec137826d01010176128862d00fa0172040c05528ae05a203fc64b0bf101f6338937280f70ee475a8a310eda009203bc27104da510c012405980b201dc50e4035806a2aea03bc057243209544e14073888a1472034c05d00c70bf455a40618c6643d202ec817101a2bca02dc0bf179a207a02cd2192679015e50792191569015646a809b02d1014e3158633071500fe4088162806b105401a403d8692208a01ccaf70d5a1acc3d8813f000100de3d787a3000100d64028abe806711bc3b0402d8d4e1acca3894750a51002e14189b480130a9c089400385162f92000c00b240e00248fb8001098e47fa000c02d219a00248fb8033000224bc9ca923f224e24ac96a803d23a209bc00592070d7a47fc954853d00fe020c87f920b00b604548cc91eb070a00da000c03f00060004901803d23a2002c903800923ee2484905802d219a00cc7da91ff00a601fc41a883725aa23b460092a90aae43fc29a85390a8a19e49d087dd23d607d48ab81d5241a0e7c01c930b0fea00d48e4405380b2208201fc00b240e00248fb8921241600b486691ff0a120ae441040018016002401680010b6e13ba01ec00923ee00b486680330016481c35e8334805b00042719203001600b201bc1cf22ad00060059207001247dc00090cd006600dc96a80991802155c97686bd1f6a3ee48ff850b27a243fc00187db0fba1f3c90191eb241a00e48e4827f006a0d7c3fa8e65225e466402d85af0dce1b8c8e8920b107a00ee29a8b0e80730dfc1bc4037925620d400491f700024334019800b240e248491f888a806b4b5497688dd03e603d4280855705da4ab2000c00123a220f401a85a700724e7c07c8037239201149d781b9021626a4425828e806f00d400091d100d200e4a15915701f24e7c41e85a723be00dc87f8041117a47ac0518be8807300048e8800b240e0b0c03b4037801247dc02a91fe806b480c01a800123a20b0c01e4035a3be480c01a800123a220f42c88c6300d209bc00491f70016481c35e8fb51f724e7c07c839308d602a405381971e9e212c08591990b6a449c02f8553128a00a48ab81e9021d00d60059207001247dc0208043008a43fc8ab91c90aba00d2000c1e52392477c00592070dce00248fb8039224e000401b803a807300248fb800b240e20648ff400183ca472401c800323be002c90386e7001247dc35e853d241624944908001125205fc48f8501061a00ee87f891523fd00e60f291c9008a09b400592070dce00248fb86bd0e0a24ac49492d5123e00e487f80370592477c8f591012776449c8cc8119070a13ac8ab88d1240500de0059207001247dca32811923fe477c40c91268017002c8e88063007600dc47590cc807b1f7c8f5403b806e4334005805323a100de00591d1001247dc01d91eb006e133490191df00c2472436981ba806f00248fb800b23a200fc01e9157006e0174039403d807647ac00591d12736018a01bd20b007e00ec8f5800b23a2017401b91c92736455c2b78833123e00f201fc00b23a2018c01f9199007647ac00591d100ba) (ReplayFast.packedGroup 6 0x1b7454741bb83a2084c10381d90b8e0a2c9d29485037507660bf81d9274a2b0a131c46303b7093c34441d183ca07645668ad703ca09a455981d114361a2c14941d1a6a607941348ab30bda27040e8864929122ba20e8c24f08c619ac10387e5091e123430a81d110da05c449d8a9719ce2a020ecc2070fca0794247848d0c8e0a54141828f087a076c56b864b04c6286c33588c3261a21c42f689c1049e07643018ce7152d098e0f282070c8e0a54141828f087a076c56b864b0ce2098c34641db852a07940bf828b03b6171c2e4816d136e4e24067821711062a4a147c1e502fe294c1478a4c852b0794134817f154e2acc147c5c705150a0e323820703ca0a0c1478671271236ac0b681db0527201457441db8fca123c2468667076a076a147c2830c8e081c3f2817f091e12341478667051618542e3886d019e207a147c1e527a62b5a141c647040e1f940f2848f091a16dc131828b15ae286c2f6866b13821854127828285171f94247848d0cce1e8c48142638b6e191c10381e5271205b40f585ad131d07ae3f2866703fd07960f581e50b5a0a4a0f2c28f0d22179c0f28263050e04e414a426383ca07ac147828b0c8e1a442f385df137a286409b824f14fa2b8c3f2866b08c607440b88ce7152907960f5828f0516191c10386910bce177c247848d03ca26f450c824f15c61f943358463118a074443181712656087454a8a7d084a11ea0f2c28f0516191c34885e70b6e122c247856311e623f44368287052a098c0f28a22852b272440289cc84c70a3c1458647040e123c246824f0ee635f41fc88c50cd6098a149c28f0516191c10386910bce177c2db848b091e12344c6896b052604e44b98563049e23cc47e886d1afa0fe4120899a85170a3c34885e70bbe16dc245848f0516262c4c6896b0c8604e42b188fd10da0a4c4b9824f0ee61d3c4ca84b512f90a4e34881eb0b4e4e22145c1eb0cda2f3c14585ad142d0a2e14786910bbe19b45e78acb0c86122c2db848f0bce26e409c856311fa21b4127877305150a3e336828f298625ba147c66d298607ac34885df0b6e09a44f782710b5a52144e889ff13f619ac0d3428ba90a2b42144c64d19dd0706245848f038107ae134828703d62af2143c66d26e50a0e436881e84f72b2c1d589b884e702e42894271840e08244b789e50b5a27420ddc1bb13f6191c56841ff891e07fa137c78702ed084627b83170a9a084410784bd00d200a4252858684db50f45134269901a204c131d48515f105860b08b30848319ac46242178726085a11bc4a9094e005497f4185830a158a0dcc66903521ff49184183828602920bfc18302fe06e4513417f82fe01f40dc823684735094946423790262be2112c2071185088e3c3849e842f1ecc3d48000837320340bfc217133605fc0dc868b042e20144ca4217837216b40bf41ff82c224042cb41b98306289c0c181b9100a288a0dcc18302fe06e4245848f0c9e0284378868f144e1a443bc8a1b0cbe1e8c2db85eb0be2165450c89a3120223d475941b982fe060c0dc81ff290a288a0ffc0f503fb1a2c4fd41b9837205fa0f9c8e70a3107ae4028ac083d3240447a856283cb201451341b98306201451380f513fd05fe5609485157a05fc1d48ab282ff060c508801b13ca081c0bf86670c8216f40dc41db891e1e8c2cf41d98cd6118c3f28209091e123432388c503a2218c0b9893b150106fe3348209091e12342df891b037d075e24787a90b3d0746104848f091a185443b823c839b21cc41581a8838b3c7c11e84551581070e104848f091a19a42e488c3037f24040d4411d813a04720ddc6490c8a27aa0c1c691041216dc2f285eb0be206ec4e089bd0cd2060c4e481a78c8206e20c1c6690412123c0d385951202060c31f86431372156c4cf41bb8bd617942db81bf11ea06ec33481a9121221dc91881c3038a07340e841d58272158a0e8c48b158202843bc81771d6604c493e89fe839b19a40d4890910ee48c40b988f50412123c24687e51e3e230c127863f039a073e5558987289a27920e6c48b01421de40bb813124fa52244f541c58bca17ac0df88f5037616dc33481a9121221dc415896102e62b8c23187a3133a200c0778743131a1d9c2768122838717942f581bf11ea06ec2db86690352242443b9231038607140e5cadf100a2b8a0e2c209091e123448d863f0c862af456889fb259a26520e1c6690352242443b923111ea0824245848f02c21f8c1fe8adf157a1a242b1824f026249f44fd41bb8b6e122c2478ad703762ba40e0c77f0c8215820ddc1bb0c7e190c566855b13e506fe2f585e50b6e24040df85ff03522b5c31f8641159a2ba4a448ab3101a2baa0dfc5eb0bca06fc335866915d506fe48085b70412123c24681a915ae06e457481bb11e623143f28aea837716dc245848f0ac604c409c8e5513e506e6245848f091a1f8c3bf81ada506231a0d4c48f02e6165a0d3c7a31399060e246848f1236272432788f5091615843bc87871aee26b20bfc79d155d05de2b386010ad505ae58c8817163220444058e5082d3396c3c98b4682c724ec6648ea082c3123424788c282bb0f341e783cb1819055e038894680c3038c9de80b680a7014c030414d8286038a0a0c671014e092209fc13f02822f0c09e8c2e828304dc09d8ca4827f320c60781391bc9)))) (q (q (ReplayFast.packedGroup 6 0x96472a805102623e6c07b426d8c6e18e456541ff801e023c0fe816103fe238447981d90916123c24692c31caa02e40988563159609a63f8851883ff07f40b086690412123c24688ff03a223142cb81ff09164b0c55e82591f363e8c76a83d909b63e2c92982ff1f5507fe24580d303fe395455e825904733e6c7d184db095107fe0a681e900a22be20f4c48b03d107f60b086690412006c245848f091a2bc456d8acf25863954028863f029a04c42b188f311fe23142cb81e99f3608cc0388f1282c319a4104801b0916123c24687e302c24aaca4f86e50c6a02e446288e12582079440a8a5703862b3a0f2c48b091a292c0e18aaa82c31fbc3f186690412123c24681ad166e058446281ff11e605f40e0843f11062a520d6c01b15b606b454241cf8202073a0ebcde700da073e07d802882c3082440a81ce811f003c2ad8161011d06a640a8a1082c30eac00d816a811f06a40b081d703ca286482a8815011e2aba0f2c1a902c2075c330944520aa20540f481e50cc206b43c486850f32419a0f4c48b03ca06b43c48f971f423ec436d93c883cb29d40478a0a83af288c0ec9055011f11a404741618352075c56f820902c21f9457c41618c6e1984245848f091a058446288f30f7615820ebc2090cc2196c3f1863b03fe05f4a2287e3102a073c21f8883271a2a5409880f6839f2abc0d68a748353006c578801b0352199c57a41a98036196c0d481fc835b1f8c245848f091a19043c481ac8353006c245848f087e0eac9558883251a2b6c5428a9d026210cc3c4834902ee23cc47e88ff105e165c2ca839906e503de245848f091a18dc0c2400f801e273400d880b13890186036846d0cae091494e81990c46038c03080f680db04046a6400f80da05cc00789d102ea27842368c72801f01b40ba8173001e06a440b816d14222a3c0e2c46d28a506a60b981c480db003c0d481b900da0716816880b144d01b6036800f0372123c33085971202238c0e2848b039e39540eb94cf155e18bc2c191ee83af123c33085971212218472a813103ba534ca67844d091611dc2ad934f23a9073e40b81ce838b098433e8685038a073e55e880715810716245848d258609cc0e741c38e4614620dcc80b13fd06a624786610b2e242443b820904ae08f41fe81ff0c7218ec12b8f1f038a2b54a448af8801f01b400d89f715b6003c57a40f780ae4892007c01b10a62a140d48a9d001e287c0dc8ab708ca4b72007c01b10a62a140d48a9d01ee2bc4226846d001d06a6333845d0f5205d40eb83c9069234f207bc677003609b4063c43f08d203da036c01b0352070c13789f7143e07a44c8801b04e22b3c11c8af10c820a0c30b861d00da2a1406387231012295c7ed8ab680db155c1ec848b091e11143578977269e0794479856302620e3c113840f082e0324036923c83cb199c2c8848f11fe07442cb81e5037a09a2141c6410036122c247848d10ae295c39180c7150a1114519822d026202e42b187c90a3109c600d823915e22644966826d90122ada11cc557089a01449618b2309110146226865d177e027c0288215095e1b5c4dd41e9803609bc4fb81c30aae16440f48271047209b433387e50916123c0e881ff11e6158c0da91ee847316442ab823884e3006c245903f1d4e138c2fa41e9803609bc4fb81c303d209b631f8641159e2bc400d944d132107a633385570b2209b40f2848b091e06f40e481e90b2d09b633387e50916123c0e881ff11e609b2137c80b038509b60db856284d3136c26f8eb08473006c2fb41e58036122c7d082391f2d009e23480272719070e0d489ff0036070c0f2881115e908e626d85f4844b006c0fec813156d0796511801b15e240b40ecc8171579070e245848f0cba11340df8637047223e4473947b0e3e070c2ad8ad48387122c24690610a3106fe00d8af4837704ec13741a98036123c2468209037219a40b981a9037e2404484882b11ea21dc0dd823d07fa231c31b863f13ee2adc5788acf087e521a0ddc01b0916095c4fb8af11caa04c4a67877902ed05fe2d6899a8037006c31a81ae803706bc0f2864f00360a4c34885b7003609a432882710515006e0bf82690ca209c432786910b6e006c0dd8af9133616b40ec8a2682ff0794575401b83760794134817f091e12345538ab30b76070c4d98ac10fca199c0fe8a110ce24f8c54787a90b2a240400d868f13ca18d411241fd841209a456081bb274a2aac31f829483b319a40d341c384d2079455981c313ca081c0dd86430272122c0bf8aa70b76123c2b188f315820746247848d0fca199c46241c3837607941348ab302fe2a9c2dd848b091e084c0e181d1120223d42b1863f0c82073c55e41d183ca09a45598ac10cce06ec0bf8aa70b76123c0d48597142205b40ba867103a1070e32881bb04d204c409d8a3314e906ee0dd8269158206eca0f81d913fe192c245930d0bda27340e18af901421a2c47d857d0af2289c545824f026e45220e1c64b261a17b44e681e515d61f8c32481c304d90586247816083b32b8c0ddd41f03fa06ec14181d903ca05fc24789ef13d227cc4e885c70f4616544848805117627ec22088fb13ba3a344f08fbf13a907f60dd828301ea20140fe4283837609a455789e504d220145278abc83b30794333866b13e603d450d41cd8cce118c0e681da83a3) (ReplayFast.packedGroup 6 0x123c24687e50481031e06381b881b734d450940c79016031c028800e81a3034406f8028818f003c408880b018e51d457c40c78bb62732028c5cd15c500b60168dbd029e050c0e7402d8322361c6de802d081e1014080928d2442038a013c20b062e12f427f8056801f003c4058050801f0144013800f00362b9406380db138a038455b89910036058400d848b091e123472a92c329a651c4a3a945f289a04c405c814d150a2b6c56781510ac623e447e88e7105e146438f89bb0ef2531c3da8a9d011a28f2070c01b004e01440078ae5018e006c06d89c51052287c335820907561f940708af11caa04c4a44818481c3006c06d89c51052287c33582090305036e00d80db15e2070c55b80e114ae06b450f85ad132106b63f2801b0916123c24682090cd626449668acf035a1c8c46288e10a3202e496593a90cae04c40c240e18036070c55b87e501c23f6c50f82090cd6264490980d9291e06120e1c01b02c2036e00d80db156e09544c88a1f034f19d40df40db9caa04c4226865d0fca006c07b8a1f041219ac4c88857259a295c0c280db150a069c54e801b1f7e28f20d3c46304121f9400d83490f4a25c445a903124fe29aa0c2c01b0916123c2468adb02a20612063c01b15ca031c0d381cb138a0f5c1e783d5156e070c54e41cb8cba031c00d81cb25562a120e5c01b07a62adc0e0d1591479069e00d8af100362b940638225034e287c104866b038227141e78a9d07aa070e6738a848383006c0c1c3ab0305069e00d8829262e27141e78a9c818f006c0638195901a2ada06dc54d0cae07043c98e5b02be2c748e2858c818f006c0638a1f0cd60824105848b087e036c4e283ab032a2bc432e8e552586069c8f78b2328f5069e3f4848b03ea47842d085a328162efa0cac01b0307069c56d40db8036031c50f866b04121f94245848f091a036c0c18991259a39549d48acf02a22bc405c80d9118a295c47081c283074d3406dc01b018e287c335813101b62b6c0af8a85270a2a740c1857b23ca0f8451e41838036122c51e83e123c105fe4028af081b7006c245848f0aae05fc06d856282ff19ac10487e50036123c24688f3118a036e0a892cd1321031e00d867501b604c44068ab701ee20a42348af1018e27141248adb02da05fc66281dc82ff122c24786410ac5036e00d80db156e39540b0c80915e1036e33a848b07ea11a49d480b30492036c02685a723dd014600d805115e9043e04f865d1e0226ea028c183004e058440b80510cae122c57c8ac1299e03dc1d59489144e273412b938d0c5e08548f74051902e060c01381610916123c2468af915822b8ca6780f70c6e1de451380510ac2082433288f3118a19743f4820b09164b0c72a8fa31f3615ec587851f09b64c0a07bc67507ea11a49618e55021e0922028c051139a095c0bf8a2680a3395409892c3091620a41d58a2715c6082433280f713364b340a68051032a07a47b641c18cba15343c9815f0bc216220dfc65d0212091c69294d3019201da0c1c00f15d5058640881be811f154c0cd814926f9003e0078027803606e44fb400f8036009c4c8800f004e205c4c3915912f1009e047800f0036009c1d5947525ca08aca658407080a034c0648161030606b4568863915e106b600d863b0c8a2b3a0c1c0b90036122c247848d03062bc45678a1f14ae1f8c10486690e4623144708518830702e4247848d0cc2060c10481d90fc6205446288e103c9064e0c4819301c5060e0fe8a2282c304440e780990489009e007808f02c2009c9618e5529a603240a18151035a060c50c81cf01322b8c9c5880f155d060e72a92c3026202e4245848f091a158c47c88e7030609a450b41839caa4b0c06494d3030506b672a81430262534c00d848b091e2b6c50f856303ae23cc57a8a9d11fe199c3d4859482a3006c1368adb0c7e2b3a013c01b004e18d42ff8607166e4aac0d68af0804f006c245848f004e04c40a7814302a2288c5788adf03ae158c55088f315f223fc3d4921682a3009c0a1814f0262122c247848d0396158c47c88fd11ce20bc0a880b901b2070450b81c31409070606c80c90172006c0e78099271607f40f281c1159d05460a88143029e04c400d8811143e2a140eb81a90f122a740f387b512922ada0d4c1cf135d009e00d81a915b62b7c50c802727522054557402781a6032401381fc8353006c0d48af1159e287c0f580d3019207040138ab683d7006c245848f293e089c54284490f12295c2b0932310f9070600d848b091a02e406980c901b2026452b8dc50e4629ac28c88cb256906a60e081a9144607fc06980c903d507fe46482268353198424781fd293e07fc480859702da00b40d441ff8916123c47a85610f12205453a41fd81a603240d481eb813237520e0c48b091a4ea405c80d3019203640138a23140a285c391851911ca23dc0e040278132009a0b0c00f011e08240b081fd04da07fc137823904e207ac57c427182fa52a4550423983fa09b4245848f258639540288131029a158c11c88f284df07fc047800f03fa09b40b081b30916123456f827b2586395402880b9029a08e44708268847319a4104848f091a23fc46281e90b2d07fe047800f03fa09b40b086690412122c0ff826f08920364a2f822715be2af4098814f04b208e407b426f8412122c5258a5b14a2)) (q (ReplayFast.packedGroup 6 0xfbe31b85b887b317149ae43b982ea3b5a1dac24f0a850ec63748748873f093c9ad40ab889a02aa1cec44b0e721ffa04bc78b0f1e025a05bc817016d0d4e3bf8c9a863f10d443540b7817a02dc0d1c541075502de40b8343016e068c138880b1c7a18e4332831f0d0e246443288e311ea0d4ca67947b0ef21c7c2588e330a22009c722435399420d4c1aec81f1b05068e0d18272821f124c0dd4027841619741cf87e9004e12ec0874097812a025a0d1c67902d6205c0d181cf901636ea0dfc639039d068e102835d0cea02dc08481bf034602f431c827104de0ec447d815d07e20e7481088631016081c7038d831bc6116416e843524cd0ec605e827104de39b44058d831c8a02fc30783ab89624b221aec0b706ba0d4e39c84bf096e1d9425887790caa1d543a8805906a50e7640f893b1ad50d76a2f8204839f02fc20f41a9888e1e443fc415b8272377205bc81702b5023e02a812080ef19d404780b701a603240e78077048d02de33a808f016e06a403b81cf013d09ce4058cf6844f4e842da415b8cf205ac405827304e2097412b8ca1034e33da05bc44502b6089a04fd29d082202dc692404f852e013c025809e86730d7419c427b840a09ec24e828e85d7176c58a427b840a0bac960820505d610f4441827b051e4eac4058baf16fa2cbc0f58b8885d7081421e9469015a1044175948d051e1ce41ce831485d70814a348411087a09ec14793ab0e723fb47e682ea873f1fb478d439d8e7212fc0c09290872b202c4088d62871b1d9c3b286cd096212ec387438b8c0636ca1c4c8111cf10e16218859286ff20444058c4e83b311940ec437b8c7618e44058e7886db30e44028c3a86d7202c14f43678f0e342218bc7e90caa0c5a1b1c6172765006e27b873f00350d8660f8c1520ba310a1adc75501010d6618a86d9061d0d4e20c880b194239146f18e33093e182419843438cf205aa19ac8111b710cc631e85cb0b550cb61a48137203d0ca626b84cb21a90c8e2ec8382863f176c615430d8b9a391217ec655111d0be62ed8c3a85db202c74141439cde04e461d40838286020a019c2e100650bae33c82ea841f083c77e42eb8bfa05945cc914d05cb17045948b0d026e2dda087c039021d0b4e1f8815d23c90b0e1ad94aa858301e40f142bfa52a26ea0aec2bf02ba0b020cec1a5033a00a2160c3d707a6302a15fc15d182e0f546e942bda6e237843bf8ddc8573186449942b58e1a2c92151c7ad0f564a0205bc61b016d0a8639c92ba853f17342ed8c42850718dc141429986ae1d82141c6391cdd09ee13d8283052a094c9a5429590162d02149c80b18bd0a0e14193ab051f202c4088bba8517202c4088d148507205c408847f172509ee7ed820484e7202c5ca4271901630aa137c80b194109b64058b1484d3202c5e5424188ca51a211cc80b197508ae4058df8844b202c624401f803e00540b3421f809e0a5a095c02302560baa10ad4c706f226ea108cc3d1cf631120ffc6390b96124c34385770a2907f64058e4a83eb225c213845305ba3e6481841f399763d2473e40e18baa03820f5c349079642620f4cd370f4a35720f3c431043d07960c18e8483a3072c0e841d98fd60d62007c00f0f09075e007882683a3003c47841cd801e1a7a0e5c00f1049070e7058e6283834ffc1f792e280a7014c31541b989e214ba0d6c6491275065670f87b31e6600020c2c8110307202c74441418ca22574946804908da0504059928a82ff36440564161976a20145d99485176a202c5d841518e3e0e2413a8306829f412430140e182762b12068c4bf0e7235b43c6809501821c1c3af405181c63f2a00dc6590a5d003e07081512912006c4058ad5001e0344a53865500a2053a007c15101c2006c00782530d16289a068c00f003618f4245848d0e3e1ce4068414f8036202c070815129124d7ca5387790caa05845719469029e02b42088a8b06fe4a42028c01b101601420b0c00f003618f4245848f15aa2b8c52f856128de207a0a8c1511022006a0a8c01b10162be2070c01b102e006c4058ac081a3297c05f881f03e621a200dc01b15ea03440ca40df81723c22068c01b01a207044e240d181c2006c57a800f0b5a287c0688ae50b920732068c00f003603840688adb01be19243238af1159e1fa408940df801e006c07085ad143e093c57a80d115b6037c431893b150a201447d8af081c3006c4c840d180362644007801b01a2271409c86430916123c06f88f30baa158a06fc01b15ea037c2d68a1e81a3006c06892c115090346007864300362bd41038787027a034407088f3143e07444148ae4829f003c247822282871c6496b40c78bc6031a068c00f0916123c09e8568818f194c108400f8036031c57a80c7003627dc00780d1143e050c226814f045627142e48ae501ee06520a7c01b018e27dc0a194cf28f61b540688a1f001e16dc56d85d50b7a27145729471262e1e6c7cf87712195050e00d80c702fd0346063801b02fe006c063814f138a27dc007947b01a22b1c2e385d115ca2b6c4a5815312d1034600d80c713ee533c3bc814f138a003c4068ab707562b6c9618e550b7a04c40a18ae501c2054425c80d0829f031c00d81950036031c0bf801b018e27dc21f800f0bba2b1c2e48ae50baa2b6c4c892c3029612e407140e18916123c19880df8412) (q (ReplayFast.packedGroup 6 0x48c09084b112aa12f4265c041015112660858f8c8893003c23392dd0891052e21f90090296038a224c00f08924ec4145438d82161d641c68337058a1d9a224c811001e11249d8848b90163302224c811001e202c9d882570cca176ca3084970936339c24c8dfe871b1d641c6442584ba095c62f441d9276207c6ba438b922e246494c88650c0624ec6ec437b88ce0d3e08583238eb2513c17cc12102460bae02080ea85bf0b7c5eb825317890b7e12e825718ad0a4e12b825d03c3204462e40b790163022007c0b703c21a2c14980b703c2003c33c8167047b202c11e4181888212fc39c83150622060416587688527003c05b81e10cf2059c141c25d04ae0a4a0f0c0b703c2099e2d6828e83c30784007423d9796094c5ef41e186fe095c1454143903e15049b1400f801e078431c814283c3202c6e34143801e025c05b86790d16059c04b8441101630242128c8119b619940a185411b8207846b4881f10c64a643018db31f7e34aa0f0c7390ed21c3469541438cca1a1c2a389171b4e4a64673838a812f20444058dd0801f003c04b863910162ea204bc097001e078447d80b7055a050a0f0c80b0505050e00786390c7a03de4058cb2812f0dec007c80b001e2ea4405800f012e12c49584097816e202c007814303c208f459780f71682117c05b80f7265e2d0458a82eb0d0e245c48c929911c623d411f80ef299e1de4a3d871f012e2ebc28884b1173d08f605f881f10d2219c43288e711ee246458a82eb0d0e182c30485170e3e529c9af86550ef22ebc09c897483c309ec5b54143851e003e405800f1876078405b868b1a0a199422f82f9028632cc96e84651caa02b470b8131078a05c46d041439016078400782f9016e1a2c682866508be30ec220823d0286099c6738e17053f05c41e78da084cf39bc6f881eb046908f622088fb1be204dc9c282359c2e3efc6ac41d999ce385a0dfd4730969003e05b81e10d16202c33c800f17be078c66981bf02ce317a0dfc68b103e02fc434886711ce22ac47b81d919ca23ec6858139046a06fc30586090a2e25d438f8448846b1a2c2a084b11a01076622081d91a1619543fd8779065a00c20f1c68b08824eac24e84bf0e72138462f8d0b19ca07660f5803199da3efc666400f816e07844058679001e07640188bfd103e059c5e54031a75600c45e541d98cca219448c84b1186a4c142a086868063127425f8739053e1de401884e1182900c66218f49027a219c47b817709621072007c665016e07844058679001e00c447d8ce7053e08d494c89170d0e15040bf84b1195900c6018845f0cca19e40ec823510e2078c0b88323047a0ab472a80ad053e04c41e28da0847b117c332820918f6323465685db05ba10bc2a5814f069231c465c87c310461c342f0907283c719e40f142358c06078e0b38c9483b311042328fbf25ba31c2018c45f275600c46738c9502e20c8c0688cac80634eac24e8cb9053e1994646854b12ca3252007c45f0cca02dc0f0880b09ca003c47d8ce7053e00c43018171079e21c46d088650272207c6ca40318cca35ec70e84d7037d003e332800f006235d42458dd88063199449d88632532180c2ed84da801f11047df8d330882119424083c508be19943f48591026e24ec218886310ce4a6442e88ab047e08f407780f101e605bc2ed81e300f2047c265871f016a00140ec842300c60d1c37090991e8e0dcc13380310efa075c007834f0fce13cc16f823489971104a53935f0caa132a272c0b703c21104405849d097e1ce414f84cb09c335b426fc78d09bb02543b244cb88be199426584dd0c0605c4438886505ce0f3c6fa81391b4113763328dd909b7151c26bc54109623842265ce651f7e1da4258939083c307841c4c80b071112d640f80bf177912be21b87230fc6207c05f886310d23a5c460889924b1078605b81e10b5a0a2a1b5c81119d507861bf80b7101607841b584aba91a0e5224dc665095a1234245cf2b0c050dae24d82dd08be1994104848f095a122c217860306920dac43a84030a961f8c176448b89360b7422f86650412123c256848b085e180c0b88349087e21d4201900902963d6c03a80e283c30dfc05b880b093612ac0f08496856b204464941e188be1994256860302e221cc191885d2966176c1e781e100f2483c15a83948957126c2478497087a12ac1b584af091a4b7406c8411015a122418782c9024912be3328137270a12b64088e268957484c245449b88ca339c96e837f09171234245848e8933151c2a084b12965125e4088d9c891f20446ff448d90223302245c6650962176ca5985410a8d0c8e2a08322891310fc06c860d21424ea218fc2dd063e207a198c5410661059ea67865d0ce64b742588027271a119405694d30bfa0e040b393611f3e504a23fc4610fca2d3a156d47b0e624eac02794cf0e5600e421f92dd08ca02b4961814b07e6038c38482ad01120b5223bc0950831115620892da88931de49af44258bb63022146c7350519107e38f8764883b30d42498c4288331c1c3b3441787aa14c220acb2f017e2daa209c5db0bae1734617410f8ba6043a028c01900a105a6223816887df19841f7432d88620cb210ac04b042906ee2ea81ba842f164410b43fd8fd6153a1dcc45d07710a8622582a087f311ac2c243f587ce1e620bcc46102f1) (ReplayFast.packedGroup 6 0x3dc0078e731a0a113423c8234857f0d9405e428380620e22114c26104ae38f43458d0480871fa4a2f8043018503de07b8031017a00c4345838881ef08a401882df017a0e2422080f7052a0a0c47d880b1cde0d1423d8e16852b202c682428382e617144058df105ce099e09b83d51de508a60078031101639ca024c04921c507ce2148453070d00c640b803083c70f442984183826e3bca0b4c8111b6105760ae83f1231d02160ba87a9192d010e0838042807b04243bb4031810a003c33c803d0062533c0b483650bb607f472a820525f6029c3d986b910163be47034169801e021401e8031299e19e40b482570d06395427292fb25ba11940d587b31016343c58b8cec82d3003c99a80850062202c0c184e5010a003c0fe85db007a00c4a3d872b299e05a46f188fb00b2078c2a084b31c65078e72294cf0ef23bac1f741698c720f540b48e45027614d4662838a82d3533ca3d872b0c7200e40f1854102d238ca0f1c1730d0e0e0c48b845f253236ec276823b01de140a0c1c00f007a060c0f188fb02c20a545d7834519ce2e220f1c00f007a11340c18161052a2df423c8b891f7e2d5a0c1d4cf0cba003c33c92dd271a02b423292fb0bb636443d983f3055a007c0008e650f86480438684c082d351ec395873103c6533a018c00f010a00f4018816904ba202c3458ca082d300c40078085007a202c0b486610b8a060c650835d0cee218c43388ff10ba23dc102810903e6378c47d8e450a9204e44ba87bb0b2907ce09b83d5064a0774703816d2745060e007868b007905a634581fc80630a0c0078085007a05a401884e510160d74431929904761a24077844f08be36ec19182048063003c042803d02d2171433c8441101600c420a80e921f217dc2fd85570caa130ca5387fb0e564bec2bc803921da43d4370870725d643ea018c03d0cf200c447d8ce70bee0f6c3d9818318be32e41a28c948307171431c8183103e218c433929910ba23dc0f98d0b19da04e419241f382e62a448da8e1d0f7635ba0c1c5071b2a0d146bd4031807a110499a803118be323423c81f3192900c60c185410882171431c841d10c6219c94c885d045210d40188ce51bd605cc344844f08be12046d383c5083253249d382e9016237d2018c441026e0f54192838b006108a62838d75026e0f541c541838882171431c868712322194292841d02e6060c0f9cfbf18e1078e3c58477007105a611481fd0882202c6cb8cbb1a1e207c4319299072e38847df8d5c807b05a401e41db8916201c24641698cf2099c0b5403d830a171433c816b08920a2c12b817302d200f442985f719ce07ca01ec449030a05a4405848f085e0a2c0c2817304ae082433c816b25ba074c2278465012e1a240d584ad05ba21c47ad803c82d30a2c12b867902d605a421d81db08f6126a0edc257100e1ca4795848a82d3095c33c816b0c7205a4246849b091e24ec09b8465076a219c04b885d051e0e2ca6483c51eed05a6403846309160e7c24140d1892645ca042c08502d21ce4a3d80d104ba3f6c13740d1801e02140ed8169096e195461e84bf0ef21ce4a3d8fdb1016328472285490272127c1ec8de30a82034471941db9fb607f20b4c6791fb605aa076c4111fd902160b484b70caa1ce4a3d800f0cf230f42fb81db03c602142728173232a2224076880b19420ebc72241e3896e195400786790bee30f439c947b101610940f1873928f610940078173048207ce0d5919483b707f439c947b045212dc32a86790bee30f425f8779266a18e49d8880b1976343c73e8dcb0272117c0ed85411cc603446fc816503e645ec433850911ee3aca0edc3830a8e05c46fc8ce71c4105a60078168830710943438383057e116c64a41698cf205ac40881db0916074c40881db09160a2c0c185c504ae19e40b4816a83b7204433c816b0c725184145818302e6171433c816b266a025c22f83b503b621cc415848319ce202c71387a70b39120e405848e82d3025c22f868910e62174241828e82bf0d440af8b1d16e20f740b443db887606ac444835107b63efc78b45358f0e4132294c5f72329149e21484271ae9149662f893b19c90e2e2e282571fa50afe48c886512760e2c672422984ba095c62c40a78fd24b0ca6980c30192029c6e2404388da4a741228617008501863aa8766808701b4030819901c6249c08d80430451030e96180c91caa113432e820b08da01b40718057018604ae095872b057d147e3d38cec8907484c24185f70f6606ac000919502ea05cc3d18cec81170414045448381b24ea4098846509060f141608124801f068c05e800f1016068c40893b11cf1146e1e7842f069204ec7dd41a3801e092c0d1451980aa0a8228bc70b0e81022e04581228a271b5c36d935e8347068c28c85170a25146640781a304e2145e00781a327620dfa289c817185514461c69342862f19cc2da84bd0a6a4e8408a83168a0f202c66945038eae3c4227fc80b09db205c6a244979016205c6c144499016125a0d1c1a30892081226bc6cd0e81068e26b844909ca205c12b86650c72176c0d1868688331d5c20c44d78892139440b89172532095c332860309ae202c70342b185620cda275c0d905410bae08586732866048409184ff05d5135e26b800e89cb202c40b8cf686bb0d7465044db902e328226bc10b0eb2))))) (q (q (q (ReplayFast.packedGroup 6 0x114c1af82dd067a0e0c1288d13017e084c103842705c63a0432a819125421c7c46492d6832338946b0809b1dc2085c99b81911b7a178c07d806903f5085e79987b3202d08564068427197e389432e9475089a4a349618e81026202e410b81a985ba0cf445688990fe20c1202dc025042a0e7c761880d1bfa0d441ef805b1a2601b40c78de708da156407d809b028a07e202dc44704a206a402d439f9d862034229833d073e09448908d12873f0f4c40e4215804a085401283899d9a51c47e042159d9a0d7c32e844d251a4b0c10a814d011a14120d4c71f0352137c3fc43839f4a20721c0c6271baa10440c3818d0132015462a437d9baa04240c3818d00aa046a1bdc647017e4cec43388ab105a0f1c1a4836f1ec220721b6c4311f790d861a4946b01de048a1adc43120e21e1c7a043599c8e0cbe838946f0a1d03d67468e9b01e90c7e04380288497092c68942e382aa4b1c8384155827a085a0a2c14502aa00a216bc3bf26ea0b5a10bc7870f6905f61718c5481eb390447d8dde81b7344c7128d9b23b6207a045cd7f017e3272032c5490b7a088a012c0db002e00944028b14804b5214589401780fa036c01280170b5a019433693730d221794067836d0cda1a3c32892230d22179418b9373100a3104249808b291a2fba045cc4117921e640b28c130f0e04f48ba4065987619b4347865126e6488c05683c51886313c5e580f5087a51a42088465183e4ca410b8c14802f01f42d6817d01b601f4a428065002e201461c40658d2225442fc808b035e1864a0f80ad087a51a4207841108ca01940d587b300aa04bc0b2838106fa52341aa831106b60caa00bc951283e1a4418f8ce7291a0cac00b874301de10541978805188d0cbe402949718390c7e4028c13188e2fec5e4831f188105f603e85ad00fa05f406d431f8a1e51bc920417d987606bc4a88c430c3252146278bdf1892507c05686910bf21dfc04580f5087a51a4207841108ca01940d587b3183e01540be87a7025e50648de40f5842e0e7a03ec07d0706036a047cdd5021201d4957877680cf3754084913300ce023a03ec0db004a03d403e838681eb5214a0f881317ba09445e440db9dca036c754832f18964b6c05684110302312c5fc8bdb065e313433592db08ca306c05683c5089e4ec460282090f4a03d45f6948d182211fc1a4830f92be22d4401831d074903d61978bf9015a03d460883e717d903d61978c4d25b6119460d87a52762301416e8bdb0cd61f9405683c5089e082461b842f08fe0d244af88b511820e9c4018895169a1d0c0b38765178e1c7ca52408f8336023a041c10517150096041838901ea009458a9109063d009605683c528d211947ed941f22120d8420a843d0d223f6c0569469081e104423281af0c32019406a80b92212507c1e2836112a2113c335830f291a0f6c5f7852110c64a6411f80ef024600949b4430f87b620146098c4103d63072032c30f024a04841ac8c55008a019487482c908ea00a42f2925e86c325445e58c4f18861dfc1b08217a91a2fc207ac3890106085c1b693b101e9085e1c4808301ea085c5fe93b107dd085e1c4808301ea085c9d8837b049610521bdc0f503a64ec41ed881f10c64a644a180ef0cde1d6429f87670eca13f426b42178712020c58a80f503a60dea07ac0f5290a0db207ac0f5042e521418fc8051625085e58a80f5875e03d418f82170b5a10564028bdc842f01f49b98bd10cda085c5ec431f875e03d418f941f290a0f6c231866b002e03bc11f887110ca207c1f7c80517f5005e09082f902464cdc00b802501510f6e4028bc8863f0ebc07a846304121f9405683e7283e5214402831e87b30b74257431f9792304c6038bfb063e307207ac0ad17e20f9c1ec80f5182a2f7c60f8bcb03d650f43258c4281eb03d45ef43d9815a0f9c1ed8bcb290a0f6462743db8ca2305460f868f08f219b462443af875e02b41f0846525b620145f7432b8eca0cac3b343d984122ff46048c1505ba117c25743af88ca4b7496d8ce712a20e7e5fe8c4f182a2f2ca4e8c428713020c1c48383985652141c14389a90a0e1e4068813189d0e0e4028c28862f494c9808768845b111c3fd92d70f221e3403d80630ece1bdc19b4149888a28cc0a480e30459020e772832f01061a2c5ed8b11097e1ce418b84e118210c5e25f8779093a30fc96786350c324eac5e3873906be3d2409e886310ce4a6447b8c4d0eca1da478f8e650d9e05b495980c1188a1dbc18b40839dca0cbc9d88ee501062f6c06dc68b065d020e5fc8ee5180a117c1978c3708820e0c60888fb187e339c60d8345188a31343d2866b0ce6059c5e3881f10c64a644ad84b11e3e250c40185fd186205b4077874301b644b43bb853f0dfe020a1c1cc0508be08241c18c1b07960d2462687a50cd611fc4af8871116a200c4a1832707490e0e2208fbf17d90d9605f8e99103d0cbe6138323901a3132174c44b0ffe396c79c42a785c20a9c1978feb00a90b7e9369277099a437a005c44b0e7a002a14cc2e108d60a6215fcbc1184604f460642838b761a6a133c3c90307060c49d423584ce24ea114c601106107660ec8c85027632ba0ecc137027237b207bc03110160a0c1148031050603dc15f8031017a202c0188d050506003c73982351be223ec737834503b108d640580310506) (ReplayFast.packedGroup 6 0x9c64e8137040e007c701805707e2393c0d08db7076e066a0d0c7a508ba1f9464e8137040e0d241e4842f05ba11fc46088b510c6229c4bd83a701620cb4723816d1c721de433a8249080a3b6a0cdce031c9e1e9422e87e506920f243d98e47249a0ee40d388b48187009c11380c282bb096c76640c380ae009c00f832307e20aa440683d1018607d40838ecd05ea04dc103846f08a219541698ed902da066c0d082d502ba0bae39b819085ab0d2420086051ff2058c3dd832c85a70d243d98f331d0e40dc19281a710b507d61e88ecd05ea0cf475d40df81be07d2154c32307a2059465a8f43036211441a491631d9a264c4068e80836332d40b2842f192238643c385d51e9242642c9916d10ce109403c85fd11561c345238376834f10bc45494991045057665f837b1ced015e013829d003e2dcc1f88f27003e009c14e815d16e60fc47ca8f930fd20c8c8e9803f00ae06c45a2906d085e030c1a488c110c62034095ccbf103e39da061c80d1c49015e17882f305de43cc8f38379238100fe0b28cb5228d009e7638573003e009c96180c929a63954a67947b0e5600fc9b08dd4804f1134013851d00fa007c027812b034e113428e807d2586032472a83f116e6533ca3d86ed25ce015c7cf80c31c0633cc72781710f4a46b2095c44d004e147403e812b034f332c12a8d4082574b0c0648e55003e0fc402784710256015c04482d100de048a095ce55089a082c3f4812b203500fe01c80570e1202241b84027803e009c7e1844d007e332c0d385051c06421472740279f86007c2268b7307e200fc01381a705a6533ca3d878f0f161cac01b8709055105765a681ab02b90b4e12282c1901a380c8428cf2848b3a046898e25027617540b8851b10be07720d3d487002d00fe0d3803e804f007c1f88027299e51ec3c7878b0e5600dc38483711ee2328c3b34027809e007c1f894cf1cca3ba43868c310bfa0b4a00fc965004e007c6a04227901a313412d8cbe8187095476540278a0a007e24c8fa9003e030c17580268323033417f412d88da01b412283cd024102c664e808b0c8e0882013c80d1afe377c6138db7193a10bc09b8027262e33cc055881f0432037c71c40ab90c6219c94c84b110ba250c71780ef0bba0b0409140279bbe327409b84611c8e4244679846d08a5007e027844d0a3a01f496180c91caa030c406801f29a6395432e87e9004e19cc80d9361025a083c27e94cf1cca02ac113401f808633cc2268e470f4605cc2e48191003e0aac04482d50e1251ec39580b08323377c02b93671c8217dc3c391b3032246d2229cddf193a391c33387a30b9208a4222c16d073f04241224229826e077411481828187393c6268dcf1b36149c6fe83d1088a344c98b8e87067a114c3f480c3197e096c09b881d0b9211f41cf91451cee476446787370af615f44328628888b0cf422987e904aa11f47c888cd119e4a64432889724623a1c8eb8445197e197422692c30a3a009c05c8bbf1cee4ad428491d4888b20744d08fd11ced0e7e0b2839f196a4512213c3490412520c4b844259a620d2469c441d8cb244a220ccce9049e324220ac3c9075d0fe61fc8c1087ff31fc1278cd881c322bc30988e90c2203821fccce1049e32221f7cccb049e31ba1edc09b254906566bf8c9d0116081c950403f832a0f1c3d9803f1c4908a61148858879b066406643c78f6634bc00043c3a8f244a441c808d01990dbe301814f270a21c43df836e875f0f546eb43ad8e9e207c735439f8bee37dc8ec438382e20f3c117438191f639021b7c8a906590bd6228842908fa233c103813706920bd2181c50f194e0db217fc52d0a5e129427d802883eb219499d82190c0a07d217ac8a910ca087410c836f06e6181417f82f506050df67e4837284cb0f5c132437b84b6081c214813706f5093630b824c86e30fc402782da85d742a414e404f889a1974a45804e80b3016c06d8739097e1d943aa875100b23f02141c38101220df2100c73909c212fa0bbce9b0ffa433a0aac09d0401036e012805b08961ce40bb84b70caa036c141880d1c4a3a040aa8d1305c622bc05c88e9062a143c2088d871d0d0a0e25f8779096e1954128880d1c4a3a74740417780b6009406d84b70c2e4a8c76584b70caa12fc39c8251101a35843bc8e811f9a04f47a48e6710ce174424988f702ed092e9fc82b70785064673293f881b7517c766405b9d86009402d828301b60644406824a8323009440683891c4a094440f821310c64a6454882eb1d0d05461a383ff088e05443fc40db9d8620346b0819106be3e9404d8371070608c412880db071a3a1a1b8c09b06e20e0e8998d1286e3026c2138251103e219c45581551c4a3a04a68865525ae1fec39587790f160dc44988a4682ab05547124283804a016c40681910f96115c6898251070637f40ac8e811ac20f7c1a8846b16360a941fc876b1cce0eb43cf816d05063a1a1c1cd9b017e0d7c1e98d6101362c6c1f282a529b2399c168870b10720a5c025910d215e13248874191901a064210fc09b07ca0a94a6c81f905a21c2c10f4191997e021e32e844d251a4b0c0a6808728b1016e75d802500b606444068dfd1ac251c465f84531b360cf471283cd103a094410a8d12842f09d4791419183223b0a10ac09b2265064602d8025042a20347128349004a)) (q (ReplayFast.packedGroup 6 0x1e00f80070012456469840099f86001e0038655003e51d400484730d161104056948925b649fca53888322b20f142278c6f1ac234e438f947520da34a43d283490fca10bc16e847f1182257c45a8ccb1aaa22541d2866b017e0c1414d929f1005002600f8009002a08546a04015803e0024003810d0a0a1cdc04d939928fa03ec08080d700d201b404c811103f607e4203840f03de3b6c2bc83628013005400f800728ea41b40048cf31c06116c01387371c9e19ac063812b1b6d031e3d2847f12be0b62013c015001233cc00f80071f4a06cc01380571c06026ca3a865506c2391c2f1854d28fa048c07e80de804f007c003947500120054679906d1f4a36dc7018655004e1c7c043c7f70f1e1e2c26e402785ba51d471c834908b610bc0d980270fca19ac3d2847f061e0652004c01f000e043404385050e6e1fa43ac84f7018e00244888b1f128d021e00f81b3000e51d44068cbf010e373a086c1b3010720340134015803e448400a406d8caa0baa00ac06d000e195400f80151b6e11ac04187371e120434079819102060abc19b83330ea61d5c20480391db504ae32a87f70eca1e3c3c5807a810700540368db7000e020c00f40dfa66e03ac0348bf2810711aca3a834e802b203403680070caa007c0d98dcf004e1cdc6b0809b07ca0a947c294d905a206443858015052d01b600f800700da037c00f94750106350439b865528fa04341e180f386ae051ca3b40839a820f9404d8083273251f407f80eb00d2012c10181f907220b6a070c2dd085e12d41b289430e4209dc07980f103a1037e0d9880d010f081c2178e4f1a26009c19e83d304a207cc06f88ce80db007c00394751da1001e00f8087000e1a2c22080ad29124b6c93f888322b20f142278d3120da31bc6b0806d1b8636bc6e480bf01b70d241ad406d85ba1f942178d3906922304453836d1ab5001e7e180071f4a021c00f842f00da036c7208c9d1c061e1c09e820706920dcc18188a71c8e361c1db8e4f089e36dc3f282dd1181036e406801f010e001c7668e251d020b8c05c947d1ac101b621780071f4a021c0368e411c9e33cc64e8e030f0e04f422e866b06921e941b9835b114e022c4ad8e3910061cdc13c406d800e021c7668ecb04a22034032ce2503d63a02003cfc3003e001c03287cb1d7d01960038087003e41b403686590e6e01947208db71c9e33cc64e87e50cd6059c7238197043e3502032c80d197e344c7408dcf04a20f4c3c38065201a3a1c6b08347032e0f943b5406d8366009c7e2880d1c8238e464e8787248204f443388f71b5a350458d8e2e800f021c00f81b30632001c6f3818f254611b498b806d0c2e038439b948713ce0d8c3fb840706160464732812b0495001e043801f20da036c3f280070cb21cdca4387f7080e101494a880d1c8233cc64e866b02ce391c0cb8d4101360f943b483bd0f5624c20b3c643065e143c2a480b911e606e44624007810e036c00f81b3000e20347208e39193a1e1c920813d10ce23dc6a0809b07ca36b471785e90e1a13bc41c82da82570f941ed82db09ce17ca070c027101a39040708e38825319cc10780cc81b73a542178e4f197e344c740833d04a20f4c7f14007800e036c72080e1993a022c1ac4007800e32c473580651ce1021e00f865d089a395496181310172021c0569159294e49fc44183c50e3e34c4694842f1a720d241be88a7115a22640bc8d60810f007c10980870712377a043c01f0366513407081291f4a4b0c05c8e550262113410587e9085e0d2404380271d7e1f9422e82dd299e51ec3bc827d016a0dcc21188a7115e06a423888c111d23904016860709d2391a043c087003d04a6701805b1c250386027801f036651349618e55029a023402b40c38ef2533a02bcd4100b63552013ce4f00b639da00fc0270d16015c668801f1af235cca44802501860ab443c90851b35030e02b80272912009400f8d790d1633440b88d730792364c2ea80c318ee21e42d940c3804e522401280571b26175400f868b0cba4e34a67901b1b363e7c09480c280af015c0139489004a1104345801f01c2059c32a87fb0ef204ac64483f919c237bc7978dfc825741b4012842f069204ac3f2845d033649fc3d283ff05ba230421388a7065a316a0cdc19b065a229c4579299105a31a440f8d02825700948468cbf02564b1c196416781c2522401284410d16059c0d08c8907f233846f981a7886a0e0a0d0c45d0fca41b4012842f07920d240d0927f0f4a0ffc16e88c1084e229c62d836d1a0d06860cd83ad10c6219c94c88ab18d20cb43c38d068337421462d4167a11a37f41e4824481c35224012868b25ba19749c681d3299e51ec1568f9f015a4b0ca69844f02621de438f9361078a02e4070819b02ce37ca0cdc42f06920dcc45388ad116622640bc8cd90f4a25c20bcc2dd060a1e940bc406184220182070cdfd1b9e3a0473b842f06920b7428d863f0baa038202bc02729120094345801f00ae1064a4494cf1caa3894a69868b004a0ab47cf8e1926c2059e2ea80c382ce01862fb8d2f169a46d202bc027003e522470980250882015c0618655294e1fec39580391a721c2403040c39922207c43388f7075e375c2178e19036217540dd810f07e6164c2488e0d00f21c349d084ee80af38940b383c6804f3b1c7e180c3184e) (q (ReplayFast.packedGroup 6 0x106470c822f02da4e8415c403f802e06cc003945f093a1a2c0138cb5192200ce3d2805722e1009e65f908d00c9002e00382410013001c0048017036613ac0368fa907e2009c1508487009601b4170844b041a1ee4083846f00661d4c1998339054e002c99f4009808a00fc00b8ddf0012393c02c80070e7204243138121082202e4021806100bd01660d9829d0581009e25b829d0caa009a022c0070e72112c02c803f008a33ca01fc01700120574406803e808b11b4084839f033e066402a8313062a047c022934880b3005c0d98fa9046201646db8ddf1c72002464e829d086204dc32383b5043a391c0558e4e80b3203400b8255007f00240038739002e39dc6fe8cbf026e18c443384b70ed223dc6b086550e1a3a040878e66804f06cc0b2803f228e41dc6444017800e1ce401380070896005c02c92c122b203b424240758402001a036c1170206146408a829880b301640368d4080b301b402c8d5480db005c04d80070e724f6c3b240618e721954036839d0f1e0182036c6550f160e72030c0c1012a4d5202fc65505d1016e056805788aa0602021cc9d1c0639047d280db1bbd009e06e841c8037037400d4009a8be001e0038447290e001c00480270366010c47d868b1b263344673817f1af231dc43c813902e2116c2ea83cf1b4219ac6cd404380123b1a013c0091b1e001c00b92c100b635fa00ac6670109002600a800700124b040128ce70d1623ec0138435008639ac70c8d070c8e02fc1278bd318d1010e004868b000e05fc9608025008652341f74043800e002496080250baa009c21a88fb0d16339c00a801f088e0eb4431929900860f3c634822f0a22005422e87e500121a2c003817f20da336416e88c1073600243458015000e23ec9608ce7004a007c68184b119fa17f418b8493241e48ea021c027000e002447d92c1004a0eb443388f710c6256c94c868b19ce005400f817f20da111c1af8ce91c26250c02180570a2236ba02bc7a125323c7c0b7894300be118c54c84350fca0b7407888c104d6072c3dd84951d65010e077800719ce1a2c67484630cd6200c3a1804300da36ba021c743086a0b74190841f0969009e003800902fe5234637401f9a5e06ac5a685f70f6646d42e48060802b001c004817f25820094673868b11f6344c7408e252112069c65f4009800e002400a8e39003e06cc47d8e410baa009c7018b73008601dc64e8435027202c4433885d00ae077c03c913280af04240b6800700ee327421a80b110ce23dc41682071c9e11743f28ed908de36dc16e840307363b64237800711f6390422384b11c5e17f42498dad0ef24bdc3fd87f925e648ea021ce4f1c061e9472085d50c7e1f940d987b31c8e17dc33381750a9241fc6ed89011056230c4b084f11e1a1d0c08486770a7d009e00388fb1c82175472780a708da327421a81390162218c47f8fe70cce1e8c2a484450b31007e00480170212031a00ac80d010606cc00388fb0852002400f8b73002a3f5c7408e25197e096c013833d1b9e041c237822f02da05d476c8e86802b084c00a401f800e23ec21480a708da32fc73b8e8104b6207c1eb822f10ca05b446781f31b9e041c126822c802b06cc0038cbf0cba010c03b8853029238943d98e871e6617dc2e4817500ea46d2004c007002a00246db801f00ae07b432e94cf28f605243c8878d0206018c03d82b0803f00540048db7003e380c6798e4f0f4a38e4003808b00fa31a44388865103e32740578d40811719ac22d800728e2327440f88632532256c4a1880301de1d0c036c7770131002600a801f1c0633cc71c8007088e1fa418c847100ae00240f68e552586082ca67806d28f5002672787a5000e31a40618873193a22dc41580f50012391a02bc015000e0e0400a8cf3003e380c00380170116391c0c584bd01ae03fc0a280290122037c1f5805681bf080c2d381f881af005c063d39900ad030e21a82dd0cd6116c0038447103e218c94c895b1286200c077874306421ddc0df408b82ee03bc9cc8d40803f0054679808b003e07b40038e4f193a38e440f886325321ca472384b11c5e17741c081b30aae04e424985fd229a4c0c8f7408b803e022c6db846b069d022e71c801f193a022c00b800702b239041ef84351c9e118c3f283510412111c16e80c71c8e065c06181310162218c43488671182226447b81510ef236b40aa8e2e818f0b7400381591c820f7c64e84350116393c231866b0fca0d4410484470f46031c09893ef018609d40b694bf120e24244b1889b10ee200c18083211339031e64e8647086a022c058886310d2219c460889911ee05443bc92b2818707e404d8cc6803f001c71c947100fa3954098865d000e05240af8e410c7e393c00f8e47034a533ca3d8d910f221e3439582a30566018a00fc66b02e61e8c6ed890111ea030c9594015821a001c03e801f16e6005414e880d085223ec6898e25197e0bdc7404015803e01f44068014815f533c3c6947b00c6140c07e8103015e395204cc10b0459005600a82551a25005600388fb1a2638947408345002901b613e871a803f007c4068dcf09323582034c7590e05007e19e845700fa007c14e880d004f39dc65f83d71039007e40680071a260f5c12a81f3119a4a6491880159d0e002632e84bd0291001e00f80070012456468e40099d8e) (ReplayFast.packedGroup 6 0xd403185c501ba076c31e825d010a120c49d813700ae218c43380a72532217407a828b04760e2c07783c5072a4d0c204858e80a300cc039807700a20374a4480ad07c20e52028c033006a01cc03b80dd29120144241829300f611e415a81690c7a0ed203dc2930b8a020c0f0805706d501ce960807280ef00cc031844100ee52dc7df880b17e101de01980630d1600d403b823d10163054405809f08f2307a03bc0330d1616448ac87b300f6000403b808b101611e469d408b8b221ecc000880b0a3d01ee01a806504a601b64058c7080cb202c666406386fe00cc8ac839480a316b4019c343006631f406e8051102e09c2028c81700a20d0c01988fb006a19842c88e3f04de018c100849680c731f405e8435015602fc40f92c910d22264031880b00c9018e3c68791012a12cc031876480cb027422387fb0ff2185c30d871f286601ec16e8d45060e0fac10b4051806a0144407825f09b50146019835f006a09bc02880b48073356468f80ab1aa100ce40b8343006a198401985c304de019413880dd04ba195439b87f7010e4b2425084f900721c1c3b4406580c200d413780330b86164433c81650bee0234032806d0d0a45da036c5490b86088a032c2bf0116056a019c3430066019432a84b70bde027407b870d1e0e13bc3ac883929d6483c1f282da80cb0d0c019803504de19842c88065259201b4043c655096e125c05580bd0e6e021a055c63d028501b601a826f00da02d2019c343006a164405586590e6e1fdc3bc8e3f011a09bc2a48061093e00cc05a40ab868600d42c88e3f011a152413780ab092e12fc3bc8283016a127c03040b584a6202c05740ab806a09bc04680bd017e202c1978de2811b202c722408b826e04ec64d405782ea099a01ac0c30cba164433c855b006a1a2c96e817f25964e3405680dd08ca011415680ab0bee30f49a887b30d0a49e2022c14d03e24d0201ac8170186015c0228231018651ec32e84b7299e1b54226808b041651d4a3892c31caa013c3cd80b5029a00d4238808d09fd03de4058d44808b205c061804500af113402b4045902e011413940c38cf205ac96680dd015a0dfc1f683948117205c06181d30b2203dc045806980d2042c312883c818703dc2c881d300d21d643b3883d0e1a030c5f340f783a619e40b5944d01b903d6083812c81e70274312812501de02e411f93dd03cd00be31f802e81e3096c0f140ed8c8635ba00ac5b70029038e2098c3081c3095c1cb408583660212039c35f00e501661af805880f70d7c03d40318a0200c206fc0cb02f903760d980f6806b1fac01a40dba912144c25340d78f0e4142063c17b03ad031672a92c309720532061d2c31caa05340388624816f062407940b186920f2c18140af99ee097c62f40ab844a02ac04f40978f4634ea045c9ab18562054627408586be022a039c051011601cc1bf8073010a027c129817f04d1021604f825904e101ce12b808504c2095c33c8b0700e600c4678408b80b20144045809706fe23ec04f8ce70157202c6218345183d027e4058bde812f022c21d847b011612ac02880590b2206ac045808502e6171433c88fb0a510216042828a8117205c138809701ed016602c92c1011502664058d0e8117022c02c8185291203dc112408b80b2022c28092c10345022e04592c100b1022e04c8059001e022c12b948906fd022e02c800f0132027c966948919ce0dfc0ed80a7011618f41cb887110ca02ac05c80dd26761122055c6530ce6071c1ba871f000a044c01f80c50ecd022e673800f29124b34332837f03b60294258808b08921d3c43192990c06029e40584ac814b2044176409f80b2003ca44828e8133016402880988123024418f4099852a52241454059902e07f440b8099012e003c33c805905fa05aa02cc00f013e094c02c409f8cf2027c052820102d5029671a80bd0cca202c722835d0b9a219448c84b119321a1a04fc00f0cf251c40b54099902e0144139409798fa0d0a045c04304f5020e31d863d18b900be24a802f0ac501f62a081fe80f701f4960807a80fb020c03e8bff10223694042d48901ed020e03e88171b3d01f603e808280e701cc14e4083810631f440b83348107205c60180311b6901f603e80f7016d01f6a44809680f7205c0e740778f461e9c6ec4051902e0144030846925b6120a03ac77f190d01864058de280a3205c02880610b5a01b6405810927323512032c5c31c5901860288ed30409017e3d38b8880b319e40b5947104dd014640b8051088e1a2c02bd48701ee09c2028c6790d0205aa022c1090cee189c6ea8405030e06340718051013e0292021c0dd0e764ae44a9403f8eaa13dc1fe809500ba128c7564033a396042433b8dd5030e0634066941d023a4aba013c34908b240c4299401f8cd61f9422f82dd085e207c431929912b6230478f8943068e0d341a5816d077a1e7c40187470e8a0c84070401b8cd6118c3dd8802801300540044017800e05aa00ac01506520b7a00ac4c509a2134c86c4009a1ae4372003c00700360022005c01521463c32004c07500124ec4003800928be005c0d9800b093a1a2c00f8da31bae37f46448df319c20fe474f83cf0baa04e40b8866b1b41007e00384bf093a005c0d98f9f28be059420a803f002e06cc003849d0d16517c013801f196a4b3c01984310366)))) (q (q (ReplayFast.packedGroup 6 0xc06a815282ab005c0568007002e0fb40aa415d813e056e402809c80af015c09541598d564e420aac0c3100a00c20a9c40719ad003e0078cb482a3003c7684007801e001a012c00f0049039600780e48293003c8004147801e40ea0a2c00f1d29050e0078aec826b003c5c2412d801e2dba095c00f1b9904a60078e74823f003c65e411d801e2e9208bc00f1c1904460078e22821f003c712410d801e2eaa085c00f1a0d041e0078c3e8207003c70c4101801e39fa07fc00f1d0103f60078e8681f7003c59e40f7801e393207ac00f1c5d03ce0078c1081c3003c6f940df801e37ea06ec00f1bf9035e0078c4c819b003c5e340c9801e312a063c00f16cd03160078d988187003c6af40bd801e31da05bc00f197d02d60078ca8815f003c64440ab801e2caa053c00f18dd02960078b10813f003c688409d801e344a04cc00f1ced02560078e8a8127003c6e74091801e366a047c00f1ccd02360078b9a810b532c0a980b70bda03240c9809103f501a62ef935280cf20346604043816604647ef403d8016095412d8c5c805f2e4c005c00f0016393401e802f1c92179c614808d193e093c00d8cf4801739440178e49007a006c67a84630015006e2d38dd48017003c6a18e4d007a00bc72485df1c86002c718808d193e190c2f38c29027239442db866b053e3814033801b10c624ec3a78de11b020d441ee8043121e38ec3bc8dac8037003c7268067007a00bc72485e71852177c721800b1c62023464f81391ca219b494c895b128603bc00d8eb31b5a124471d864d097a13dc9719479019a12ec3998037041d006e3bc82bd00360d441ee8743121e284ca2d87670eca13f428b4067801e393401e802f1c92177c721808d193e190c2f38c290272394447988fd253221b44a1821b01de02e408f8093001e393401e802f1c92177c005808d193e0704033402f801e002c7268591005e33d43388084805f01a47288e3b001e39340178c29011e098ca0f8c9e811f003c0178c291c9a21c447a8951007a16dc0058e311c8602342a484930c7e075464f408787aa08a2033c00f1c76393401e85df001612a47188e430926019c3e68d8080cf003c726803d0bbe002c71d84a9001e393401e85df0bce002c7188e430926084c6148139011e019c06f808719e9023e0b282bd0f3245d2043c00f1c9a179c61485b7010e39443358463053e38140ce83511a864adc1ee84110779021e007828d1c9a179c61485b7010e31843798768810f39443358463053e38143d587ad010100f600786911c99002e0078e4d011e192c72180991c92025467a90a9007a021c7028e510e86002c6144095801e023c04c8e491c9a19bc30d94331b72192c721808d193e117c0178c290272093c04a4099801e0ea47264095801e39343258e430c6a19a40b985bf1aca25043e08da0811f003c0d78e4c811b003ca0f8e4c805f003c72680691c761ef40174069801e4e94726402f9c6216440348db91ca2003c726866f2412390c249863f0b7a152423187a30fca19a41048ab90b2a24044828909105623d446188df10ee258406b85630ac213cc27a88031bc21dec3c187cf0e861d1ca5e81cd09b21a3c3bb8c9f005e03bc09a80c71339021e0078e4d0ce2164404340378fd61fb401b408b8a6e2c3a00bc00f002d021e3de8085811e1a3a041c055024901f603e8cdf0efe338a03ec78106cd005633685e71b550026004801500fa0b7c264927080fb1354935407b801e20347334077881e1212039c2332379018e409806280db01b4402880d1a8501b66b188131a8901960078bb880c720346ff4061801e3daa02fc00f16f1016e3d1805e80b320147224033a83e01140194057801e346a022c00f100a2ee2019d41f001e0cec022803280a3003c5db4045a83e00e68ac8035801e2d4a019cb93290a003c5c84031801e3582016c13b026e32e2007c0310066003c147802d29120372019c00f22b2202c5ab4031801e0812016c26d001f00cc01680590062456401a8483007252240074035805a00c48ac8033008a522406e8034808b00b401891590066016433c818506fe003c96681db0c7a0974173813710c64a642ed83d5030605b4009828b01c2029c7df84f70ce6102c2068f0b014a1e640b293a10835004e2348012806300c40198059101634ca01cc033045500c601880ad005900d60078224806300b40188035001e52241ca4035806200b40d98829072a522402d92db089e011438e866300ca00d403680f30072202c96f4039901600e2022c02d072a00c4414806504a601b401ad2c31caa12f40a64031805a00cc0c2948901ba08940168033030a1a2c01a94b713620114018825303d20002022d2c3008a395201ac033013100c60198238805b205c33c816b006607f401686590fd23c2427b84bd025100b6019802d00b20182016c033006202f40fe867902d600d4405802d194201448e58c2109624b242eb808680a3202c650808d061a088c3048331075500b6019803103fa00b46108033006202f40fe867902d651eca3a80c525861c7c04692c9017201f201ac033006207f4342880b00a2472c01a4051806600c405e81fd0cf205aca67947b28ea03149618e550ef21c7c04692c9017204c42498dad0f921452018c00f184a00c471b4035815e094c6504033806601449d880510066) (q (ReplayFast.packedGroup 6 0x397a02fcce700be037a027c04f015e031c3458cdd011a02bc063868b01e62f54050877910ce23dc06880b511f633e4076828719f5031e04680af01421de443388f710c64a6407980d1016a03c447d80f5186a397c0c281390c8615943048603018d03d605780f110c64a640798ce701ee31a4a44802481e302bc0278863253203cc6078deb18d2259407b40e1a90a0232063cce701ed02be06380af01e20232066c0d1016a33fc72e817115f902be057808f009e034405a80c71a0239a46f58e5f0872339c1c180f6818f02bc047804f10c64a644028de919fe339c06640af811e219c42e808d0ce21a3c348864b0b6e02349c4816d01e6034405a85f9262e16a407b8001079e1e940ee81391cbd017e911808c809f023402f9223009d023e04680f3018d013e027808e80bf02341af80f301a2059402f808f0fde1e643c09154811f02bc046835f01e60344047805f02ca25943cc891d22a9023e057846525b6023432580d1016a219c42e8863253203cc619813707aa023c33893891d221a32047ce6919fe03cc619808d0e52023a057c0e101ee0d2406880b508620d7c43388ab011a03cc1e581eb01ea017c0578e5c81eb038407b808d10ce22ac42e8863116603cc06880b50c9603d40128137065a0c943bc80a1226a398207ad4891c12488c67f8e8d1cc1038607b8867115603cc06880b5100a1e041968c34811b038404640f3a96202b41f180f501be03cc06740f5a97252c2079c4690ce207bc348404f900a013a078d223009d0346a0f80d100f603d421f80351f7e52ba070c007296901ee40680e11cd201ec3278cef009d03863f780e0819b31a407b40c7a74a009204dc09b0f761f3c8c0409ba2fe1f0c8c4408fa4463982042cdbf1c6206245ce405f826249f409f404f80be38cc0708e63010a30d402780b500be38cc03f809b018e340404780cd0c62382472c40cd819a37ac04d808f018e34042e4886710ba03c4192816d0dfa03da066c09b011e193c215844711f61fec72f87790c86333c6be409b826e04e404d40c7902609940b38e69026e026e72f88fb1bd5017e02780b51cc6021461a85c900fe023c04d8deb026e10c41ea805f1a0205cc84884171d1e0fec42d8e69115202be76780a080bf021461a809b1bd60f5402780b5026e398c2e4807f011e1a2c9c4805f1cd1026e03f8ce701bd01fe042808f019e50f403f8690810b021405780cf013502be047902d0d1611a405a8e6928d238246c587c5257e396472f949d1bd5026ea5b80de810b023c04294851cd102164098e32809f023c02780cf205a19c4719937301c1013e06f804f1c6610fc7df8d50809f0384731808f089a0504680804f015e30d2027c08f089a05040678d510ca200cc07d92ab010a0f9404d92c31caa013c6f58e5f032605341e9878705560b5c8f440af9dd60992042c0850065003e00780cd01e604f4083400f801e031c05740b581fe32aca4280b481ff201465640fba7ce00ca07bc11701ee521470740f7900a3842072c213027e359c6f440df8f6600040e187a30f4e384206dc1550089036602880b6814b014404e4065821e01464028034808b011401a83f700ca2014028844101b5017e0b68e8e80070454001403981fe040a01ac03901ee00e401a80c9015a0fb40614039806a036400380a5000e00e201ac03500be036600383f680bf03dc01ac03500be027c2d6805081773fc4196405f806a1104003935701f500d60d98231002e036406f8035017605fc0a94035806a0194335813500be03940a74035a7620194231866b036623ec0868135025a05c4301887310ea22dc4b180e50baa0f3c19f8803006a1d0c18e83e71e0e17f492440df80a2036610480070222116c0b8819d01be0d241e4819b049e02b408f81d325ba04ac20880950cd6067c1d188b5117211fc43a80c504860364306848901de0b2408d419f8cd604ac088817108b61e9475088b9116e21d44b08243064e200a0cdc0070222066c0cec007291a030a00bc01707ed066e06f90850129066603e824f0f02065e3c38cb6827744fc0de90b4805b04dc09d802d100a32da008c165002246e20c4c4670311065632780068323201406b418f900a342a0c6c7bb0001062e2358189a98a1212030c06101bd061e32684f7076503de07b880d012906162ea8e5e82fb38ec4028e3c82f72cb44028b2e823b491c070c8131a950346402808e80bb12ec02e4091900a0242063c13901c102ae06380ab0b5a05aa063c0ab008a0142055c00707ee001c0bd80a502fa017c0c280ab026e10c42209489023a191c068849d0caa031c3fd80bf0ef2088443388ab065a04d406dcfbf006903460038185015605f402f817b014a04dc0b284b1000e029408685d52912047404685fd01b603420c2c007205a0fda0bec17d030316b400b417d8d020fda0bdc17d0bce05ea0bec69102f720a48e583f681ab04ec06a4179a32e06dc8a9417782ee471c36391c282ef1b2c36491f4812f07a43d3809682eb4984931850b222105be30d93fc82d30f548484167827209920afc01b0d2102f605e8c79100a31ea05ed485017903fe3d280fe82a701140288153276204b20a9c05f006a054c063902d01f604d41e5820900ca03943f2802702e202b41f680a482a701149d5805081ab0f241a487891b19000e22184231692) (ReplayFast.packedGroup 6 0xd401c90e101f6439201cc04f01fe49ea01ad27321b603dc937403192a20032013c1330019007e0d7800c802f507c006400f88760e3a006c00d002e003ca468050801f003408680a500ca005c01a8061003e029c05d800f0321007e0068017001e003400b8045015a0f1401a92cd0132191406781d300ae0184219810d014a0824032801f0fc606441f9817100621da438f853d024614ac04480910296009c06a80388063005c02280ad003e0b3c9ed401f801a00d43f18045021a033c3b287670e3e005c05280650412051c06d819102e20144a46806108660d2405d80a7259a4b740e98099082202b402b8645059e0b2c091860d01de024416e90311ffa21c44a7899d01ba1fca007d15900a1003600b8ce7002e119496e94b7001a003c0c880a7021a093c0ad400f808a005ca5b800d0322119496e80a700c2062c08681ad10c64a6400788050125003e00680cf002e01140c580570162031423292dd014e04340a2806101ea0264a5b8191035a21b44ac88671156218c09b8649085e19cc05e801f01ba0f541bb902900621c7c17d83e10eca3fd401f800e803f19cc94c8045019e250c258805c801b005c022846525ba029c03080b1019e031421794b7021a062c02b8145013e050c04a80c900d2093c0f2800d003e04a2006c673014e0434067809f0192093c3358045001a218c94c84b1047e017604780ef0226516c210803e801b12f427b8673021a033c04f824f026e24ec10c8f490c6a02e4080800d0a5e0ff402e401f803e0f840614061819e018205ec10d019e0572058c241002d011e9438047017902be078817c814320141098015016202bc07384691fb6215405082e52666235a073c805016202bc012843916822e240798bae815f009402280150c8e039c5a0824f244605840d581730b9208d40b0817317122df405787b3079e46b41f38b5681cf50fc02240b1808a02b41f486910bce17b40b08b8916fa02c45d74015975200545ba80e7171a040c5938107167601144028ba711f644245d08b6319ce10d45c180f32582009200ac01501ce2e3200ac015004a045c0838b3b175242140854117820e2cec0228015004a093ca0f8b2682172e0c402846525b62e9a00ac045002a2e842f68ba9100a51245d34015802a52dc5c14015802a2e9c4028ba8802b011400a803302c202c459341079752039c5c6868b0215039e4068ba8817b013409240a1814205845b580450cda20149b98b68814302f45af80a116b652345a140bd901a2daa050c0a1160200cc05e8045286a02b45b283e301622d72050c0a1020e2da2050c04501422dac08b80bd0ab6306493e94d3015a039c4898690822f10c4034880516661a2c5b440bf974e2cb405f8b688223179c2f687b3015e4ccc3cc9136821b06040224103a83e011207cd0bf217206d485940d9a18603ec86340b5a18202d48f140d1a3c6478428590f2816b03fc8f0408781fe47c2034c24f02e619a42e48069026e0f5405a808707f6216c3dd9024816f065c64540679026019a03fc17501a201fa054c10d2189028e6738023019a0212020c8130205008e05b864d0c96045c08a8ce7262e044401280d9019a0d442d285a70082028c1df8be101f210142088023024a048c05c80b31e6a243c14087790151008e2088405022a009409382c727de4bf476f877900463bec09082f9017202a6188871f007a02a400583bb01e201ec081c80d1d0502a674b8813020500f601e8813100a32841278cf68083045c08883dd023a01ac05480410236048208ec3dd022e048c08dc53d0655045e34880b6822b1c544c48124822352e405b40d98ca202de67380cd02d5029e0a880d9014e3efc22080b7100a047a007c799001e05940a4916e821f0e1c34940c58122031206ec0dd0f020252086d1f9009e47b2034c24f00d1042e4028ba6820f20145b540fd967e20145a040d7831e3424a42810a813b10e421b80bc812703f404e8093214a035a081c805194101de203807680a30144018404f899e013a07fc4c9009d03ee263804e81ef135402740f5840e0f62079c24f070502ae0af80aa800f4dcc003401f840e007a078c80d102639e2072c80d1026374205dc24f026e116c0b880bb0bfe0dba05dc3d50176060c3df816281c70bec362831b0682227c44e8935123e0a4204cc8050131022e04584c081c305e486440df81be3282004c00909de013a06fc1391c8903462868be2819f001c02240cd832a193c02240c78dae4c8205ac5c9082d02be02d8160811f038c2fe879902ca0524007917c810b0214046cbbb101a2e4a042c80510262e5203fc175221a1424887407b8926013a02fc59d0c12166a027c04f01c20472027c04f019e16b402f804f00fe013c067868b28a1017e02f804f0156033a02fc04f019e11a433a93970b4e1a42027c08d00be382402f868b009e034405a80851cae207c03d408580be013c06880b50a4202147ed88a2810b16b402f407b9fb6362202fc08d290a017a034c13702d1017e047804f01a202d402f81ad1276191c72b8f491cba0f5409b8c8f011a01ec042845f00d24244730405f80be013c04680f301a202d44a880e480bf03cc0638c35018e038402f804f01a202d40578e68818f0384079949b191e0384046805f19ce03dc634887310ba1a4405685b7078a201406640af8ee6))) (q (ReplayFast.packedGroup 6 0x441fa802526660b948aa8007049e028459f8bad16f63f6c1a480bf06b5001e03080a500a2013c0034009814a0212003c00102f5001605280010109000e00080a516a900060008061000a048c77d80390006049400780930e1a01b2001c001008644ca000c005007e0034000820b009e009c09281230166034c038808b005100060918efb024604940848039001e0034062812300e200e4012803f0a7a48e4084808f0012001c37a839100061c2c092800b003200f405a82c50002020c06082c328321552001c03f0006003437a80f1107e14f436687648007000c1b4400b807200c408a4009801a02440194001801a00fc00480310bf2024407180b3013203ac025802b0092009405c80d5019a02c400285a70b4a005477d87650d9a1d04956913328661c4401e806901c200040bb802d0762200449e80df25da039413f831d237d00260918005809a0014009806c800b00fc0068043006217e404880e30006011c00580b1017a0024002801300320b3c16682c700fe006c08c803d23c6448c8e991c123c2473405591e6801700140018013008600fc00c875d0016024404a80e3018e02c404c8009002e0b3c00d8a13007a046406840178006010c36688be8017010c02d4005802600340874003802600343b48003003a0092001c7670026010c01f800d000600c42fc809101c6001c010853d048e00f2001c00b0ed21d9c36a871f000a004c021803f00d64abc3ac86f90a7a005c2d08095006e006c3cc803b0176008c956812108e20c24065800280171da43b38043007e002c03592af012a031c067400b8016003402180550ecd002e3b4871f000a1d9c021803f0016005e3f480cd0075002e01f83c100861d9c0448017255e168404a86f90ed2004c2db801900f200d41aa8081001600bc2c98040805f019c1a9802e8083004c0208059005d00d615e803500c60e140204013808600fc00680ad006217e404880970186001c012898900a6523416783f502ca0f042d3801300ae0634067405780fa015c0da917522f203ec8bf4057a36e46bc07d91b080a700fc006804300a5015629e80f0809b03340068043017200ca021c4e3007d008600685a70065007e0228b2101422e1a00cc0a5078a02b4006810f07ae0064402802e80330f541e783d71c0e378c00c809100a2029c051401987ae1f4c7258019120223d40188e4501da005c650401987ae0f3c3ef87c71c96381c00c801f02e6071467b401f80be392a00cce4b02da016c04f8e45192e19a467b90a91729005606e80f880170274216800a801f02b403b8015003e013c021805d007e0034059800f087610f415d80e9266e03ac00c804d009635c40308093003e01743cc804f001a0094032803f001a009429e832b00423deca14806e801f005400f804f0086017401f800d004a018404980b300aa03a40758049009a012c24284652706015c29e82850d4a4ab419580210f62003c032806f800201ec8c8919301fe42da034d149216203fc8a5406580fa032409d40578a7a1d9202ac01f009e5184714810500aa1214232801f009e187c30c803f00c2046c01f80b1004e00341f38011025e169c0d54015803e013c0378afb28d203a40c4870125d23dec15b4009801202bc02d8095012e015c01f80ad1ef60b3ca148064801302bc006802500b6025c04a805701ce0f9c0ec816507ea002418b8015007e01a41c8807301fe452c0de913c80e745240de913a80d300340b290b5216216b403e4009815e016c04a8317012e015c00485a5015a0196057800d004a0f9c1fa816503b2026a02dc00d006700c40194057801a005401f8053823603c201ac0b70f0201d2019c5f9007d007639b810e801b00fc05480a5010a00cc02b806502ae02a41c89307014a058400e8069296e456405683e9136203f402d800d02b24ccc039403380ca015c0d9803901ae029407780d9296e456401a401d81de0194054803300ae06cc06d8087128e055c01c808700c2007400a80530eba02c429f40ef814a07dc05680d9810a02a602b806501de015c03280c506d1025e02780b8810f02a404380d880fb01f40cc824f190e1dfc6454035812e1ecc01a4087815203dc04340f18246048403584ca81df01ac34b92af0ecd039e05680ae81c7013c028403b80d600ec95740dd81ba44e40e4918c81bb06dc0de914481b700e406bc02500d2019411b40d580ba011438a40ab8a12038a03dc03f036600c42fc80b9009e035403d8c95015605c462f407b807e06cc01885f90122035404c81150122026405580db07320e840b880d71a0a04e403d915f22d60e3490740db9c3a33b470b813901b90356018803f036617e40488099022a02e402780cd0f4a02ac06d80d5100a386a06ac139100a035470a80dd849e01ec8a440db8f4a201464940d599d62014676408b811612ec29185510bf1033e8fa91fd01f64812064c1c9036a42ea045c0710115031634b815702450036088800c81870a2400640bda76e0032008c011001902ee0c3800c817333bc00640b182de0032053c3a900190296a42800c813f1e740064099979e003204ad2230019024e9b9800c812319b4006408f8bbe0032034c5ed001901962f3800c80c319bc006405d8c96003202bc5f100190146347800c809f194400640458c9a003201fc691001900e69d2800c806b) (q (ReplayFast.packedGroup 1 0x7a001c00100063dec0044007800202940018005170e3dec046400580c200040528003001a0e4c00280ad07ce0f1402880270162187c027805d008a) (ReplayFast.packedGroup 0 0x8005000e000c004881316fd00260308001000a000c0528051009e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38084 : (runProg 6 (evenMask 217) (s38084,get4 s38084 0) p38084).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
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
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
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
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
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
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h8 h20 h60 h64 h80 h88 h99 h103 h104 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s38084 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 Z3216 64),(R Z6466 u88 88),(R u1 Z3 1)⟩,⟨(R Z616 u80 80),(R Z4190 u20 20),(R Z7468 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1481 29),Z4967,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2298 45),Z5653,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R Z165 u20 20),Z3491,Z6646,(R Z165 u20 20)⟩,⟨Z920,Z4447,Z7830,Z920⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5114 u127 127),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2453,(R Z5846 u127 127),Z2453,Z2453⟩⟩,⟨⟨Z331,Z3718,(R Z6951 u104 104),Z331⟩,⟨Z1116,(R Z4736 u8 8),Z1116,Z1116⟩,⟨Z1924,(R Z5276 u127 127),Z1924,Z1924⟩,⟨(R u113 (R u99 Z2617 99) 113),Z6102,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨Z534,(R Z3998 u8 8),Z7281,Z534⟩,⟨Z1349,(R Z4839 u8 8),Z1349,Z1349⟩,⟨Z2180,Z5462,Z2180,Z2180⟩,⟨(R u60 Z2959 60),Z6280,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3321,(R Z6503 u104 104),(R u65 Z26 65)⟩,⟨Z696,Z4246,(R Z7542 u104 104),Z696⟩,⟨(R u93 Z1498 93),Z5002,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2318 109),(R Z5697 u127 127),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z187,Z3547,Z6683,Z187⟩,⟨(R Z959 u20 20),Z4507,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1749,(R Z5147 u127 127),Z1749,Z1749⟩,⟨(R u113 Z2506 113),(R Z5984 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z3767,(R (R Z7070 u80 80) u88 88),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1158,(R Z4756 u8 8),Z1158,Z1158⟩,⟨Z1967,(R Z5328 u20 20),Z1967,Z1967⟩,⟨Z2753,Z6148,Z2753,Z2753⟩⟩,⟨⟨Z556,Z4054,Z7321,Z556⟩,⟨Z1380,(R Z4869 u8 8),Z1380,Z1380⟩,⟨(R u99 Z2217 99),Z5512,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u60 Z3000 60),(R Z6321 u80 80),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3373,Z6542,(R u65 Z62 65)⟩,⟨Z749,(R (R Z4310 u20 20) u127 127),Z7625,Z749⟩,⟨(R u93 Z1530 93),Z5040,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2335 45),Z5733,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z268 u8 8),Z3589,(R Z6782 u80 80),(R Z268 u8 8)⟩,⟨Z1019,(R Z4551 u127 127),Z1019,Z1019⟩,⟨(R u99 (R Z1815 u97 97) 99),(R Z5192 u127 127),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u49 Z2527 49),Z6016,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z483,Z3823,(R Z7188 u80 80),Z483⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R Z4783 u8 8) u127 127),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z2041,(R Z5368 u20 20),Z2041,Z2041⟩,⟨Z2785,Z6190,Z2785,Z2785⟩⟩,⟨⟨Z572,Z4099,(R Z7400 u80 80),Z572⟩,⟨Z1411,Z4910,Z1411,Z1411⟩,⟨Z2247,(R Z5550 u127 127),Z2247,Z2247⟩,⟨(R u60 Z3056 60),Z6362,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3439,(R Z6610 u104 104),(R u1 Z100 1)⟩,⟨Z796,Z4370,Z7692,Z796⟩,⟨(R u29 Z1568 29),(R Z5073 u20 20),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2383 45),Z5777,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z293,Z3671,(R Z6861 u104 104),Z293⟩,⟨(R u93 Z1070 93),(R Z4670 u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u99 Z1852 99),Z5242,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2575,(R Z6055 u88 88),Z2575,Z2575⟩⟩,⟨⟨Z506,Z3883,Z7224,Z506⟩,⟨Z1309,(R Z4803 u8 8),Z1309,Z1309⟩,⟨Z2157,(R (R Z5411 u20 20) u127 127),Z2157,Z2157⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z6242,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z590,Z4143,(R Z7434 u80 80),Z590⟩,⟨Z1444,(R Z4937 u20 20),Z1444,Z1444⟩,⟨Z2270,Z5606,Z2270,Z2270⟩,⟨(R u60 Z3072 60),Z6424,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u64 Z3268 64),(R Z6474 u88 88),(R u1 Z9 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4202,(R Z7481 u80 80),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1486 93),(R Z4978 u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2302 45),Z5663,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z173,Z3498,Z6658,Z173⟩,⟨Z925,(R Z4466 u127 127),Z7849,Z925⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5122,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z5862 u127 127),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨(R u103 Z335 103),Z3724,(R Z6971 u88 88),(R u103 Z335 103)⟩,⟨Z1131,(R Z4741 u8 8),Z1131,Z1131⟩,⟨Z1936,Z5296,Z1936,Z1936⟩,⟨(R u120 Z2661 120),Z6114,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z541,(R Z4013 u8 8),Z7290,Z541⟩,⟨Z1355,(R (R Z4848 u8 8) u127 127),Z1355,Z1355⟩,⟨Z2185,Z5471,Z2185,Z2185⟩,⟨Z2965,(R Z6294 u80 80),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3328,Z6510,(R (R u65 Z34 65) u97 97)⟩,⟨(R Z719 u80 80),(R Z4254 u20 20),Z7558,(R Z719 u80 80)⟩,⟨(R u29 Z1502 29),Z5010,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2322 109),Z5708,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z191,Z3564,Z6694,Z191⟩,⟨Z969,Z4518,Z969,Z969⟩,⟨(R Z1760 u97 97),Z5152,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2511 113),Z5990,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3793,(R Z7087 u104 104),(R u65 Z434 65)⟩,⟨Z1186,(R Z4761 u8 8),Z1186,Z1186⟩,⟨(R Z1971 u104 104),(R Z5335 u20 20),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2760 u56 56),Z6156,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z560,Z4066,(R Z7340 u88 88),Z560⟩,⟨Z1384,(R (R Z4875 u8 8) u127 127),Z1384,Z1384⟩,⟨Z2225,Z5521,Z2225,Z2225⟩,⟨Z3018,(R Z6330 u80 80),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3385,Z6550,(R u65 Z66 65)⟩,⟨(R Z773 u80 80),Z4322,(R Z7636 u88 88),(R Z773 u80 80)⟩,⟨(R u93 Z1534 93),(R Z5046 u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2339 45),Z5741,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z275,Z3596,(R Z6789 u80 80),Z275⟩,⟨Z1029,(R Z4586 u127 127),Z1029,Z1029⟩,⟨Z1831,(R Z5198 u20 20),Z1831,Z1831⟩,⟨(R u49 Z2531 49),Z6024,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z491,Z3861,(R Z7192 u80 80),Z491⟩,⟨(R u29 Z1255 29),(R (R Z4788 u8 8) u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2084 45),(R Z5375 u20 20),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2808 u39 39) u56 56),Z6206,(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨Z576,Z4115,(R Z7409 u80 80),Z576⟩,⟨Z1416,Z4919,Z1416,Z1416⟩,⟨(R u60 Z2252 60),Z5567,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3060 60),Z6378,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3455,(R Z6618 u104 104),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4402,Z7730,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1582 93),(R Z5078 u20 20),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2395 45),(R Z5788 u127 127),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z297,Z3677,Z6876,Z297⟩,⟨(R u93 Z1083 93),Z4687,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1859,Z5253,Z1859,Z1859⟩,⟨(R u49 Z2586 49),Z6062,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z510,(R Z3974 u8 8),(R Z7235 u88 88),Z510⟩,⟨Z1322,(R Z4811 u8 8),Z1322,Z1322⟩,⟨Z2161,(R Z5430 u127 127),Z2161,Z2161⟩,⟨(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),Z6252,(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z595,Z4151,(R Z7441 u80 80),Z595⟩,⟨Z1451,(R Z4942 u20 20),Z1451,Z1451⟩,⟨Z2277,Z5615,Z2277,Z2277⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6432,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u64 (R u60 Z3276 60) 64),(R Z6484 u88 88),(R u1 Z15 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4211,Z7498,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1490 93),Z4986,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2307 45),(R Z5671 u127 127),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z178,Z3505,Z6666,Z178⟩,⟨Z931,Z4474,Z931,Z931⟩,⟨Z1712,Z5133,Z1712,Z1712⟩,⟨(R (R (R Z2486 u80 80) u104 104) u128 128),Z5958,(R (R (R Z2486 u80 80) u104 104) u128 128),(R (R (R Z2486 u80 80) u104 104) u128 128)⟩⟩,⟨⟨(R u103 Z344 103),Z3739,Z6987,(R u103 Z344 103)⟩,⟨(R Z1143 u88 88),(R Z4746 u8 8),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1945,Z5305,Z1945,Z1945⟩,⟨Z2681,Z6130,Z2681,Z2681⟩⟩,⟨⟨Z545,(R Z4031 u8 8),(R Z7297 u80 80),Z545⟩,⟨Z1359,(R Z4854 u8 8),Z1359,Z1359⟩,⟨Z2189,Z5479,Z2189,Z2189⟩,⟨Z2990,(R (R Z6302 u80 80) u88 88),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3341,Z6518,(R u1 Z38 1)⟩,⟨Z724,(R Z4270 u20 20),(R Z7571 u88 88),Z724⟩,⟨(R u29 Z1506 29),Z5016,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2326 109),Z5715,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3570,(R Z6749 u80 80),(R u1 Z195 1)⟩,⟨Z981,Z4530,Z981,Z981⟩,⟨(R u103 (R u99 Z1796 99) 103),Z5160,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u113 Z2517 113),Z6001,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z459,Z3800,(R Z7116 u88 88),Z459⟩,⟨Z1193,(R (R Z4768 u8 8) u20 20),Z1193,Z1193⟩,⟨Z1975,(R Z5347 u20 20),Z1975,Z1975⟩,⟨(R u120 Z2771 120),Z6164,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z564,Z4078,(R Z7374 u104 104),Z564⟩,⟨Z1394,(R Z4889 u8 8),Z1394,Z1394⟩,⟨(R u99 Z2233 99),Z5530,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6337 u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3417,Z6558,(R u65 Z70 65)⟩,⟨Z780,Z4343,(R (R Z7664 u88 88) u104 104),Z780⟩,⟨(R u29 Z1554 29),Z5058,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2359 109),(R Z5752 u127 127),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z282,Z3620,Z6803,Z282⟩,⟨(R Z1036 u88 88),Z4615,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1835,Z5217,Z1835,Z1835⟩,⟨(R u113 Z2551 113),Z6038,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z497,Z3875,(R Z7197 u80 80),Z497⟩,⟨(R u93 Z1281 93),(R (R Z4793 u8 8) u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2116 109),(R (R Z5381 u20 20) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 (R u103 Z2816 103) 120),Z6216,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨Z580,Z4123,(R Z7421 u80 80),Z580⟩,⟨Z1425,Z4925,Z1425,Z1425⟩,⟨(R u60 Z2256 60),(R Z5586 u127 127),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u64 (R u60 Z3064 60) 64),Z6394,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3462,Z6630,(R u99 (R u65 Z127 65) 99)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4422,Z7748,(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1604 u127 127),(R (R Z5087 u20 20) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 Z2412 109),Z5802,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z314,Z3706,Z6914,Z314⟩,⟨Z1098,Z4703,Z1098,Z1098⟩,⟨Z1871,Z5259,Z1871,Z1871⟩,⟨(R u113 Z2602 113),Z6080,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z518,(R Z3982 u8 8),Z7246,Z518⟩,⟨Z1329,(R Z4826 u8 8),Z1329,Z1329⟩,⟨Z2170,Z5436,Z2170,Z2170⟩,⟨(R u113 Z2927 113),(R Z6262 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z605,Z4166,(R Z7447 u80 80),Z605⟩,⟨(R Z1462 u124 124),(R (R Z4951 u20 20) u127 127),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2286,(R Z5624 u127 127),Z2286,Z2286⟩,⟨(R u64 Z3169 64),Z6442,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3317,(R Z6488 u88 88),(R u65 Z21 65)⟩,⟨Z692,Z4227,(R Z7523 u104 104),Z692⟩,⟨(R u93 Z1494 93),Z4992,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2314 109),Z5688,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z183,Z3531,Z6678,Z183⟩,⟨Z936,Z4493,Z936,Z936⟩,⟨Z1734,Z5139,Z1734,Z1734⟩,⟨(R u49 Z2495 49),Z5974,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z380,Z3759,(R Z7038 u80 80),Z380⟩,⟨Z1148,(R (R Z4752 u8 8) u20 20),Z1148,Z1148⟩,⟨Z1949,(R Z5314 u20 20),Z1949,Z1949⟩,⟨(R u113 Z2713 113),(R Z6140 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z550,(R (R Z4046 u8 8) u127 127),(R Z7305 u80 80),Z550⟩,⟨Z1370,(R Z4861 u8 8),Z1370,Z1370⟩,⟨Z2212,Z5501,Z2212,Z2212⟩,⟨(R Z2995 u124 124),(R Z6310 u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3355,Z6528,(R u1 Z42 1)⟩,⟨Z745,(R Z4290 u20 20),Z7586,Z745⟩,⟨(R u29 Z1510 29),Z5027,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2331 45),Z5720,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z247,Z3578,(R Z6767 u88 88),Z247⟩,⟨Z986,Z4545,Z986,Z986⟩,⟨(R u99 Z1800 99),(R Z5177 u127 127),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u49 Z2523 49),Z6008,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z472,Z3816,(R Z7176 u88 88),Z472⟩,⟨(R Z1198 u88 88),(R Z4774 u8 8),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 (R u99 Z2020 99) 103),(R Z5358 u20 20),(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨(R u120 Z2775 120),Z6182,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z568,Z4087,Z7390,Z568⟩,⟨Z1407,(R (R Z4897 u8 8) u127 127),Z1407,Z1407⟩,⟨Z2243,Z5540,Z2243,Z2243⟩,⟨(R Z3051 u127 127),(R Z6344 u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3432,(R Z6602 u104 104),(R u1 Z89 1)⟩,⟨Z787,Z4362,(R Z7680 u88 88),Z787⟩,⟨(R u29 Z1564 29),Z5067,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2363 109),(R Z5760 u127 127),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z287,Z3637,Z6842,Z287⟩,⟨(R Z1040 u88 88),Z4654,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1842 u35 35),Z5230,(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨(R u113 Z2555 113),Z6046,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z501,Z3879,(R Z7207 u104 104),Z501⟩,⟨(R u93 Z1293 93),(R Z4799 u8 8),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2138,(R (R Z5389 u20 20) u127 127),Z2138,Z2138⟩,⟨(R u120 (R u103 Z2823 103) 120),(R Z6234 u80 80),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨Z584,Z4134,(R (R Z7427 u80 80) u88 88),Z584⟩,⟨(R Z1434 u20 20),Z4931,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2260,(R Z5597 u127 127),Z2260,Z2260⟩,⟨(R u60 Z3068 60),Z6412,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨Z141,Z3470,Z6636,Z141⟩,⟨Z901,Z4434,(R Z7801 u104 104),Z901⟩,⟨(R u64 Z1625 64),Z5100,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2435,(R Z5816 u127 127),Z2435,Z2435⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3712,(R Z6939 u80 80),(R (R Z325 u8 8) u39 39)⟩,⟨Z1107,(R Z4731 u127 127),Z1107,Z1107⟩,⟨(R u109 Z1905 109),Z5270,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6090,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨Z529,(R (R Z3987 u8 8) u20 20),(R Z7269 u104 104),Z529⟩,⟨Z1343,(R Z4833 u8 8),Z1343,Z1343⟩,⟨Z2176,Z5449,Z2176,Z2176⟩,⟨Z2946,Z6272,Z2946,Z2946⟩⟩,⟨⟨(R Z612 u80 80),Z4182,(R (R Z7462 u80 80) u104 104),(R Z612 u80 80)⟩,⟨(R u29 Z1472 29),Z4961,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2292 u124 124),(R Z5642 u127 127),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R Z3206 u128 128),(R Z6454 u88 88),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3237,(R Z6468 u88 88),(R u1 Z4 1)⟩,⟨(R Z617 u80 80),Z4194,(R Z7472 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1483 29),Z4968,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2299 45),Z5658,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3493,Z6648,(R (R Z166 u8 8) u20 20)⟩,⟨Z922,Z4450,Z7835,Z922⟩,⟨(R (R Z1655 u80 80) u128 128),Z5117,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u64 Z2454 64),(R Z5852 u127 127),(R u64 Z2454 64),(R u64 Z2454 64)⟩⟩,⟨⟨Z332,Z3719,Z6954,Z332⟩,⟨Z1117,(R Z4738 u8 8),Z1117,Z1117⟩,⟨Z1925,Z5280,Z1925,Z1925⟩,⟨Z2628,Z6106,Z2628,Z2628⟩⟩,⟨⟨Z536,(R Z4002 u8 8),Z7284,Z536⟩,⟨Z1351,(R Z4840 u8 8),Z1351,Z1351⟩,⟨Z2182,(R Z5463 u127 127),Z2182,Z2182⟩,⟨(R u60 Z2960 60),Z6284,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3323,(R Z6504 u104 104),(R u65 Z28 65)⟩,⟨Z714,Z4247,(R Z7543 u104 104),Z714⟩,⟨(R u93 Z1499 93),Z5005,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2319 109),Z5700,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z188,Z3550,Z6684,Z188⟩,⟨(R Z960 u20 20),(R Z4510 u127 127),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1755,Z5148,Z1755,Z1755⟩,⟨(R u113 Z2507 113),Z5986,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z3773,(R Z7071 u80 80),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1160,(R Z4757 u8 8),Z1160,Z1160⟩,⟨Z1968,(R Z5330 u20 20),Z1968,Z1968⟩,⟨Z2754,Z6150,Z2754,Z2754⟩⟩,⟨⟨Z557,Z4055,Z7329,Z557⟩,⟨Z1381,(R Z4870 u8 8),Z1381,Z1381⟩,⟨(R u99 Z2220 99),Z5516,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u60 Z3005 60),(R Z6323 u80 80),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3375,Z6544,(R u65 Z63 65)⟩,⟨Z750,Z4314,Z7630,Z750⟩,⟨(R u93 Z1531 93),(R Z5041 u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2336 45),Z5736,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z269 u8 8),Z3591,(R Z6783 u80 80),(R Z269 u8 8)⟩,⟨Z1023,Z4555,Z1023,Z1023⟩,⟨Z1818,(R Z5194 u20 20),Z1818,Z1818⟩,⟨(R u49 Z2528 49),Z6018,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z486,Z3825,(R Z7189 u80 80),Z486⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R Z4784 u8 8) u20 20),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),(R Z5371 u20 20),(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨Z2787,Z6191,Z2787,Z2787⟩⟩,⟨⟨Z573,Z4102,(R Z7401 u80 80),Z573⟩,⟨Z1412,Z4911,Z1412,Z1412⟩,⟨(R u60 Z2248 60),Z5554,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u64 (R u60 Z3057 60) 64),(R Z6370 u104 104),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3451,(R Z6614 u104 104),(R u1 Z102 1)⟩,⟨(R Z802 u8 8),Z4374,(R Z7707 u104 104),(R Z802 u8 8)⟩,⟨(R u29 Z1569 29),(R Z5074 u20 20),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2385 45),(R Z5778 u127 127),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z294,Z3672,Z6863,Z294⟩,⟨(R u93 Z1076 93),(R Z4671 u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u99 Z1853 99),Z5245,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u49 Z2576 49),(R Z6056 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z507,Z3885,(R Z7227 u88 88),Z507⟩,⟨Z1315,(R Z4804 u8 8),Z1315,Z1315⟩,⟨Z2158,(R (R Z5417 u20 20) u127 127),Z2158,Z2158⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R Z6246 u88 88),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨Z591,Z4146,(R (R Z7436 u80 80) u104 104),Z591⟩,⟨Z1445,(R Z4938 u20 20),Z1445,Z1445⟩,⟨Z2272,(R Z5607 u127 127),Z2272,Z2272⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6426,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u64 (R u60 Z3270 60) 64),(R Z6476 u88 88),(R u1 Z10 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4203,(R Z7484 u80 80),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1487 93),Z4979,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2303 45),Z5666,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z174,Z3500,Z6660,Z174⟩,⟨Z926,(R Z4467 u127 127),Z926,Z926⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5125,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z5868 u127 127),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨(R u103 Z336 103),Z3733,(R Z6979 u88 88),(R u103 Z336 103)⟩,⟨Z1138,(R Z4742 u8 8),Z1138,Z1138⟩,⟨Z1937,(R Z5297 u127 127),Z1937,Z1937⟩,⟨(R u120 Z2667 120),Z6118,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z542,(R Z4015 u8 8),(R Z7294 u80 80),Z542⟩,⟨Z1356,(R Z4849 u8 8),Z1356,Z1356⟩,⟨Z2186,(R Z5472 u127 127),Z2186,Z2186⟩,⟨Z2978,(R Z6295 u80 80),Z2978,Z2978⟩⟩⟩,⟨⟨⟨Z35,Z3333,Z6512,Z35⟩,⟨(R Z720 u80 80),(R Z4258 u20 20),Z7559,(R Z720 u80 80)⟩,⟨(R u29 Z1503 29),(R Z5011 u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2323 109),Z5710,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z192,Z3566,Z6696,Z192⟩,⟨Z970,Z4519,Z970,Z970⟩,⟨(R Z1761 u97 97),Z5155,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2512 113),Z5992,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3794,Z7092,(R u65 Z440 65)⟩,⟨Z1187,(R Z4763 u8 8),Z1187,Z1187⟩,⟨(R Z1972 u104 104),(R (R Z5339 u20 20) u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u120 Z2762 120),Z6158,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z561,Z4070,(R Z7341 u88 88),Z561⟩,⟨Z1385,(R Z4884 u8 8),Z1385,Z1385⟩,⟨(R u99 Z2229 99),Z5522,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3041,(R Z6331 u80 80),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3388,Z6552,(R u65 Z67 65)⟩,⟨(R Z774 u80 80),Z4327,(R Z7640 u88 88),(R Z774 u80 80)⟩,⟨(R u93 Z1535 93),Z5049,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2356 109),(R Z5742 u127 127),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z276,Z3613,(R Z6790 u80 80),Z276⟩,⟨Z1030,Z4595,Z1030,Z1030⟩,⟨Z1832,(R Z5203 u20 20),Z1832,Z1832⟩,⟨(R u49 Z2532 49),Z6030,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z492,Z3866,(R (R Z7194 u80 80) u104 104),Z492⟩,⟨(R u29 Z1260 29),(R (R Z4789 u8 8) u20 20),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2107,(R Z5376 u20 20),Z2107,Z2107⟩,⟨(R (R Z2810 u39 39) u56 56),Z6210,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z577,(R Z4118 u127 127),(R (R Z7411 u80 80) u88 88),Z577⟩,⟨(R u60 Z1417 60),(R Z4920 u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2253,(R Z5576 u127 127),Z2253,Z2253⟩,⟨(R u60 Z3061 60),Z6382,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3456,(R Z6620 u104 104),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4403,(R Z7741 u104 104),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1590 93),(R Z5079 u20 20),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2398 45),Z5797,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z298,Z3689,Z6898,Z298⟩,⟨Z1091,(R Z4691 u127 127),Z1091,Z1091⟩,⟨Z1860,Z5256,Z1860,Z1860⟩,⟨(R u49 Z2588 49),(R Z6070 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z511,(R Z3975 u8 8),Z7238,Z511⟩,⟨Z1323,(R (R Z4812 u8 8) u127 127),Z1323,Z1323⟩,⟨Z2162,Z5432,Z2162,Z2162⟩,⟨Z2893,Z6254,Z2893,Z2893⟩⟩,⟨⟨Z599,Z4155,(R Z7442 u80 80),Z599⟩,⟨Z1453,(R Z4943 u20 20),Z1453,Z1453⟩,⟨Z2279,(R Z5616 u127 127),Z2279,Z2279⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6434,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 (R u60 Z3277 60) 64),(R Z6485 u88 88),(R u1 Z18 1)⟩,⟨Z671,Z4214,(R (R Z7504 u88 88) u104 104),Z671⟩,⟨(R u93 Z1491 93),Z4989,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2308 45),Z5675,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z179,Z3506,Z6668,Z179⟩,⟨Z932,Z4475,Z932,Z932⟩,⟨Z1723,Z5136,Z1723,Z1723⟩,⟨(R (R (R Z2487 u80 80) u104 104) u128 128),Z5962,(R (R (R Z2487 u80 80) u104 104) u128 128),(R (R (R Z2487 u80 80) u104 104) u128 128)⟩⟩,⟨⟨(R u103 Z345 103),Z3741,Z7024,(R u103 Z345 103)⟩,⟨(R Z1144 u88 88),(R Z4749 u8 8),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1946,(R Z5306 u127 127),Z1946,Z1946⟩,⟨(R u49 Z2682 49),Z6131,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z546,(R Z4042 u8 8),(R (R Z7299 u80 80) u104 104),Z546⟩,⟨Z1360,(R Z4857 u8 8),Z1360,Z1360⟩,⟨Z2199,Z5489,Z2199,Z2199⟩,⟨Z2991,(R Z6306 u80 80),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3351,Z6520,(R u1 Z39 1)⟩,⟨Z729,(R Z4274 u20 20),(R Z7575 u88 88),Z729⟩,⟨(R u29 Z1507 29),Z5019,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2328 109),(R Z5716 u127 127),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3572,(R Z6752 u88 88),(R u65 Z221 65)⟩,⟨Z982,Z4531,Z982,Z982⟩,⟨(R u103 (R u99 Z1797 99) 103),(R Z5164 u127 127),(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u113 Z2519 113),Z6002,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z460,Z3809,Z7154,Z460⟩,⟨(R Z1195 u88 88),(R Z4769 u8 8),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1976 u104 104),(R (R Z5351 u20 20) u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u120 Z2772 120),Z6170,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z565,Z4079,Z7380,Z565⟩,⟨Z1395,(R Z4892 u8 8),Z1395,Z1395⟩,⟨(R u99 Z2235 99),(R Z5531 u127 127),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6341 u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3422,Z6560,(R u65 Z71 65)⟩,⟨Z781,Z4347,(R Z7669 u88 88),Z781⟩,⟨(R u29 Z1555 29),Z5062,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2360 109),Z5754,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z284,Z3632,(R Z6826 u88 88),Z284⟩,⟨(R Z1037 u88 88),(R Z4618 u127 127),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1836,(R Z5221 u127 127),Z1836,Z1836⟩,⟨(R u113 Z2552 113),(R Z6042 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z498,Z3876,(R Z7198 u80 80),Z498⟩,⟨(R u93 Z1286 93),(R (R Z4794 u8 8) u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),(R Z5383 u20 20),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2817 120),Z6218,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z581,(R Z4126 u20 20),(R (R Z7423 u80 80) u88 88),Z581⟩,⟨(R u60 Z1426 60),Z4926,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2257,Z5587,Z2257,Z2257⟩,⟨(R u64 (R u60 Z3065 60) 64),(R Z6402 u88 88),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3463,Z6631,(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4426,Z7757,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1606,Z5092,Z1606,Z1606⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5806 u127 127),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z317,Z3707,(R Z6935 u80 80),Z317⟩,⟨Z1099,(R Z4706 u127 127),Z1099,Z1099⟩,⟨(R u45 Z1879 45),Z5263,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2603 113),Z6082,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z519,(R Z3983 u8 8),Z7250,Z519⟩,⟨Z1330,(R Z4828 u8 8),Z1330,Z1330⟩,⟨Z2171,Z5438,Z2171,Z2171⟩,⟨(R u113 Z2928 113),(R Z6264 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z606,Z4167,(R Z7448 u80 80),Z606⟩,⟨(R Z1463 u124 124),Z4953,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R Z2289 u124 124),Z5633,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3183,Z6444,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3318,Z6494,(R u65 Z22 65)⟩,⟨Z693,Z4231,(R Z7539 u104 104),Z693⟩,⟨(R u93 Z1495 93),Z4997,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2315 109),Z5691,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z184,Z3533,Z6680,Z184⟩,⟨Z953,Z4494,Z953,Z953⟩,⟨Z1735,Z5141,Z1735,Z1735⟩,⟨(R u49 Z2497 49),Z5978,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3761,Z7050,(R (R Z400 u80 80) u88 88)⟩,⟨Z1154,(R Z4753 u8 8),Z1154,Z1154⟩,⟨Z1950,(R Z5318 u20 20),Z1950,Z1950⟩,⟨(R u113 Z2714 113),Z6142,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z551,(R (R Z4047 u8 8) u127 127),Z7309,Z551⟩,⟨Z1374,(R Z4863 u8 8),Z1374,Z1374⟩,⟨(R Z2213 u35 35),(R Z5502 u127 127),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R Z2996 u124 124),(R Z6311 u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3357,(R Z6538 u104 104),(R u1 Z43 1)⟩,⟨Z746,(R Z4294 u20 20),Z7590,Z746⟩,⟨(R u93 Z1527 93),(R Z5028 u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2332 45),Z5723,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z255,Z3579,Z6776,Z255⟩,⟨Z988,Z4546,Z988,Z988⟩,⟨(R u103 (R u99 Z1808 99) 103),(R Z5182 u127 127),(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u49 Z2524 49),Z6010,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z475,Z3818,Z7178,Z475⟩,⟨(R Z1199 u88 88),(R Z4775 u8 8),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 (R u99 Z2021 99) 103),(R (R Z5362 u20 20) u127 127),(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨(R u120 Z2776 120),Z6184,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z569,Z4094,Z7392,Z569⟩,⟨Z1408,(R (R Z4903 u8 8) u127 127),Z1408,Z1408⟩,⟨Z2244,(R Z5541 u127 127),Z2244,Z2244⟩,⟨(R u64 (R u60 Z3053 60) 64),Z6350,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3433,(R Z6604 u104 104),(R u1 Z90 1)⟩,⟨Z789,Z4363,(R Z7683 u88 88),Z789⟩,⟨(R u29 Z1565 29),Z5068,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2364 109),Z5769,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z288,Z3639,Z6846,Z288⟩,⟨(R Z1041 u88 88),Z4655,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u99 Z1846 99),(R Z5234 u127 127),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u113 Z2556 113),Z6050,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z502,Z3880,Z7210,Z502⟩,⟨(R u93 Z1299 93),(R Z4800 u8 8),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2150,(R Z5398 u20 20),Z2150,Z2150⟩,⟨(R u103 Z2832 103),(R Z6235 u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z585,Z4138,(R (R Z7430 u80 80) u88 88),Z585⟩,⟨Z1440,Z4932,Z1440,Z1440⟩,⟨(R u60 Z2261 60),Z5598,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u64 (R u60 Z3069 60) 64),(R Z6418 u104 104),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3471,Z6638,(R (R Z162 u8 8) u20 20)⟩,⟨(R Z904 u20 20),Z4442,(R Z7806 u104 104),(R Z904 u20 20)⟩,⟨(R u64 Z1626 64),(R Z5101 u127 127),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u64 Z2443 64),Z5838,(R u64 Z2443 64),(R u64 Z2443 64)⟩⟩,⟨⟨Z328,Z3713,(R Z6940 u80 80),Z328⟩,⟨Z1108,(R Z4733 u8 8),Z1108,Z1108⟩,⟨(R u109 Z1906 109),Z5271,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2614 113),Z6092,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z530,(R Z3990 u8 8),Z7273,Z530⟩,⟨Z1344,(R Z4836 u8 8),Z1344,Z1344⟩,⟨Z2177,(R Z5453 u127 127),Z2177,Z2177⟩,⟨(R u60 Z2949 60),Z6274,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R Z613 u80 80),Z4183,(R (R Z7463 u80 80) u104 104),(R Z613 u80 80)⟩,⟨(R u29 Z1473 29),Z4964,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2293 u124 124),Z5645,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3207 u128 128),(R Z6456 u88 88),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 (R u60 Z3265 60) 64),(R Z6470 u88 88),(R u1 Z5 1)⟩,⟨Z618,Z4195,(R Z7476 u80 80),Z618⟩,⟨(R u93 Z1484 93),Z4974,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2300 45),Z5661,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3495,Z6654,(R (R Z167 u8 8) u20 20)⟩,⟨Z923,Z4451,Z7844,Z923⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5118,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u64 Z2455 64),Z5855,(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨(R u103 Z333 103),Z3721,Z6956,(R u103 Z333 103)⟩,⟨Z1119,(R Z4739 u8 8),Z1119,Z1119⟩,⟨Z1931,(R Z5284 u127 127),Z1931,Z1931⟩,⟨(R (R Z2651 u20 20) u56 56),Z6108,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z537,(R Z4006 u8 8),Z7285,Z537⟩,⟨Z1353,(R Z4844 u8 8),Z1353,Z1353⟩,⟨Z2183,Z5464,Z2183,Z2183⟩,⟨(R u60 Z2961 60),Z6286,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3325,Z6506,(R u65 Z29 65)⟩,⟨Z715,(R Z4250 u127 127),(R Z7544 u104 104),Z715⟩,⟨Z1500,Z5006,Z1500,Z1500⟩,⟨(R u109 Z2320 109),(R Z5701 u127 127),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z189,Z3560,Z6690,Z189⟩,⟨Z967,Z4514,Z967,Z967⟩,⟨Z1756,Z5150,Z1756,Z1756⟩,⟨(R u113 Z2508 113),Z5988,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z3774,(R Z7072 u80 80),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1165,(R Z4758 u8 8),Z1165,Z1165⟩,⟨Z1969,(R Z5331 u20 20),Z1969,Z1969⟩,⟨(R Z2755 u56 56),Z6152,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z558,(R Z4058 u20 20),Z7330,Z558⟩,⟨Z1382,(R Z4871 u8 8),Z1382,Z1382⟩,⟨(R u99 Z2223 99),Z5519,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u60 Z3006 60),(R Z6326 u80 80),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3382,Z6546,(R u65 Z64 65)⟩,⟨(R Z771 u80 80),Z4318,(R Z7633 u88 88),(R Z771 u80 80)⟩,⟨(R u93 Z1532 93),Z5042,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2337 45),(R Z5737 u127 127),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R Z270 u8 8),Z3593,(R (R Z6785 u80 80) u104 104),(R Z270 u8 8)⟩,⟨Z1024,Z4570,Z1024,Z1024⟩,⟨Z1829,(R Z5195 u20 20),Z1829,Z1829⟩,⟨(R u49 Z2529 49),Z6020,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z488,Z3830,(R (R Z7190 u80 80) u88 88),Z488⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R Z4785 u8 8) u20 20),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R Z5372 u20 20) u127 127),(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨Z2802,Z6194,Z2802,Z2802⟩⟩,⟨⟨Z574,Z4103,(R (R Z7403 u80 80) u104 104),Z574⟩,⟨Z1413,Z4912,Z1413,Z1413⟩,⟨Z2249,Z5557,Z2249,Z2249⟩,⟨(R u64 (R u60 Z3058 60) 64),(R Z6372 u104 104),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3452,(R Z6616 u104 104),(R u65 Z115 65)⟩,⟨(R Z803 u8 8),Z4378,Z7716,(R Z803 u8 8)⟩,⟨(R u93 Z1580 93),(R Z5076 u20 20),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2386 45),Z5781,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z295,Z3674,Z6872,Z295⟩,⟨(R u93 Z1077 93),Z4675,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u99 Z1854 99),(R Z5246 u127 127),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u49 Z2577 49),Z6058,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z508,Z3886,(R Z7232 u88 88),Z508⟩,⟨Z1316,(R Z4806 u8 8),Z1316,Z1316⟩,⟨Z2159,Z5418,Z2159,Z2159⟩,⟨(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R Z6247 u88 88),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z593,Z4147,(R Z7437 u80 80),Z593⟩,⟨Z1447,(R Z4940 u20 20),Z1447,Z1447⟩,⟨Z2273,Z5610,Z2273,Z2273⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6428,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u64 (R u60 Z3271 60) 64),(R Z6478 u88 88),(R u1 Z11 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4206,(R Z7486 u80 80),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1488 93),Z4980,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2305 45),Z5667,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z175,Z3501,Z6662,Z175⟩,⟨Z927,Z4470,Z927,Z927⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5126 u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2484 u80 80) u128 128),Z5954,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R u103 Z341 103),Z3735,Z6982,(R u103 Z341 103)⟩,⟨Z1140,(R Z4744 u8 8),Z1140,Z1140⟩,⟨Z1940,Z5298,Z1940,Z1940⟩,⟨(R u120 Z2673 120),(R Z6122 u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z543,(R Z4023 u8 8),(R (R Z7295 u80 80) u88 88),Z543⟩,⟨Z1357,(R Z4850 u8 8),Z1357,Z1357⟩,⟨Z2187,Z5474,Z2187,Z2187⟩,⟨Z2979,(R Z6298 u80 80),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3337,Z6514,(R u1 Z36 1)⟩,⟨(R Z721 u80 80),(R Z4262 u20 20),Z7561,(R Z721 u80 80)⟩,⟨(R u29 Z1504 29),Z5012,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2324 109),Z5711,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z193,Z3568,Z6704,Z193⟩,⟨Z972,Z4526,Z972,Z972⟩,⟨(R Z1762 u97 97),(R Z5156 u127 127),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2514 113),(R Z5998 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3795,Z7100,(R u65 Z441 65)⟩,⟨Z1191,(R Z4766 u8 8),Z1191,Z1191⟩,⟨(R Z1973 u104 104),(R Z5342 u20 20),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u120 Z2763 120),Z6160,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z562,Z4071,Z7351,Z562⟩,⟨Z1388,(R Z4887 u8 8),Z1388,Z1388⟩,⟨(R u99 Z2230 99),Z5526,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3045,(R Z6332 u80 80),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3390,Z6554,(R u65 Z68 65)⟩,⟨Z776,Z4331,(R Z7641 u88 88),Z776⟩,⟨(R u93 Z1536 93),(R Z5050 u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2357 109),Z5745,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z277,Z3614,(R Z6791 u80 80),Z277⟩,⟨Z1031,Z4599,Z1031,Z1031⟩,⟨Z1833,(R (R Z5207 u20 20) u127 127),Z1833,Z1833⟩,⟨(R u113 Z2549 113),Z6034,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z495,Z3868,(R Z7195 u80 80),Z495⟩,⟨(R u29 Z1261 29),(R (R Z4790 u8 8) u20 20),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2110 109),(R Z5377 u20 20),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2811 u39 39) u56 56),Z6212,(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩⟩,⟨⟨Z578,(R Z4119 u127 127),(R Z7412 u80 80),Z578⟩,⟨(R u60 Z1420 60),(R Z4921 u20 20),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2254 60),Z5579,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3062 60),Z6386,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3458,(R Z6622 u104 104),(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4414,(R Z7742 u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1591 93),(R Z5081 u20 20),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2409 109),Z5800,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z299,Z3691,(R Z6902 u80 80),Z299⟩,⟨Z1095,Z4701,Z1095,Z1095⟩,⟨Z1864,(R Z5257 u127 127),Z1864,Z1864⟩,⟨(R u49 Z2590 49),Z6074,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z512,(R Z3978 u8 8),Z7241,Z512⟩,⟨Z1327,(R Z4815 u8 8),Z1327,Z1327⟩,⟨Z2164,Z5433,Z2164,Z2164⟩,⟨(R u49 Z2895 49),Z6255,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z600,Z4162,(R (R Z7445 u80 80) u104 104),Z600⟩,⟨Z1456,(R Z4947 u20 20),Z1456,Z1456⟩,⟨Z2281,Z5618,Z2281,Z2281⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6438,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 Z3280 64),(R Z6486 u88 88),(R u65 Z19 65)⟩,⟨Z682,Z4218,(R Z7509 u88 88),Z682⟩,⟨(R u93 Z1492 93),(R Z4990 u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2312 45),Z5678,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z180,Z3527,Z6674,Z180⟩,⟨Z933,Z4487,Z933,Z933⟩,⟨Z1730,(R Z5137 u127 127),Z1730,Z1730⟩,⟨(R u49 Z2490 49),Z5966,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3756,Z7028,(R u103 Z346 103)⟩,⟨(R Z1145 u88 88),(R (R Z4750 u8 8) u127 127),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1947,(R Z5312 u127 127),Z1947,Z1947⟩,⟨Z2705,Z6132,Z2705,Z2705⟩⟩,⟨⟨Z547,(R Z4043 u8 8),(R Z7300 u80 80),Z547⟩,⟨Z1368,(R (R Z4858 u8 8) u127 127),Z1368,Z1368⟩,⟨(R Z2210 u35 35),(R Z5493 u127 127),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R Z2993 u124 124),(R Z6307 u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3352,Z6524,(R u1 Z40 1)⟩,⟨Z741,(R Z4278 u20 20),(R Z7576 u88 88),Z741⟩,⟨(R u29 Z1508 29),(R Z5020 u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2329,Z5718,Z2329,Z2329⟩⟩,⟨⟨(R u65 Z226 65),Z3574,Z6761,(R u65 Z226 65)⟩,⟨Z983,Z4534,Z983,Z983⟩,⟨(R u103 (R u99 Z1798 99) 103),Z5173,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6004,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨Z466,Z3811,Z7165,Z466⟩,⟨(R Z1196 u88 88),(R Z4770 u8 8),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 (R u99 Z2015 99) 103),(R Z5353 u20 20),(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨(R u120 Z2773 120),(R Z6174 u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z566,Z4082,Z7381,Z566⟩,⟨Z1396,(R (R Z4893 u8 8) u127 127),Z1396,Z1396⟩,⟨Z2238,Z5533,Z2238,Z2238⟩,⟨(R Z3049 u124 124),(R Z6342 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨Z87,Z3425,Z6562,Z87⟩,⟨Z783,Z4350,(R Z7675 u88 88),Z783⟩,⟨(R u29 Z1556 29),Z5063,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2361 109),Z5756,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z285,Z3633,(R Z6840 u104 104),Z285⟩,⟨(R Z1038 u88 88),(R Z4619 u127 127),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1837,Z5223,Z1837,Z1837⟩,⟨(R u113 Z2553 113),(R Z6043 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z499,Z3877,(R Z7199 u80 80),Z499⟩,⟨(R u93 Z1287 93),(R (R Z4797 u8 8) u20 20),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2128 109),(R Z5385 u20 20),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u120 (R u103 Z2819 103) 120),Z6220,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨Z582,(R Z4127 u20 20),(R (R Z7424 u80 80) u88 88),Z582⟩,⟨(R u60 Z1429 60),Z4927,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 Z2258 60),Z5589,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u60 Z3066 60),Z6408,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3465,Z6632,(R u99 (R u65 Z129 65) 99)⟩,⟨Z883,Z4427,Z7761,Z883⟩,⟨Z1623,Z5093,Z1623,Z1623⟩,⟨(R u109 Z2421 109),Z5809,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z321 u8 8),Z3708,(R Z6936 u80 80),(R Z321 u8 8)⟩,⟨Z1101,(R Z4707 u127 127),Z1101,Z1101⟩,⟨(R u45 Z1880 45),Z5266,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6086,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨Z522,(R (R Z3985 u8 8) u20 20),Z7254,Z522⟩,⟨Z1332,(R Z4829 u8 8),Z1332,Z1332⟩,⟨Z2173,(R Z5442 u127 127),Z2173,Z2173⟩,⟨(R u113 Z2933 113),Z6268,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z607,Z4170,(R Z7450 u80 80),Z607⟩,⟨(R Z1464 u124 124),Z4956,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2290,(R Z5637 u127 127),Z2290,Z2290⟩,⟨Z3201,(R Z6450 u88 88),Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3319,Z6496,(R u65 Z24 65)⟩,⟨Z694,Z4234,(R Z7540 u104 104),Z694⟩,⟨(R u93 Z1496 93),Z5000,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2316 109),(R Z5692 u127 127),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z185,Z3545,Z6681,Z185⟩,⟨(R Z957 u20 20),Z4495,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1736,Z5143,Z1736,Z1736⟩,⟨(R u49 Z2501 49),Z5980,(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3763,(R Z7053 u80 80),(R (R Z401 u80 80) u104 104)⟩,⟨Z1155,(R Z4754 u8 8),Z1155,Z1155⟩,⟨Z1956,(R Z5322 u20 20),Z1956,Z1956⟩,⟨Z2731,Z6144,Z2731,Z2731⟩⟩,⟨⟨Z554,Z4050,(R Z7312 u104 104),Z554⟩,⟨Z1375,(R Z4866 u8 8),Z1375,Z1375⟩,⟨(R Z2214 u35 35),(R Z5508 u127 127),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R Z2998 u124 124),(R Z6312 u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3359,(R Z6540 u104 104),(R u1 Z44 1)⟩,⟨Z747,(R Z4295 u20 20),Z7614,Z747⟩,⟨(R u93 Z1528 93),Z5036,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2333 45),(R Z5724 u127 127),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z256,Z3581,(R Z6779 u80 80),Z256⟩,⟨Z1017,Z4547,Z1017,Z1017⟩,⟨(R u103 (R u99 Z1809 99) 103),Z5185,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u49 Z2525 49),Z6012,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z478,Z3820,(R Z7180 u104 104),Z478⟩,⟨Z1203,(R Z4779 u8 8),Z1203,Z1203⟩,⟨(R u103 (R u99 Z2022 99) 103),(R Z5363 u20 20),(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2778,(R Z6186 u88 88),Z2778,Z2778⟩⟩,⟨⟨Z570,Z4095,Z7395,Z570⟩,⟨Z1409,Z4904,Z1409,Z1409⟩,⟨(R u60 Z2245 60),Z5546,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3054 60),(R Z6354 u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3434,(R Z6606 u104 104),(R u1 Z91 1)⟩,⟨Z790,(R Z4366 u127 127),(R Z7685 u88 88),Z790⟩,⟨(R u29 Z1566 29),Z5071,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2365 109),Z5772,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z289,Z3641,(R Z6856 u104 104),Z289⟩,⟨(R u29 Z1044 29),Z4666,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u99 Z1847 99),Z5237,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u113 Z2557 113),Z6052,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z503,Z3881,Z7212,Z503⟩,⟨Z1304,(R Z4801 u8 8),Z1304,Z1304⟩,⟨Z2151,(R (R Z5407 u20 20) u127 127),Z2151,Z2151⟩,⟨(R u120 Z2867 120),(R Z6236 u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z588,Z4139,(R (R Z7431 u80 80) u88 88),Z588⟩,⟨Z1441,Z4935,Z1441,Z1441⟩,⟨(R u60 Z2262 60),Z5601,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u64 (R u60 Z3070 60) 64),(R Z6420 u104 104),(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3488,Z6644,(R Z163 u8 8)⟩,⟨(R Z906 u20 20),Z4443,(R Z7810 u104 104),(R Z906 u20 20)⟩,⟨Z1627,Z5103,Z1627,Z1627⟩,⟨(R u64 Z2451 64),(R Z5842 u127 127),(R u64 Z2451 64),(R u64 Z2451 64)⟩⟩,⟨⟨Z329,Z3715,(R Z6941 u80 80),Z329⟩,⟨Z1111,(R Z4734 u8 8),Z1111,Z1111⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5272,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6094,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨Z531,(R Z3991 u8 8),Z7275,Z531⟩,⟨Z1347,(R (R Z4837 u8 8) u127 127),Z1347,Z1347⟩,⟨Z2178,Z5455,Z2178,Z2178⟩,⟨(R u60 Z2950 60),Z6276,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4186 u127 127),(R (R Z7465 u80 80) u104 104),(R Z614 u80 80)⟩,⟨(R u29 Z1476 29),(R Z4965 u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2294 u124 124),(R Z5646 u127 127),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R Z3208 u128 128),(R (R Z6462 u88 88) u104 104),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u64 Z3267 64),(R Z6472 u88 88),(R u1 Z8 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4198,(R Z7477 u80 80),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1485 93),Z4977,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2301 45),(R Z5662 u127 127),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z172,Z3496,Z6656,Z172⟩,⟨Z924,Z4462,Z7846,Z924⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5120,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨Z2457,(R Z5856 u127 127),Z2457,Z2457⟩⟩,⟨⟨Z334,Z3722,Z6968,Z334⟩,⟨Z1120,(R Z4740 u8 8),Z1120,Z1120⟩,⟨Z1935,Z5293,Z1935,Z1935⟩,⟨(R u120 Z2660 120),(R Z6110 u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z539,(R Z4007 u8 8),Z7287,Z539⟩,⟨Z1354,(R Z4847 u8 8),Z1354,Z1354⟩,⟨Z2184,Z5468,Z2184,Z2184⟩,⟨(R u60 Z2962 60),Z6288,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3327,Z6508,(R u65 Z31 65)⟩,⟨(R Z718 u80 80),(R Z4251 u127 127),Z7554,(R Z718 u80 80)⟩,⟨(R u29 Z1501 29),Z5007,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2321 109),(R Z5707 u127 127),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z190,Z3563,Z6692,Z190⟩,⟨Z968,Z4515,Z968,Z968⟩,⟨(R Z1759 u97 97),Z5151,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2510 113),Z5989,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3792,(R Z7080 u80 80),(R u1 Z408 1)⟩,⟨Z1167,(R Z4759 u8 8),Z1167,Z1167⟩,⟨Z1970,(R Z5334 u20 20),Z1970,Z1970⟩,⟨(R Z2757 u56 56),Z6154,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z559,Z4062,(R Z7332 u88 88),Z559⟩,⟨Z1383,(R Z4874 u8 8),Z1383,Z1383⟩,⟨(R u99 Z2224 99),(R Z5520 u127 127),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u60 Z3009 60),(R Z6328 u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3384,Z6548,(R u65 Z65 65)⟩,⟨(R Z772 u80 80),Z4319,(R (R Z7635 u88 88) u104 104),(R Z772 u80 80)⟩,⟨(R u93 Z1533 93),Z5045,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2338 45),Z5738,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z273 u8 8),Z3595,(R Z6787 u80 80),(R Z273 u8 8)⟩,⟨Z1025,Z4571,Z1025,Z1025⟩,⟨Z1830,(R Z5197 u20 20),Z1830,Z1830⟩,⟨(R u49 Z2530 49),Z6022,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z489,Z3854,(R Z7191 u80 80),Z489⟩,⟨Z1254,(R (R Z4786 u8 8) u20 20),Z1254,Z1254⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z5373 u20 20),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z2805,(R Z6202 u104 104),Z2805,Z2805⟩⟩,⟨⟨Z575,Z4114,(R Z7408 u80 80),Z575⟩,⟨Z1414,Z4916,Z1414,Z1414⟩,⟨(R u60 Z2250 60),(R Z5558 u127 127),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u64 (R u60 Z3059 60) 64),Z6374,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3454,(R Z6617 u104 104),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4382,Z7725,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1581 93),(R Z5077 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2394 45),(R Z5782 u127 127),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z296,Z3675,Z6875,Z296⟩,⟨(R u93 Z1082 93),Z4686,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1858,Z5248,Z1858,Z1858⟩,⟨(R u49 Z2579 49),Z6060,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z509,(R Z3973 u8 8),(R Z7233 u88 88),Z509⟩,⟨Z1321,(R Z4808 u8 8),Z1321,Z1321⟩,⟨Z2160,Z5422,Z2160,Z2160⟩,⟨(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),Z6251,(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z594,Z4150,(R Z7439 u80 80),Z594⟩,⟨Z1450,(R Z4941 u20 20),Z1450,Z1450⟩,⟨Z2275,Z5612,Z2275,Z2275⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6430,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u64 Z3274 64),(R Z6482 u88 88),(R u1 Z13 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4210,(R Z7493 u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1489 93),Z4981,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2306 45),Z5670,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z176,Z3503,Z6664,Z176⟩,⟨Z930,Z4471,Z930,Z930⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5128,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u128 128),Z5956,(R (R (R Z2485 u80 80) u104 104) u128 128),(R (R (R Z2485 u80 80) u104 104) u128 128)⟩⟩,⟨⟨(R u103 Z342 103),Z3737,(R Z6984 u104 104),(R u103 Z342 103)⟩,⟨(R Z1142 u88 88),(R Z4745 u8 8),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1943,(R Z5302 u127 127),Z1943,Z1943⟩,⟨(R Z2678 u124 124),Z6128,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z544,(R Z4027 u8 8),(R Z7296 u80 80),Z544⟩,⟨Z1358,(R Z4853 u8 8),Z1358,Z1358⟩,⟨Z2188,Z5476,Z2188,Z2188⟩,⟨Z2989,(R Z6300 u80 80),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3339,Z6516,(R u1 Z37 1)⟩,⟨Z722,(R Z4266 u20 20),(R Z7567 u88 88),Z722⟩,⟨(R u29 Z1505 29),Z5014,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2325 109),Z5712,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z194,Z3569,Z6720,Z194⟩,⟨Z979,Z4527,Z979,Z979⟩,⟨(R Z1763 u97 97),Z5158,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2515 113),(R Z6000 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z455,Z3799,(R Z7111 u88 88),Z455⟩,⟨Z1192,(R (R Z4767 u8 8) u127 127),Z1192,Z1192⟩,⟨(R Z1974 u104 104),(R Z5345 u20 20),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u120 Z2764 120),Z6162,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z563,Z4074,Z7359,Z563⟩,⟨Z1391,(R (R Z4888 u8 8) u127 127),Z1391,Z1391⟩,⟨(R u99 Z2232 99),Z5527,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6334 u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3413,Z6556,(R u65 Z69 65)⟩,⟨Z778,Z4334,(R Z7649 u88 88),Z778⟩,⟨Z1553,(R Z5056 u127 127),Z1553,Z1553⟩,⟨(R u109 Z2358 109),(R Z5746 u127 127),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z281,Z3615,(R Z6798 u104 104),Z281⟩,⟨Z1035,Z4603,Z1035,Z1035⟩,⟨Z1834,Z5212,Z1834,Z1834⟩,⟨(R u113 Z2550 113),Z6036,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z496,Z3873,(R Z7196 u80 80),Z496⟩,⟨Z1278,(R (R Z4792 u8 8) u20 20),Z1278,Z1278⟩,⟨(R u109 Z2115 109),(R Z5380 u20 20),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2812 u39 39) u56 56),Z6214,(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨Z579,Z4122,(R Z7419 u80 80),Z579⟩,⟨(R u60 Z1423 60),Z4922,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2255,(R Z5580 u127 127),Z2255,Z2255⟩,⟨(R u64 (R u60 Z3063 60) 64),Z6390,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3460,(R Z6624 u104 104),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4418 u127 127),(R Z7746 u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1593 93),(R Z5083 u20 20),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5801 u127 127),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z300,Z3694,Z6912,Z300⟩,⟨Z1096,Z4702,Z1096,Z1096⟩,⟨(R Z1870 u104 104),Z5258,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2600 u35 35),Z6078,(R Z2600 u35 35),(R Z2600 u35 35)⟩⟩,⟨⟨Z513,(R Z3979 u8 8),Z7245,Z513⟩,⟨Z1328,(R Z4821 u8 8),Z1328,Z1328⟩,⟨Z2166,Z5434,Z2166,Z2166⟩,⟨(R u113 Z2921 113),Z6256,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z601,Z4163,(R Z7446 u80 80),Z601⟩,⟨(R Z1461 u124 124),(R Z4950 u20 20),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2283,Z5620,Z2283,Z2283⟩,⟨Z3158,Z6440,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 (R u60 Z3283 60) 64),(R Z6487 u88 88),(R u65 Z20 65)⟩,⟨Z684,Z4219,(R Z7514 u104 104),Z684⟩,⟨(R u93 Z1493 93),Z4991,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2313 109),(R Z5679 u127 127),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z181,Z3528,Z6676,Z181⟩,⟨Z934,Z4491,Z934,Z934⟩,⟨Z1733,Z5138,Z1733,Z1733⟩,⟨(R u49 Z2491 49),(R Z5970 u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z347,Z3758,Z7029,Z347⟩,⟨(R Z1147 u88 88),(R Z4751 u8 8),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1948,(R Z5313 u20 20),Z1948,Z1948⟩,⟨(R u113 Z2708 113),(R Z6138 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z548,(R (R Z4045 u8 8) u127 127),(R Z7303 u80 80),Z548⟩,⟨Z1369,(R Z4859 u8 8),Z1369,Z1369⟩,⟨(R Z2211 u35 35),(R Z5498 u127 127),(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R Z2994 u124 124),(R Z6309 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3353,Z6527,(R u1 Z41 1)⟩,⟨Z742,(R Z4286 u20 20),Z7581,Z742⟩,⟨(R u29 Z1509 29),Z5024,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2330 45),Z5719,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z244,Z3575,(R Z6764 u80 80),Z244⟩,⟨Z985,Z4535,Z985,Z985⟩,⟨(R u99 Z1799 99),Z5176,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2522,Z6006,Z2522,Z2522⟩⟩,⟨⟨Z471,Z3813,Z7170,Z471⟩,⟨(R Z1197 u88 88),(R Z4773 u8 8),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 (R u99 Z2016 99) 103),(R Z5357 u20 20),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R u120 Z2774 120),Z6178,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z567,Z4083,Z7385,Z567⟩,⟨Z1406,(R Z4896 u8 8),Z1406,Z1406⟩,⟨Z2242,Z5537,Z2242,Z2242⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6343 u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z88,Z3427,Z6564,Z88⟩,⟨Z784,Z4351,(R Z7679 u88 88),Z784⟩,⟨(R u29 Z1557 29),Z5064,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2362 109),Z5759,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z286,Z3635,Z6841,Z286⟩,⟨Z1039,Z4651,Z1039,Z1039⟩,⟨Z1838,Z5225,Z1838,Z1838⟩,⟨(R u113 Z2554 113),(R Z6044 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z500,Z3878,(R Z7200 u80 80),Z500⟩,⟨(R u93 Z1292 93),(R (R (R Z4798 u8 8) u20 20) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2136,(R Z5388 u20 20),Z2136,Z2136⟩,⟨(R u120 Z2820 120),Z6222,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z583,Z4130,(R (R (R Z7426 u80 80) u88 88) u104 104),Z583⟩,⟨(R u60 Z1432 60),Z4928,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 Z2259 60),Z5593,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3067 60),Z6410,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3467,Z6634,(R u99 (R u65 Z130 65) 99)⟩,⟨Z900,Z4430,(R Z7797 u104 104),Z900⟩,⟨(R u64 Z1624 64),Z5097,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5810 u127 127),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3710,(R (R Z6938 u80 80) u104 104),(R (R Z323 u8 8) u39 39)⟩,⟨Z1106,(R Z4730 u127 127),Z1106,Z1106⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5267 u127 127),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2605 113),Z6088,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z524,(R (R Z3986 u8 8) u20 20),(R Z7265 u104 104),Z524⟩,⟨Z1333,(R Z4831 u8 8),Z1333,Z1333⟩,⟨Z2175,Z5445,Z2175,Z2175⟩,⟨Z2942,Z6270,Z2942,Z2942⟩⟩,⟨⟨Z611,Z4171,(R Z7451 u80 80),Z611⟩,⟨(R Z1465 u124 124),Z4957,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R Z2291 u124 124),Z5638,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R Z3205 u128 128),(R Z6452 u88 88),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3320,(R Z6502 u104 104),(R u65 Z25 65)⟩,⟨Z695,Z4235,(R Z7541 u104 104),Z695⟩,⟨(R u93 Z1497 93),(R Z5001 u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2317 109),Z5693,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z186,Z3546,Z6682,Z186⟩,⟨(R Z958 u20 20),Z4506,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1737,Z5146,Z1737,Z1737⟩,⟨(R u49 Z2505 49),(R Z5982 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3765,Z7065,(R (R Z402 u88 88) u104 104)⟩,⟨Z1156,(R Z4755 u8 8),Z1156,Z1156⟩,⟨Z1957,(R (R Z5326 u20 20) u127 127),Z1957,Z1957⟩,⟨Z2734,Z6146,Z2734,Z2734⟩⟩,⟨⟨Z555,Z4051,(R Z7320 u88 88),Z555⟩,⟨Z1377,(R (R Z4867 u8 8) u127 127),Z1377,Z1377⟩,⟨(R Z2215 u35 35),Z5510,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z2999,(R (R Z6318 u80 80) u104 104),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3372,Z6541,(R u1 Z45 1)⟩,⟨Z748,(R Z4306 u20 20),Z7616,Z748⟩,⟨(R u93 Z1529 93),Z5037,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2334 45),Z5732,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z267,Z3582,(R (R Z6781 u80 80) u88 88),Z267⟩,⟨Z1018,(R Z4550 u127 127),Z1018,Z1018⟩,⟨(R u103 (R u99 Z1810 99) 103),(R Z5186 u127 127),(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨(R u49 Z2526 49),Z6014,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z481,Z3821,Z7185,Z481⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z4782 u8 8),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z5364 u20 20),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2780,(R Z6188 u88 88),Z2780,Z2780⟩⟩,⟨⟨Z571,Z4098,(R Z7398 u80 80),Z571⟩,⟨Z1410,Z4906,Z1410,Z1410⟩,⟨Z2246,Z5549,Z2246,Z2246⟩,⟨(R u60 Z3055 60),Z6358,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3437,(R Z6608 u104 104),(R u1 Z99 1)⟩,⟨Z793,(R Z4367 u127 127),(R Z7689 u104 104),Z793⟩,⟨(R u29 Z1567 29),(R Z5072 u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2382,(R Z5773 u127 127),Z2382,Z2382⟩⟩,⟨⟨Z291,Z3656,(R Z6857 u104 104),Z291⟩,⟨(R u29 Z1057 29),Z4667,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u99 Z1848 99),Z5240,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u113 Z2558 113),(R Z6054 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z504,Z3882,Z7217,Z504⟩,⟨Z1307,(R Z4802 u8 8),Z1307,Z1307⟩,⟨Z2156,(R Z5410 u20 20),Z2156,Z2156⟩,⟨(R (R u120 (R Z2887 u104 104) 120) u128 128),Z6238,(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩⟩,⟨⟨Z589,Z4142,(R (R Z7432 u80 80) u88 88),Z589⟩,⟨Z1442,(R Z4936 u127 127),Z1442,Z1442⟩,⟨Z2269,Z5603,Z2269,Z2269⟩,⟨(R u64 (R u60 Z3071 60) 64),Z6422,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3489,Z6645,(R (R Z164 u8 8) u20 20)⟩,⟨(R Z907 u20 20),Z4446,Z7825,(R Z907 u20 20)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5110,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u64 Z2452 64),Z5845,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨(R u103 Z330 103),Z3716,(R Z6944 u80 80),(R u103 Z330 103)⟩,⟨Z1114,(R (R Z4735 u8 8) u20 20),Z1114,Z1114⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5275,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2616 113),Z6096,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z533,(R Z3994 u8 8),Z7280,Z533⟩,⟨Z1348,(R Z4838 u8 8),Z1348,Z1348⟩,⟨Z2179,Z5459,Z2179,Z2179⟩,⟨(R u60 Z2958 60),Z6278,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z615,(R Z4187 u127 127),(R (R Z7466 u80 80) u104 104),Z615⟩,⟨(R u29 Z1477 29),Z4966,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2297 45),(R Z5652 u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3209,(R (R Z6464 u88 88) u104 104),Z3209,Z3209⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38084 ok38084)
