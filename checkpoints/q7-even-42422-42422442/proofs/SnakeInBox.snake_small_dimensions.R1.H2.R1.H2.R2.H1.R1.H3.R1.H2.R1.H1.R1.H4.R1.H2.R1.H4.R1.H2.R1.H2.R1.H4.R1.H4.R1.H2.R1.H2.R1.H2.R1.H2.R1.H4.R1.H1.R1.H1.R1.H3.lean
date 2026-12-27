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
private def s27550 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178833) (lf 891802890870849572) (lf 57349)) (node (lf 999886538786652302) (lf 756691609286066204) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 581699) (lf 1008916276150272072) (lf 581699) (lf 581699)) (node (lf 1843297) (lf 8559919828922833928200) (lf 1843297) (lf 1843297))) (node (node (lf 92919001325701) (lf 89620399226904) (lf 7969885260326791331908) (lf 92919001325701)) (node (lf 128104447385737) (lf 6420241643651337650206) (lf 128104447385737) (lf 128104447385737)) (node (lf 119310502125705) (lf 1130511268005314572) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577847527) (lf 1107960283043332104) (lf 16577847527) (lf 16577847527))) (node (node (lf 10035389090458612383756) (lf 918841538044854318) (lf 10035389090458612383756) (lf 10035389090458612383756)) (node (lf 31339638464533) (lf 954875282463555660) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632852) (lf 90170355646496) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523800663) (lf 882783596853854222) (lf 8523800663) (lf 8523800663))) (node (node (lf 7896026205551489900678) (lf 123156242088032) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 516147) (lf 7527091336166825705524) (lf 516147) (lf 516147)) (node (lf 119311441764505) (lf 1130511270958104632) (lf 119311441764505) (lf 119311441764505)) (node (lf 3490073) (lf 738672807629848598) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597587) (lf 3440987) (lf 1098968476817162276) (lf 1597587)) (node (lf 4362346525) (lf 7084324429206577840156) (lf 4362346525) (lf 4362346525)) (node (lf 117111478853765) (lf 117656200904790) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876163) (lf 9002677715489687502856) (lf 1876163) (lf 1876163))) (node (node (lf 1155085) (lf 918841536836894748) (lf 972886377069412422) (lf 1155085)) (node (lf 26941055131685) (lf 864777998195752990) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928820162629) (lf 747682759824424974) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 9076464693983683182604) (lf 15906726091) (lf 15906726091))) (node (node (lf 83418980840614172431630340) (lf 900819985864613942) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857884217955877012) (lf 7822230229749414133804) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406036) (lf 138005084799008) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 974953) (lf 9002839848374808018958) (lf 974953) (lf 974953))) (node (node (lf 48929945329673) (lf 711652312464211992) (lf 48929945329673) (lf 48929945329673)) (node (lf 2056363) (lf 8265096207105371308084) (lf 2056363) (lf 2056363)) (node (lf 680011) (lf 1130531062973005892) (lf 680011) (lf 680011)) (node (lf 3260709) (lf 9076843001849941131286) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11074117765) (lf 3244399) (lf 1098979471933243440) (lf 11074117765)) (node (lf 95119098552453) (lf 810733703289798684) (lf 95119098552453) (lf 95119098552453)) (node (lf 13490512007) (lf 1130504670667014152) (lf 13490512007) (lf 13490512007)) (node (lf 7047258149) (lf 8707601867903835865096) (lf 7047258149) (lf 7047258149))) (node (node (lf 918828892453707914) (lf 1008895937332641822) (lf 1099008059235991632) (lf 918828892453707914)) (node (lf 1062952877763674252) (lf 918828893258481708) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062970472097464460) (lf 738675560972320788) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1957999) (lf 738667310071709708) (lf 1957999) (lf 1957999))) (node (node (lf 7822122132367603810436) (lf 1008911880586788928) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135801968320663) (lf 8265096202707324796972) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610110881991) (lf 1130504672680280102) (lf 122610110881991) (lf 122610110881991)) (node (lf 1024123) (lf 81369229426708) (lf 1024123) (lf 1024123))) (node (node (lf 119307280490633) (lf 783709906502271000) (lf 119307280490633) (lf 119307280490633)) (node (lf 12685058205) (lf 918834387863830582) (lf 12685058205) (lf 12685058205)) (node (lf 1663131) (lf 1130538759688732742) (lf 1663131) (lf 1663131)) (node (lf 3359031) (lf 135247849455648) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9597689991) (lf 3539327) (lf 1108004263508508720) (lf 9597689991)) (node (lf 100617059377319) (lf 900805695837372444) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933703852101) (lf 1130537656016338952) (lf 48933703852101) (lf 48933703852101)) (node (lf 15369543845) (lf 882780299124572168) (lf 15369543845) (lf 15369543845))) (node (node (lf 3288457225) (lf 11275624574) (lf 3288457225) (lf 3288457225)) (node (lf 1071961176664260750) (lf 98967321821236) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510223433) (lf 82471626735638) (lf 6510223433) (lf 6510223433)) (node (lf 16577880275) (lf 891789697402585100) (lf 16577880275) (lf 16577880275))) (node (node (lf 87421443301511) (lf 112158508154947) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362543129) (lf 7379562416274619760686) (lf 4362543129) (lf 4362543129)) (node (lf 48934106603545) (lf 138001863180336) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195139) (lf 1044916484390387732) (lf 3195139) (lf 3195139))) (node (node (lf 121508719730837) (lf 864774699795087384) (lf 121508719730837) (lf 121508719730837)) (node (lf 12819292319) (lf 954868682440998976) (lf 12819292319) (lf 12819292319)) (node (lf 14832804045) (lf 1062977065811017832) (lf 14832804045) (lf 14832804045)) (node (lf 3227973) (lf 127550328799264) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138821) (lf 3391829) (lf 1062939679261065252) (lf 1138821)) (node (lf 18144022470681) (lf 8264852999531353325596) (lf 18144022470681) (lf 18144022470681)) (node (lf 1630403) (lf 963882478765523020) (lf 1630403) (lf 1630403)) (node (lf 106389051217826615441096736) (lf 639585916024897544) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 756688309476966532) (lf 711654507528044572) (lf 9076689904751377694788) (lf 756688309476966532)) (node (lf 1044928033423917192) (lf 8264925058224903012382) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128106595131529) (lf 972862741059141644) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 8707908112678497615880) (lf 16577781927) (lf 16577781927))) (node (node (lf 10134659219) (lf 819754099167117364) (lf 10134659219) (lf 10134659219)) (node (lf 93089501971846011145191444) (lf 1008922876038611028) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704470319301) (lf 16844718112) (lf 134704470319301) (lf 134704470319301)) (node (lf 135805995245751) (lf 1098956382188863502) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 13745439023113) (lf 8456732739) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548467) (lf 819754096684089396) (lf 1548467) (lf 1548467)) (node (lf 123709622493385) (lf 1130522266074546232) (lf 123709622493385) (lf 123709622493385)) (node (lf 3473693) (lf 9076545764274534137878) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483101701) (lf 3408225) (lf 91264834207782) (lf 2483101701)) (node (lf 6510092321) (lf 8264916049926136627228) (lf 6510092321) (lf 6510092321)) (node (lf 7822338331541218279556) (lf 698136016694919176) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892547) (lf 9076473698983914684424) (lf 1892547) (lf 1892547))) (node (node (lf 5167751181) (lf 85770229014556) (lf 1107994367903793222) (lf 5167751181)) (node (lf 59926403915789) (lf 918821193724297246) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947140) (lf 882790748645785614) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792233005) (lf 76969035431948) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 99516339626131) (lf 100066497888310) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424767508519) (lf 819749698637578284) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761367) (lf 137999715532836) (lf 1761367) (lf 1761367)) (node (lf 7986815033) (lf 972855590743834638) (lf 7986815033) (lf 7986815033))) (node (node (lf 48932092846089) (lf 963862689435271192) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362575901) (lf 1008905280899776564) (lf 4362575901) (lf 4362575901)) (node (lf 1810643) (lf 1130534361507938372) (lf 1810643) (lf 1810643)) (node (lf 3211559) (lf 1098968476816801824) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221798021) (lf 3252619) (lf 972885277557686320) (lf 13221798021)) (node (lf 99517413499013) (lf 819740902410338332) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486466154191170060422) (lf 1130512367248523272) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564549) (lf 882780298319101960) (lf 7852564549) (lf 7852564549))) (node (node (lf 3154370575) (lf 86869874860062) (lf 9076843038133824847960) (lf 3154370575)) (node (lf 26941189316623) (lf 94569275293740) (lf 26941189316623) (lf 26941189316623)) (node (lf 13624729743) (lf 882790749048438804) (lf 13624729743) (lf 13624729743)) (node (lf 1958123) (lf 76971183046668) (lf 1958123) (lf 1958123))) (node (node (lf 7822230220957885309060) (lf 105561572532288) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076626847213796245654) (lf 1008900882853265452) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164807) (lf 1130512369261789222) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389566573) (lf 1098959680723746836) (lf 8389566573) (lf 8389566573))) (node (node (lf 253979) (lf 7527082313574408159256) (lf 253979) (lf 253979)) (node (lf 4362592303) (lf 963870384137617462) (lf 4362592303) (lf 4362592303)) (node (lf 6510321741) (lf 138004279394384) (lf 6510321741) (lf 6510321741)) (node (lf 3178809) (lf 1107986671322202144) (lf 3178809) (lf 3178809)))) (node (node (node (lf 10134610055) (lf 783715955561054232) (lf 1108019656671526960) (lf 10134610055)) (node (lf 8486322024707362447522) (lf 918820094346887196) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 48933166948361) (lf 698139315498287116) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274567) (lf 9002893888271801679880) (lf 7047274567) (lf 7047274567))) (node (node (lf 5436219407) (lf 810742501865848876) (lf 5436219407) (lf 5436219407)) (node (lf 4362477613) (lf 1008906383364194358) (lf 4362477613) (lf 4362477613)) (node (lf 16309199059) (lf 137998776008726) (lf 16309199059) (lf 16309199059)) (node (lf 68727329415253) (lf 1071933684510752780) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 118207768879239) (lf 963886874261880899) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717107974297) (lf 864786794288775214) (lf 101717107974297) (lf 101717107974297)) (node (lf 5973401673) (lf 16844980272) (lf 5973401673) (lf 5973401673)) (node (lf 3211529) (lf 9003056024455457079316) (lf 3211529) (lf 3211529))) (node (node (lf 990895282651873428) (lf 900803496814116888) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 35737953509409) (lf 1008911877969543232) (lf 35737953509409) (lf 35737953509409)) (node (lf 6510338135) (lf 1130538761970434152) (lf 6510338135) (lf 6510338135)) (node (lf 3162439) (lf 135247849717792) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 828752496758816804) (lf 1138823)) (node (lf 2214846489) (lf 864783497901375516) (lf 2214846489) (lf 2214846489)) (node (lf 46734412161093) (lf 112158642765900) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101313244) (lf 7969633025762309292040) (lf 15101313244) (lf 15101313244))) (node (node (lf 900812294652502150) (lf 878296495806578716) (lf 1098986069003206724) (lf 900812294652502150)) (node (lf 3154485291) (lf 810734802667208734) (lf 3154485291) (lf 3154485291)) (node (lf 1044945627757707400) (lf 1071941932861472780) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638257865) (lf 9003074032256896827400) (lf 15638257865) (lf 15638257865))) (node (node (lf 14161207443) (lf 954862087988478004) (lf 14161207443) (lf 14161207443)) (node (lf 101716973625493) (lf 117659019493462) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771141) (lf 108862053597216) (lf 134704738771141) (lf 134704738771141)) (node (lf 135805928128694) (lf 747675606690611214) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 31338296188951) (lf 7084252369413516525592) (lf 31338296188951) (lf 31338296188951)) (node (lf 1564851) (lf 864790092957876276) (lf 1564851) (lf 1564851)) (node (lf 1008925627905638552) (lf 1130537659237564472) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3408159) (lf 1098960780235505686) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483200005) (lf 3309923) (lf 9076626837863919976486) (lf 2483200005)) (node (lf 1368227) (lf 8264925057125391384604) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 85221278220296) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 891787497707929608) (lf 1925283) (lf 1925283))) (node (node (lf 112711552835723) (lf 783715955963707422) (lf 1044953867785797712) (lf 112711552835723)) (node (lf 130303739125925) (lf 8265105202209998159902) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871693) (lf 85221681266702) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726093) (lf 76971182915596) (lf 15906726093) (lf 15906726093))) (node (node (lf 117108525703317) (lf 900825483422752832) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104730989123407855638) (lf 864785694911365164) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426780905495) (lf 90170356006948) (lf 65426780905495) (lf 65426780905495)) (node (lf 958521) (lf 8707908115977032499214) (lf 958521) (lf 958521))) (node (node (lf 84628054252200188107194376) (lf 7527046284777389129752) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389107765) (lf 8265006136212335362102) (lf 8389107765) (lf 8389107765)) (node (lf 1827027) (lf 138001997496390) (lf 1827027) (lf 1827027)) (node (lf 3391789) (lf 1107976775717404704) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1543577607) (lf 3416479) (lf 1098987168514752560) (lf 1543577607)) (node (lf 8412490009117514285188) (lf 7822284264148849655836) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259987013) (lf 1130522262853320712) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 1062924286098276360) (lf 16443580645) (lf 16443580645))) (node (node (lf 11745222791) (lf 100066833752118) (lf 9076897090125446414440) (lf 11745222791)) (node (lf 91276186993368266130636814) (lf 963865989043896366) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130856783528134) (lf 137998642053140) (lf 130856783528134) (lf 130856783528134)) (node (lf 16040960233) (lf 1098955282677366796) (lf 16040960233) (lf 16040960233))) (node (node (lf 47832447000599) (lf 963880277192015939) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953558581) (lf 810743598894448686) (lf 35737953558581) (lf 35737953558581)) (node (lf 8191327264458147414166) (lf 1130531060959739942) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1040509) (lf 81369229557780) (lf 1040509) (lf 1040509))) (node (node (lf 1269899) (lf 810731504266543128) (lf 1269899) (lf 1269899)) (node (lf 8523341879) (lf 100064014860342) (lf 8523341879) (lf 8523341879)) (node (lf 8389369941) (lf 138004682096720) (lf 8389369941) (lf 8389369941)) (node (lf 3506491) (lf 1062957271447273504) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13355901063) (lf 864774695835664408) (lf 8707746009480191049784) (lf 13355901063)) (node (lf 101716168335525) (lf 963856090486456348) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729796874249) (lf 738675560435449868) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927719) (lf 8560181037701221892104) (lf 7449927719) (lf 7449927719))) (node (node (lf 3288604685) (lf 918828892922937388) (lf 3288604685) (lf 3288604685)) (node (lf 12282405043) (lf 105564391571520) (lf 12282405043) (lf 12282405043)) (node (lf 8929188018558074372242) (lf 85222218137622) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727329169461) (lf 666610813397794830) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118209782145171) (lf 116556688949315) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288703145) (lf 8265096203806836424750) (lf 106115288703145) (lf 106115288703145)) (node (lf 5973385289) (lf 138004279394352) (lf 5973385289) (lf 5973385289)) (node (lf 3457297) (lf 828744798566613014) (lf 3457297) (lf 3457297))) (node (node (lf 18144022421519) (lf 954846692208443416) (lf 18144022421519) (lf 18144022421519)) (node (lf 96716463925156082222497824) (lf 918844283468480584) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 6376054815) (lf 1130538762373087342) (lf 6376054815) (lf 6376054815)) (node (lf 3293511) (lf 1108013059601661984) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204363) (lf 3539287) (lf 972867685371740196) (lf 1204363)) (node (lf 6509830175) (lf 1008898685977493532) (lf 6509830175) (lf 6509830175)) (node (lf 97926681115941660810297348) (lf 1008922873220038740) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876647) (lf 666607513789169672) (lf 876647) (lf 876647))) (node (node (lf 13624254603) (lf 864776894858919964) (lf 8707908145663846449220) (lf 13624254603)) (node (lf 11745452171) (lf 819742002056183838) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 1130538755796418572) (lf 13758980235) (lf 13758980235)) (node (lf 15638012073) (lf 639588118269378572) (lf 15638012073) (lf 15638012073))) (node (node (lf 46731190542357) (lf 98966986276916) (lf 46731190542357) (lf 46731190542357)) (node (lf 6936804533563976614036) (lf 7895990184446622285868) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510330671253) (lf 127553751547936) (lf 121510330671253) (lf 121510330671253)) (node (lf 974965) (lf 1044913185855242254) (lf 974965) (lf 974965))) (node (node (lf 18143619751945) (lf 702645113209454616) (lf 18143619751945) (lf 18143619751945)) (node (lf 1466539) (lf 7822338320538517733428) (lf 1466539) (lf 1466539)) (node (lf 778333) (lf 138001863278660) (lf 778333) (lf 778333)) (node (lf 3522847) (lf 1062931982679932950) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000343173) (lf 3195245) (lf 101160438923312) (lf 10000343173)) (node (lf 10773348927599370608674) (lf 7527082315773431414812) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 98531217821732469624815622) (lf 1130494775062216712) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 1098953083653980168) (lf 1876069) (lf 1876069))) (node (node (lf 112711552966797) (lf 864777994370547742) (lf 1062977062656868432) (lf 112711552966797)) (node (lf 130303739076749) (lf 1008893186406088734) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960629901) (lf 1062934733740933134) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906676909) (lf 1098955282677235724) (lf 15906676909) (lf 15906676909))) (node (node (lf 99516339626117) (lf 954868679756505152) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669479) (lf 900814491930394668) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511405016791359471638) (lf 1062939682415673380) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 860249) (lf 738671705165398036) (lf 860249) (lf 860249))) (node (node (lf 101715094462601) (lf 6715398552731947221016) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559221) (lf 7896107283534492270646) (lf 12953559221) (lf 12953559221)) (node (lf 1728715) (lf 1062958374113345606) (lf 1728715) (lf 1728715)) (node (lf 3375413) (lf 118753161773088) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4764852231) (lf 3359103) (lf 134148203872304) (lf 4764852231)) (node (lf 10846928735012479320070) (lf 7527172387765978988572) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120453641) (lf 1130533257969762312) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676933) (lf 7305739390291907379208) (lf 15906676933) (lf 15906676933))) (node (node (lf 2214715405) (lf 117660831776854) (lf 2214715405) (lf 2214715405)) (node (lf 131403384938639) (lf 918833291304992820) (lf 131403384938639) (lf 131403384938639)) (node (lf 130856783495310) (lf 1130533258775068692) (lf 130856783495310) (lf 130856783495310)) (node (lf 1949928) (lf 8707691942095406694412) (lf 1949928) (lf 1949928))) (node (node (lf 84023517546408279848181766) (lf 109959619084355) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3825655833) (lf 7896026214343152943150) (lf 3825655833) (lf 3825655833)) (node (lf 9076798001593970114710) (lf 1130538757541249062) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1024097) (lf 882786896194338836) (lf 1024097) (lf 1024097))) (node (node (lf 85837127537679366701088780) (lf 7527136356769936703512) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12953575607) (lf 7822338327135587500096) (lf 12953575607) (lf 12953575607)) (node (lf 8389369885) (lf 1130531064315183192) (lf 8389369885) (lf 8389369885)) (node (lf 3408193) (lf 1044943972181000224) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4899151881) (lf 954852741401444376) (lf 1044936275599687736) (lf 4899151881)) (node (lf 128105521160359) (lf 85770363699228) (lf 128105521160359) (lf 128105521160359)) (node (lf 119310502125765) (lf 137998104920076) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040927463) (lf 972852292208951304) (lf 16040927463) (lf 16040927463))) (node (node (lf 5436088329) (lf 107213927448620) (lf 5436088329) (lf 5436088329)) (node (lf 16308920467) (lf 963880282695057480) (lf 16308920467) (lf 16308920467)) (node (lf 64327403610133) (lf 1130533258909286422) (lf 64327403610133) (lf 64327403610133)) (node (lf 1103514964915290292) (lf 9002686725987477143566) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 6715326495144419672198) (lf 117656200593475) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 864792845495992472) (lf 1008901982364893230) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 5973286937) (lf 134150821412912) (lf 5973286937) (lf 5973286937)) (node (lf 3277079) (lf 1044917583901622294) (lf 3277079) (lf 3277079))) (node (node (lf 86441664369572614550798350) (lf 963853891597418520) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12953567420) (lf 954873080621727816) (lf 12953567420) (lf 12953567420)) (node (lf 15101321375) (lf 630578717843881992) (lf 15101321375) (lf 15101321375)) (node (lf 3375437) (lf 747687701318516772) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 286725) (lf 3211601) (lf 90165322580004) (lf 286725)) (node (lf 999903581552459926) (lf 7084261378811794538524) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 614467) (lf 109959619510344) (lf 614467) (lf 614467)) (node (lf 6510288977) (lf 9076428662987640897544) (lf 6510288977) (lf 6510288977))) (node (node (lf 110511187370117) (lf 83571205759000) (lf 8560181070686570725444) (lf 110511187370117)) (node (lf 128105521160329) (lf 7084324430306089467934) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595147913) (lf 891797947766325260) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911047) (lf 8560262102494514708488) (lf 16040911047) (lf 16040911047))) (node (node (lf 10035389090458612367368) (lf 1008901984982138926) (lf 10035389090458612367368) (lf 10035389090458612367368)) (node (lf 64325255864357) (lf 963882481718313036) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311307530437) (lf 137999849668640) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523800631) (lf 891790796242812942) (lf 8523800631) (lf 8523800631))) (node (node (lf 7896026205551422750854) (lf 123153758814275) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 417835) (lf 7822239241346715402292) (lf 417835) (lf 417835)) (node (lf 123709622509769) (lf 1130512370469748792) (lf 123709622509769) (lf 123709622509769)) (node (lf 3375389) (lf 747680004737122326) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3539291) (lf 1107975676206120996) (lf 7158066364012550996100)) (node (lf 6509830173) (lf 7379472334386467536924) (lf 6509830173) (lf 6509830173)) (node (lf 125908377247941) (lf 123153759043680) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876131) (lf 675614714117668872) (lf 1876131) (lf 1876131))) (node (node (lf 42333143932939) (lf 954848888547205148) (lf 1044943972181082182) (lf 42333143932939)) (node (lf 26941055082509) (lf 864777998329970718) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 1130494775464869902) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 675616913140924428) (lf 15906726059) (lf 15906726059))) (node (node (lf 86321931657363) (lf 900827140072210486) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857885867424645268) (lf 8264952087519248678956) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9002984002601856041108) (lf 135250333057056) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 974937) (lf 882783597659455502) (lf 974937) (lf 974937))) (node (node (lf 48932092846101) (lf 810740302104395800) (lf 48932092846101) (lf 48932092846101)) (node (lf 2056347) (lf 954862085371232308) (lf 2056347) (lf 2056347)) (node (lf 1007699) (lf 1062957274601717828) (lf 1007699) (lf 1007699)) (node (lf 3309861) (lf 90163174998048) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 1107986671322202160) (lf 13221601413)) (node (lf 125905692598437) (lf 7084369465202851627036) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023060679) (lf 882790748243132424) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852630117) (lf 9002749773083725561864) (lf 7852630117) (lf 7852630117))) (node (node (lf 7527046286980775231620) (lf 89620801880094) (lf 1108015258624950352) (lf 7527046286980775231620)) (node (lf 8707709974640019669132) (lf 954857690277511212) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854107422429315212) (lf 1130494775867523092) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1648386740300103782) (lf 9002749775282748817420) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 7822230220957885309074) (lf 105564056027200) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 7010591510958326464662) (lf 8265105209906579554348) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415303) (lf 882796796832153638) (lf 135804250415303) (lf 135804250415303)) (node (lf 1040507) (lf 972858889278324756) (lf 1040507) (lf 1040507))) (node (node (lf 119309428007049) (lf 6715425574329711493144) (lf 119309428007049) (lf 119309428007049)) (node (lf 12684992669) (lf 918834387998048310) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956932425629850) (lf 118757658394704) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3408183) (lf 101160438923296) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10134560903) (lf 702645109250031640) (lf 1099005860212703280) (lf 10134560903)) (node (lf 100616656707719) (lf 7822338307344378200092) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729796874309) (lf 1107970729612066824) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892455) (lf 7969876220142187741192) (lf 1892455) (lf 1892455))) (node (node (lf 5435940873) (lf 13087604862) (lf 5435940873) (lf 5435940873)) (node (lf 1071961176664227982) (lf 900819992307105846) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1513262256791060552) (lf 137998775877654) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16577880243) (lf 972854491232206860) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615985504407) (lf 112163273277516) (lf 100615985504407) (lf 100615985504407)) (node (lf 11511056563710617616408) (lf 7822284274044454305838) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 53332287348809) (lf 108862053597232) (lf 53332287348809) (lf 53332287348809)) (node (lf 3350935) (lf 1062930883168305172) (lf 3350935) (lf 3350935))) (node (node (lf 121508719730829) (lf 7822320290746845429784) (lf 121508719730829) (lf 121508719730829)) (node (lf 12819226783) (lf 954868682575216704) (lf 12819226783) (lf 12819226783)) (node (lf 14832803997) (lf 1130533264412213352) (lf 14832803997) (lf 14832803997)) (node (lf 3260741) (lf 129749620490272) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204357) (lf 3424597) (lf 1071946878650023972) (lf 1204357)) (node (lf 2214846493) (lf 711654511487467548) (lf 2214846493) (lf 2214846493)) (node (lf 1663171) (lf 963882478899740748) (lf 1663171) (lf 1663171)) (node (lf 123709958095064) (lf 639585917098639368) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 900803497552822404) (lf 92369916755996) (lf 972885277557784644) (lf 900803497552822404)) (node (lf 1044936279962468488) (lf 7084360459103108497438) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128107668906121) (lf 1044920335097200652) (lf 128107668906121) (lf 128107668906121)) (node (lf 15503777959) (lf 9003056017858387312648) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013707411) (lf 864790088998453300) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337380) (lf 116559507849300) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 117112149942421) (lf 138001057775648) (lf 117112149942421) (lf 117112149942421)) (node (lf 135805189939383) (lf 1107963581577822222) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 31337759301653) (lf 13087260796) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548459) (lf 7822284277342989189172) (lf 1548459) (lf 1548459)) (node (lf 123709622493337) (lf 1130531062167699512) (lf 123709622493337) (lf 123709622493337)) (node (lf 3490077) (lf 828744798566744086) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 1098969576328527910) (lf 4630585349)) (node (lf 303139) (lf 774704906136551452) (lf 303139) (lf 303139)) (node (lf 8412634141899923931268) (lf 698139315229851656) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 74770012176392) (lf 1892515) (lf 1892515))) (node (node (lf 42334217805837) (lf 85770363232284) (lf 8560262136579375169606) (lf 42334217805837)) (node (lf 90671650296583557193433100) (lf 918821193858514974) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344237589254090412032012) (lf 1130511268139532302) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429788191944845590604) (lf 828739301008474124) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 117108525670547) (lf 100066497904694) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424767508503) (lf 7527136367765052981292) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254343) (lf 882795697320525860) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986683961) (lf 1044913185855504398) (lf 7986683961) (lf 7986683961))) (node (node (lf 84628054144109948558278664) (lf 1008898685709058072) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 8389140541) (lf 1008905281033994292) (lf 8389140541) (lf 8389140541)) (node (lf 1810635) (lf 1130537660042870852) (lf 1810635) (lf 1810635)) (node (lf 3260711) (lf 1107975676205760544) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7231862348606289805445) (lf 3449251) (lf 1098986069003108400) (lf 7231862348606289805445)) (node (lf 125906229502117) (lf 819740902544556060) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 85221278613512) (lf 1646665) (lf 1646665)) (node (lf 7852564517) (lf 891787497708060680) (lf 7852564517) (lf 7852564517))) (node (node (lf 10671480971) (lf 94569275613228) (lf 9076897081329353392216) (lf 10671480971)) (node (lf 61026184060967) (lf 819750800967778350) (lf 61026184060967) (lf 61026184060967)) (node (lf 16040681615) (lf 1130511268542185492) (lf 16040681615) (lf 16040681615)) (node (lf 1958119) (lf 972854491231944716) (lf 1958119) (lf 1958119))) (node (node (lf 1237015) (lf 107215269642304) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 1008900882987483180) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164759) (lf 91269867634726) (lf 135804116164759) (lf 135804116164759)) (node (lf 114852565098911132447113276) (lf 1107966880112705556) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1286299) (lf 7822230218754297856024) (lf 1286299) (lf 1286299)) (node (lf 4362592287) (lf 963870384271835190) (lf 4362592287) (lf 4362592287)) (node (lf 8389402717) (lf 129752774836304) (lf 8389402717) (lf 8389402717)) (node (lf 3277113) (lf 891820483057057824) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11208351879) (lf 810737553325326360) (lf 7305793459875714990136) (lf 11208351879)) (node (lf 8486285992611741450374) (lf 8265096193911231774748) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729259970569) (lf 1130484879725854732) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 9076680864566774104072) (lf 7047274535) (lf 7047274535))) (node (node (lf 2214699017) (lf 819749701120606252) (lf 2214699017) (lf 2214699017)) (node (lf 1369129474381430828) (lf 100066833449014) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16309215443) (lf 1130504671606538262) (lf 16309215443) (lf 16309215443)) (node (lf 8389566549) (lf 1098955282677628940) (lf 8389566549) (lf 8389566549))) (node (node (lf 118209782161559) (lf 1008922875703066708) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288719529) (lf 864786794422992942) (lf 106115288719529) (lf 106115288719529)) (node (lf 5973401625) (lf 118757658394672) (lf 5973401625) (lf 5973401625)) (node (lf 3293449) (lf 9076843000750429503508) (lf 3293449) (lf 3293449))) (node (node (lf 990895282651873420) (lf 918817895189413912) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362543153) (lf 1008911878103760960) (lf 4362543153) (lf 4362543153)) (node (lf 8523620447) (lf 1071986464089030764) (lf 8523620447) (lf 8523620447)) (node (lf 3211591) (lf 1098997064119549984) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204359) (lf 3408215) (lf 8707691955289546227748) (lf 1204359)) (node (lf 35736342749209) (lf 900812294920405020) (lf 35736342749209) (lf 35736342749209)) (node (lf 97926681115943860034904130) (lf 963886876812034132) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15101313240) (lf 8559928836122088685576) (lf 15101313240) (lf 15101313240))) (node (node (lf 900812294652502148) (lf 783715955829489692) (lf 1107993268392165444) (lf 900812294652502148)) (node (lf 11745468587) (lf 7379517371482252951582) (lf 11745468587) (lf 11745468587)) (node (lf 1044953874296258696) (lf 1130534357749841932) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15638257833) (lf 9076897037348888281096) (lf 15638257833) (lf 15638257833))) (node (node (lf 7748434236364146507923) (lf 963869282075697204) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025317) (lf 123156577615968) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311307415701) (lf 138001997414432) (lf 119311307415701) (lf 119311307415701)) (node (lf 1112522164304265398) (lf 828740400520232974) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 31337759301641) (lf 7379400274593406222360) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564843) (lf 7822320306140008218676) (lf 1564843) (lf 1564843)) (node (lf 977398781112287384) (lf 1130538758749208632) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3440927) (lf 1107967979624464406) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630683653) (lf 3178857) (lf 1062940778772955174) (lf 4630683653)) (node (lf 1400995) (lf 6715425576528734748700) (lf 1400995) (lf 1400995)) (node (lf 12027736550504451858498) (lf 137997836353544) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1990851) (lf 74772159660040) (lf 1990851) (lf 1990851))) (node (node (lf 95118293049477) (lf 810737553727979550) (lf 1062968266563715152) (lf 95118293049477)) (node (lf 130303739125901) (lf 963857189998084126) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306960629957) (lf 137998239399950) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726061) (lf 972854491231813644) (lf 15906726061) (lf 15906726061))) (node (node (lf 99516071190661) (lf 900827140743299136) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107957927) (lf 7527172396562072010796) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151174) (lf 137999715794980) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852597337) (lf 9076897040647423164430) (lf 7852597337) (lf 7852597337))) (node (node (lf 84122774184073) (lf 7822194189957278826520) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094009373) (lf 864791192335286326) (lf 4094009373) (lf 4094009373)) (node (lf 1827019) (lf 1130522267014070342) (lf 1827019) (lf 1827019)) (node (lf 3457325) (lf 101158828245024) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2617319431) (lf 3441021) (lf 118753162035248) (lf 2617319431)) (node (lf 8412526037914533249156) (lf 8265006121918684200988) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 40136939708425) (lf 1044920334828765192) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241477) (lf 1098953083654111240) (lf 15638241477) (lf 15638241477))) (node (node (lf 11745353871) (lf 109964250382408) (lf 11745353871) (lf 11745353871)) (node (lf 96218744414351) (lf 1008901985317683246) (lf 96218744414351) (lf 96218744414351)) (node (lf 122059348295822) (lf 1130522263658627092) (lf 122059348295822) (lf 122059348295822)) (node (lf 15973843176) (lf 1107962482066325516) (lf 15973843176) (lf 15973843176))) (node (node (lf 47832447049751) (lf 963880284506996808) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772813337) (lf 7084369475098456277038) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798002144061571222) (lf 1062940781927301158) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523849825) (lf 972858889278455828) (lf 8523849825) (lf 8523849825))) (node (node (lf 1286173) (lf 7084369463003828371480) (lf 1286173) (lf 1286173)) (node (lf 4228243487) (lf 8265042170506912530496) (lf 4228243487) (lf 4228243487)) (node (lf 6241820701) (lf 138005084799056) (lf 6241820701) (lf 6241820701)) (node (lf 3522875) (lf 1098986069003108384) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13356032135) (lf 878307490654584856) (lf 891813886658396216) (lf 13356032135)) (node (lf 92919941079177) (lf 963856090620674076) (lf 92919941079177) (lf 92919941079177)) (node (lf 57730333745161) (lf 747682759690207244) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798663) (lf 8707754990291166740488) (lf 7986798663) (lf 7986798663))) (node (node (lf 5436088333) (lf 918841537910636588) (lf 5436088333) (lf 5436088333)) (node (lf 12148170899) (lf 105564391587904) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 137998776270870) (lf 1744981) (lf 1744981)) (node (lf 134706416615636) (lf 666610815545278478) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 100615985488007) (lf 117658683932758) (lf 100615985488007) (lf 100615985488007)) (node (lf 106115288703129) (lf 8265105211006091182126) (lf 106115288703129) (lf 106115288703129)) (node (lf 5973385241) (lf 129752774836272) (lf 5973385241) (lf 5973385241)) (node (lf 3195157) (lf 891795194289324054) (lf 3195157) (lf 3195157))) (node (node (lf 86440483642843358226989070) (lf 954846692342661144) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 106115624304824) (lf 918844283602698312) (lf 106115624304824) (lf 106115624304824)) (node (lf 8523603999) (lf 1130538762775740532) (lf 8523603999) (lf 8523603999)) (node (lf 3342663) (lf 1108015258624950304) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335435) (lf 3178841) (lf 1044925280483409956) (lf 1335435)) (node (lf 2214830105) (lf 92369446731804) (lf 2214830105) (lf 2214830105)) (node (lf 97926681115943859833552900) (lf 116556689277012) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106994141370981130044981282) (lf 666607514862911496) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476787339) (lf 878307490923020316) (lf 9003056050843736145988) (lf 11476787339)) (node (lf 15772016811) (lf 7527136360068471586846) (lf 15772016811) (lf 15772016811)) (node (lf 1925323) (lf 1130485979371716622) (lf 1925323) (lf 1925323)) (node (lf 1049465172316979368) (lf 666609712812425228) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 46732801155093) (lf 98964502765620) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759972) (lf 8264925065921484406828) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470204565) (lf 138004279394336) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986913385) (lf 1098956382188994574) (lf 7986913385) (lf 7986913385))) (node (node (lf 31338296188949) (lf 7084261376612771282968) (lf 31338296188949) (lf 31338296188949)) (node (lf 1466523) (lf 918833288352202804) (lf 1466523) (lf 1466523)) (node (lf 1007709) (lf 972885282054144068) (lf 1007709) (lf 1007709)) (node (lf 3178789) (lf 1107967979624726550) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074084997) (lf 3244397) (lf 972878680487821360) (lf 11074084997)) (node (lf 10773348923200854310916) (lf 7822230220953321111580) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12027736550504384708614) (lf 85221278351368) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315726437) (lf 1107960283042938888) (lf 7315726437) (lf 7315726437))) (node (node (lf 774704907278172292) (lf 900806791725080606) (lf 1099005860212703312) (lf 774704907278172292)) (node (lf 846771849111306380) (lf 86869875327006) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1062970472097464516) (lf 1130537656418992142) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15906480301) (lf 1107962482066194444) (lf 15906480301) (lf 15906480301))) (node (node (lf 117108525670533) (lf 954870336271843392) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669463) (lf 7822338316140471222316) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215052822) (lf 1098968479434702884) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 860217) (lf 81367081943060) (lf 860217) (lf 860217))) (node (node (lf 119307280507017) (lf 7084333434206809341976) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953559213) (lf 8265042165009354391606) (lf 12953559213) (lf 12953559213)) (node (lf 2056403) (lf 1130533262130511942) (lf 2056403) (lf 2056403)) (node (lf 3391797) (lf 127550328537120) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2617434119) (lf 3383707) (lf 135247849717808) (lf 2617434119)) (node (lf 10847144912193109418018) (lf 7822320292945868685340) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57730333745223) (lf 1071941932593037320) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676901) (lf 828737103596027912) (lf 15906676901) (lf 15906676901))) (node (node (lf 3288457229) (lf 123156577935456) (lf 3288457229) (lf 3288457229)) (node (lf 855780147877691534) (lf 954862088324022324) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1071978770662473870) (lf 1071941933398343700) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1933544) (lf 9002839847275296391180) (lf 1933544) (lf 1933544))) (node (node (lf 87421443301523) (lf 109964250038344) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953542169) (lf 8264961095818015064110) (lf 35737953542169) (lf 35737953542169)) (node (lf 1777753) (lf 101165472088112) (lf 1777753) (lf 1777753)) (node (lf 1024065) (lf 8560172037099036901396) (lf 1024065) (lf 1024065))) (node (node (lf 85837127663781805736280084) (lf 7822284261949826400280) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953575599) (lf 918839885421969472) (lf 12953575599) (lf 12953575599)) (node (lf 15101305045) (lf 1130533263338471512) (lf 15101305045) (lf 15101305045)) (node (lf 3547567) (lf 1098987168514752544) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205143286557491204) (lf 954846689523949592) (lf 1062950674377605176) (lf 9740205143286557491204)) (node (lf 128104447402121) (lf 864783498035593246) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147973) (lf 828747552983023628) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577798375) (lf 1044909887320621064) (lf 16577798375) (lf 16577798375))) (node (node (lf 5436219401) (lf 94568939765804) (lf 5436219401) (lf 5436219401)) (node (lf 8929043885775664726162) (lf 1008916278968844360) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135043605) (lf 1130534358420930582) (lf 64327135043605) (lf 64327135043605)) (node (lf 1103514964915290292) (lf 9076473702282449567758) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7895918115861830975622) (lf 123156242071648) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 833265998702641304) (lf 1008901982499110958) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 103971162662587912732344344) (lf 138005084799024) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3375385) (lf 1062931982679539734) (lf 3375385) (lf 3375385))) (node (node (lf 86441664369572064459407374) (lf 1008889887736987672) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953567416) (lf 963880279742267464) (lf 12953567416) (lf 12953567416)) (node (lf 1827031) (lf 6789032397843495747592) (lf 1827031) (lf 1827031)) (node (lf 3391821) (lf 747687703466000420) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 972867685371478052) (lf 77978150488493595035746308)) (node (lf 999903581552459918) (lf 7526983236581629083676) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 680003) (lf 8265096220299510841420) (lf 680003) (lf 680003)) (node (lf 53332287299617) (lf 5460875831733246869512) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 110512261111941) (lf 89620399243288) (lf 8707755023276515573828) (lf 110512261111941)) (node (lf 828755251310133384) (lf 8264916051025648255006) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128107668906181) (lf 1130512367516958732) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911015) (lf 8707836055084459556872) (lf 16040911015) (lf 16040911015))) (node (node (lf 1204243) (lf 95668451377198) (lf 1204243) (lf 1204243)) (node (lf 64325255864341) (lf 112161461338188) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704738771155) (lf 10402267168) (lf 134704738771155) (lf 134704738771155)) (node (lf 7986667575) (lf 78070694543374) (lf 7986667575) (lf 7986667575))) (node (node (lf 1253401) (lf 123158389571680) (lf 1253401) (lf 1253401)) (node (lf 94905178124558540946620442) (lf 8264961099116549947444) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123709622509721) (lf 101165472284728) (lf 123709622509721) (lf 123709622509721)) (node (lf 3391773) (lf 8560036930209727168534) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3318163) (lf 8707908128071660404772) (lf 1089541)) (node (lf 4362346521) (lf 7527046286976412385308) (lf 4362346521) (lf 4362346521)) (node (lf 117111747289221) (lf 698134917183275016) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925351) (lf 675614716265152520) (lf 1925351) (lf 1925351))) (node (node (lf 3020136461) (lf 1008895937198424092) (lf 1062958370958999622) (lf 3020136461)) (node (lf 59926672416805) (lf 900806795214782494) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162573) (lf 85221681004558) (lf 59928820162573) (lf 59928820162573)) (node (lf 9224444023324234301610) (lf 675616915288408076) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516071190675) (lf 963870381587324982) (lf 99516071190675) (lf 99516071190675)) (node (lf 1499191) (lf 7896026213243641315372) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 138005219033120) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 974905) (lf 8707745986390446866446) (lf 974905) (lf 974905))) (node (node (lf 48930482233353) (lf 864783497632940056) (lf 48930482233353) (lf 48930482233353)) (node (lf 9224227824150015983770) (lf 954862085505450036) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 104576584825608356753915930) (lf 1130533261996294212) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3326245) (lf 90165322481696) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074183301) (lf 3342703) (lf 891820483057057840) (lf 11074183301)) (node (lf 99517145063557) (lf 7822239228152575868956) (lf 99517145063557) (lf 99517145063557)) (node (lf 15503909063) (lf 1130511267736879112) (lf 15503909063) (lf 15503909063)) (node (lf 7315693637) (lf 8707610875103090622472) (lf 7315693637) (lf 7315693637))) (node (node (lf 918828892453707908) (lf 86869740642334) (lf 1108019656671526992) (lf 918828892453707908)) (node (lf 1062952877763625100) (lf 963864889532268588) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1062970472097415308) (lf 85222083657748) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1648378493627318318) (lf 747674509326467084) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 7822230218758660702340) (lf 105561438314560) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361651925158) (lf 963864886579478572) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441649815) (lf 1130511269750145062) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056435) (lf 1044916484389994516) (lf 2056435) (lf 2056435))) (node (node (lf 972878684850667656) (lf 7084360455804573614104) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564735) (lf 8265096208204882935862) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 138003205521488) (lf 1810525) (lf 1810525)) (node (lf 3424567) (lf 972878680487821344) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208302727) (lf 92369916723224) (lf 1108013059601662000) (lf 11208302727)) (node (lf 100617059360903) (lf 7896125283639350624284) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120437257) (lf 1130538755527983112) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449944167) (lf 8560172030501967134728) (lf 7449944167) (lf 7449944167))) (node (node (lf 3288604687) (lf 783720904101576748) (lf 3288604687) (lf 3288604687)) (node (lf 3288719405) (lf 918834390816620598) (lf 3288719405) (lf 3288719405)) (node (lf 5839167571) (lf 1130494776001740822) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056519836713138) (lf 1044912086343876620) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118208171548823) (lf 112158642372675) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115288719541) (lf 7896071250339426730030) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510288983) (lf 138001997414448) (lf 6510288983) (lf 6510288983)) (node (lf 3449251) (lf 1098959680724140052) (lf 3449251) (lf 3449251))) (node (node (lf 846763051944411276) (lf 8265042148516679974936) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 864796144030826654) (lf 963875881695756352) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832738461) (lf 1130534363923857512) (lf 14832738461) (lf 14832738461)) (node (lf 3293509) (lf 130849266335776) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335429) (lf 3473749) (lf 1098968476816900132) (lf 1335429)) (node (lf 35736342749213) (lf 774711505353801756) (lf 35736342749213) (lf 35736342749213)) (node (lf 1728707) (lf 1008918475039309900) (lf 1728707) (lf 1728707)) (node (lf 123709958095064) (lf 6789041405042750504968) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 900812293645844612) (lf 774708756574732316) (lf 1044942872669454404) (lf 900812293645844612)) (node (lf 1044936279962452104) (lf 7822230222052832739358) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1044953874296258756) (lf 1130531059214909452) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1908841) (lf 9076842994153359736840) (lf 1908841) (lf 1908841))) (node (node (lf 14161191059) (lf 900818886352986164) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 116559507865684) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134705007239381) (lf 107762541953056) (lf 134705007239381) (lf 134705007239381)) (node (lf 135805928259798) (lf 738668407435853838) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 48929945346069) (lf 5829873772398985314328) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548443) (lf 8265006135112823734324) (lf 1548443) (lf 1548443)) (node (lf 119311307448473) (lf 1130533261190987832) (lf 119311307448473) (lf 119311307448473)) (node (lf 3522845) (lf 82468741185558) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483134469) (lf 3162467) (lf 1107976775717486630) (lf 2483134469)) (node (lf 319523) (lf 774704906270769180) (lf 319523) (lf 319523)) (node (lf 8412670170696942895236) (lf 1130484879457419272) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 828737101985218568) (lf 1990891) (lf 1990891))) (node (node (lf 95118293049483) (lf 92369916772382) (lf 8707908146763358076998) (lf 95118293049483)) (node (lf 90673421238059478307651596) (lf 954849990743326750) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886871749) (lf 891797947900542990) (lf 130305886871749) (lf 130305886871749)) (node (lf 13429720636300764741676) (lf 882782497342226444) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 86321931657349) (lf 100064014393398) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424633159703) (lf 8265006130714777223212) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106488855) (lf 891802896575283236) (lf 48934106488855) (lf 48934106488855)) (node (lf 958569) (lf 1062927584633421838) (lf 958569) (lf 958569))) (node (node (lf 84628054252200188107210772) (lf 92369178296344) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4094074925) (lf 98964503232564) (lf 4094074925) (lf 4094074925)) (node (lf 2056413) (lf 1130538759554515012) (lf 2056413) (lf 2056413)) (node (lf 3309863) (lf 91264834125856) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3187075) (lf 108857020432432) (lf 1105927)) (node (lf 6641602578041397330052) (lf 7379562406379015110684) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535120453701) (lf 137997836746760) (lf 44535120453701) (lf 44535120453701)) (node (lf 6778560549) (lf 74772159791112) (lf 6778560549) (lf 6778560549))) (node (node (lf 11745222795) (lf 95668787241006) (lf 8781713156148537688168) (lf 11745222795)) (node (lf 61026184060943) (lf 864786797241565230) (lf 61026184060943) (lf 61026184060943)) (node (lf 14966907023) (lf 1130512368053829652) (lf 14966907023) (lf 14966907023)) (node (lf 16040911023) (lf 1044912086343614476) (lf 16040911023) (lf 16040911023))) (node (node (lf 30238650343447) (lf 918844280247222339) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653868811560468630) (lf 94566456721452) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116066455) (lf 137999850012710) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800687) (lf 738671705970737172) (lf 8523800687) (lf 8523800687))) (node (node (lf 1302683) (lf 8264952076524132401176) (lf 1302683) (lf 1302683)) (node (lf 4228309039) (lf 1008906380411404342) (lf 4228309039) (lf 4228309039)) (node (lf 6510321693) (lf 138004547862608) (lf 6510321693) (lf 6510321693)) (node (lf 3359035) (lf 107757508788256) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355835527) (lf 819744752580083736) (lf 882806687403638840) (lf 13355835527)) (node (lf 8486322021408760414342) (lf 954848891231698972) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57730333810761) (lf 85221546655756) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986864231) (lf 891787498379329544) (lf 7986864231) (lf 7986864231))) (node (node (lf 3288440841) (lf 878307491996762156) (lf 3288440841) (lf 3288440841)) (node (lf 1466419) (lf 954868685393788992) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 1130511268676403222) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 1107962482066587660) (lf 8389566517) (lf 8389566517))) (node (node (lf 100615985488019) (lf 116559172304980) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288719513) (lf 8265042160611307880494) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510288981) (lf 138003205521456) (lf 6510288981) (lf 6510288981)) (node (lf 3326217) (lf 9076897043945958047764) (lf 3326217) (lf 3326217))) (node (node (lf 8117414155484147122316) (lf 918817895323631640) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362543137) (lf 105561572999232) (lf 4362543137) (lf 4362543137)) (node (lf 6510338079) (lf 1130534364192292972) (lf 6510338079) (lf 6510338079)) (node (lf 3227975) (lf 1108004263508508704) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 882795692287361060) (lf 1335431)) (node (lf 53328528793625) (lf 954855490448949276) (lf 53328528793625) (lf 53328528793625)) (node (lf 97926090784102505085681668) (lf 963886876946251860) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101296856) (lf 8707502788712033533960) (lf 15101296856) (lf 15101296856))) (node (node (lf 9597722763) (lf 878297595318222876) (lf 8560262135479863541828) (lf 9597722763)) (node (lf 11611234443) (lf 8264961087021922041886) (lf 11611234443) (lf 11611234443)) (node (lf 1044953874296242312) (lf 1098963530625744908) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15638241481) (lf 639588115048153100) (lf 15638241481) (lf 15638241481))) (node (node (lf 1220629) (lf 1008905283517022260) (lf 1220629) (lf 1220629)) (node (lf 134702591025301) (lf 123156577632352) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704738771093) (lf 10402529312) (lf 134704738771093) (lf 134704738771093)) (node (lf 135805122822326) (lf 78070694674446) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 48929945346057) (lf 8264843990133075312664) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564827) (lf 900818889842688052) (lf 1564827) (lf 1564827)) (node (lf 1008925627905540248) (lf 1130512371275055172) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3473695) (lf 828744800177422358) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630814725) (lf 3211625) (lf 9076770953051996094502) (lf 4630814725)) (node (lf 1466531) (lf 7084360458003596869660) (lf 1466531) (lf 1466531)) (node (lf 12027664485213765386246) (lf 738675560167014408) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1990819) (lf 1044909887320227848) (lf 1990819) (lf 1990819))) (node (node (lf 112710479093893) (lf 810734798842003486) (lf 1098997064119550032) (lf 112710479093893)) (node (lf 103915460010125) (lf 963857190132301854) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793800333) (lf 1130522263255973902) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307900154029) (lf 1044912086343483404) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117108257235077) (lf 918839882200670272) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015777091751) (lf 8265042159511796252716) (lf 105015777091751) (lf 105015777091751)) (node (lf 103366625961301253300994070) (lf 972867689868099620) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7852597305) (lf 8559964871516177481748) (lf 7852597305) (lf 7852597305))) (node (node (lf 101715094462613) (lf 774702707113295896) (lf 101715094462613) (lf 101715094462613)) (node (lf 8389107757) (lf 864791192469504054) (lf 8389107757) (lf 8389107757)) (node (lf 2056415) (lf 1044943975603830854) (lf 2056415) (lf 2056415)) (node (lf 3359023) (lf 107756703318048) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764803079) (lf 3473789) (lf 127550328799280) (lf 4764803079)) (node (lf 8412526040113556504708) (lf 864776898684125212) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852103) (lf 1130531058946473992) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638241445) (lf 1107960283043069960) (lf 15638241445) (lf 15638241445))) (node (node (lf 783713206178758790) (lf 112163273637964) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131403384971431) (lf 864790095776448564) (lf 131403384971431) (lf 131403384971431)) (node (lf 130855441318030) (lf 1130531059751780372) (lf 130855441318030) (lf 130855441318030)) (node (lf 15973843176) (lf 7231952416195958210572) (lf 15973843176) (lf 15973843176))) (node (node (lf 84023517438318590189256710) (lf 109959484866627) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3825655861) (lf 7379517380278345973806) (lf 3825655861) (lf 3825655861)) (node (lf 9076770979996205891734) (lf 1130533259983028262) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1040481) (lf 1098959680723877908) (lf 1040481) (lf 1040481))) (node (node (lf 18143888187405) (lf 8264961083723387158552) (lf 18143888187405) (lf 18143888187405)) (node (lf 8523341871) (lf 900825486912454720) (lf 8523341871) (lf 8523341871)) (node (lf 8389369933) (lf 135250333057104) (lf 8389369933) (lf 8389369933)) (node (lf 3350935) (lf 1107993268392067104) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 900803493190197272) (lf 8560181064089500958776) (lf 1122313)) (node (lf 128104447402149) (lf 1008892086760243228) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135164195684672269221896) (lf 1130494775330652172) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7986798631) (lf 9002902895471056437256) (lf 7986798631) (lf 7986798631))) (node (node (lf 5436219405) (lf 963864884029186092) (lf 5436219405) (lf 5436219405)) (node (lf 12282388627) (lf 918844286421270600) (lf 12282388627) (lf 12282388627)) (node (lf 64327403610181) (lf 1130522263792844822) (lf 64327403610181) (lf 64327403610181)) (node (lf 134706416615604) (lf 675618012652552206) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 118208171532423) (lf 117656066375747) (lf 118208171532423) (lf 118208171532423)) (node (lf 101716973658265) (lf 963865986091106350) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510288969) (lf 138004547862576) (lf 6510288969) (lf 6510288969)) (node (lf 3277077) (lf 82468741054486) (lf 3277077) (lf 3277077))) (node (node (lf 86441664234464075638292494) (lf 8265105198911463276568) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 106115624304824) (lf 8265096218100487585864) (lf 106115624304824) (lf 106115624304824)) (node (lf 15101321431) (lf 5239505895649074839560) (lf 15101321431) (lf 15101321431)) (node (lf 3408201) (lf 1108016358136594464) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1597579) (lf 3359067) (lf 1062939679261327396) (lf 1597579)) (node (lf 35736342732825) (lf 6420241642551826022428) (lf 35736342732825) (lf 35736342732825)) (node (lf 117111747322053) (lf 1008923972597448790) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892581) (lf 666607517010395144) (lf 1892581) (lf 1892581))) (node (node (lf 13624270987) (lf 900805692213452828) (lf 9076843027138708570180) (lf 13624270987)) (node (lf 8633859947400709554314) (lf 7822284265248361283614) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1663115) (lf 85221680873486) (lf 1663115) (lf 1663115)) (node (lf 7449976939) (lf 666609713886167052) (lf 7449976939) (lf 7449976939))) (node (node (lf 46732801187861) (lf 864791188510081078) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424759956) (lf 783720901618548780) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834406084) (lf 129752774836256) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986913369) (lf 1107963581577953294) (lf 7986913369) (lf 7986913369))) (node (node (lf 48930482233365) (lf 8264852997332330070040) (lf 48930482233365) (lf 48930482233365)) (node (lf 2056371) (lf 918833288486420532) (lf 2056371) (lf 2056371)) (node (lf 778323) (lf 1130522266879852612) (lf 778323) (lf 778323)) (node (lf 3195173) (lf 8707908120375079010326) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221568645) (lf 3309933) (lf 1044936275599491120) (lf 13221568645)) (node (lf 10773348927598900822020) (lf 8264952078723155656732) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14430052551) (lf 137997836484616) (lf 14430052551) (lf 14430052551)) (node (lf 7852597349) (lf 738665108900970504) (lf 7852597349) (lf 7852597349))) (node (node (lf 918820095354028164) (lf 918821190502998046) (lf 1108013059601662032) (lf 918820095354028164)) (node (lf 1062952877763674276) (lf 783720904437121068) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 990904631520952460) (lf 1130538755930636302) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 130307497500845) (lf 738667307924226060) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117110136348821) (lf 963875879145463872) (lf 117110136348821) (lf 117110136348821)) (node (lf 135801968418967) (lf 7896125292435443646508) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038389123694614) (lf 91269867372582) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 729145) (lf 828743699054985236) (lf 729145) (lf 729145))) (node (node (lf 119309428007063) (lf 8264925054926368129048) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953559197) (lf 900819989354315830) (lf 12953559197) (lf 12953559197)) (node (lf 1728667) (lf 1130534361642156102) (lf 1728667) (lf 1728667)) (node (lf 3424565) (lf 129749620228128) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4764917767) (lf 3441023) (lf 1044953867785797680) (lf 4764917767)) (node (lf 10847144907794593103878) (lf 8265042150715703230492) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166964745) (lf 1130534357481406472) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547845) (lf 9002839845076273135624) (lf 16443547845) (lf 16443547845))) (node (node (lf 5435940877) (lf 11275624572) (lf 5435940877) (lf 5435940877)) (node (lf 1071961176664260774) (lf 1008905283852566580) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5436448841) (lf 1130537656821645332) (lf 5436448841) (lf 5436448841)) (node (lf 7986913395) (lf 882782498147827724) (lf 7986913395) (lf 7986913395))) (node (node (lf 100615582834835) (lf 954875276826345539) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362543157) (lf 819750798014988334) (lf 4362543157) (lf 4362543157)) (node (lf 48934106603593) (lf 138001057775664) (lf 48934106603593) (lf 48934106603593)) (node (lf 794689) (lf 891794095449096212) (lf 794689) (lf 794689))) (node (node (lf 85837127663781805736280076) (lf 8265006119719660945432) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953575583) (lf 918839885556187200) (lf 12953575583) (lf 12953575583)) (node (lf 15101305037) (lf 1130537661385048152) (lf 15101305037) (lf 15101305037)) (node (lf 3178821) (lf 1107994367903711264) (lf 3178821) (lf 3178821)))) (node (node (node (lf 92919001325703) (lf 963853888912908312) (lf 1107986671322398776) (lf 92919001325703)) (node (lf 101716168319113) (lf 963862689837924382) (lf 101716168319113) (lf 101716168319113)) (node (lf 110514274869385) (lf 1130504670935449612) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257863) (lf 1062924286098538504) (lf 15638257863) (lf 15638257863))) (node (node (lf 5436219425) (lf 107213927465004) (lf 5436219425) (lf 5436219425)) (node (lf 1482805) (lf 109962438082632) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632900) (lf 1130537656955863062) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 134705476960436) (lf 738668406630514702) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 7896026205551489900690) (lf 123153624596547) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 864792845361676440) (lf 95665968349230) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 123709622509781) (lf 135250333057072) (lf 123709622509781) (lf 123709622509781)) (node (lf 3408153) (lf 1107967979624333334) (lf 3408153) (lf 3408153))) (node (node (lf 122608365592719) (lf 1008889887871205400) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953551032) (lf 963880279876485192) (lf 12953551032) (lf 12953551032)) (node (lf 14967038111) (lf 7305541231908302716936) (lf 14967038111) (lf 14967038111)) (node (lf 3440973) (lf 828752495148138532) (lf 3440973) (lf 3440973)))))) (node (node (node (node (node (lf 1106053) (lf 3375445) (lf 1044925280483147812) (lf 1106053)) (node (lf 8191210140077751713934) (lf 7822131141761518780444) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1614019) (lf 954875279510765644) (lf 1614019) (lf 1614019)) (node (lf 6510223393) (lf 5534662808028219293704) (lf 6510223393) (lf 6510223393))) (node (node (lf 110512261243017) (lf 83571339976728) (lf 9002902928456405270596) (lf 110512261243017)) (node (lf 1044936279962468516) (lf 7084333437505344225310) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 119310502109321) (lf 85221547048972) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781959) (lf 9002983960264349253640) (lf 16577781959) (lf 16577781959))) (node (node (lf 1543675923) (lf 95668451393582) (lf 1543675923) (lf 1543675923)) (node (lf 64324987297813) (lf 112161461354572) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307530389) (lf 8254783520) (lf 119311307530389) (lf 119311307530389)) (node (lf 69826975031351) (lf 1044913185855111182) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 18143619768341) (lf 10939777148) (lf 18143619768341) (lf 18143619768341)) (node (lf 1564861) (lf 819754096549871668) (lf 1564861) (lf 1564861)) (node (lf 119311441666201) (lf 138001057972280) (lf 119311441666201) (lf 119311441666201)) (node (lf 3440925) (lf 9002758787979561713686) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409359877) (lf 3375457) (lf 828753594659766310) (lf 1409359877)) (node (lf 6509830169) (lf 7895981168451274506268) (lf 6509830169) (lf 6509830169)) (node (lf 8412670172896167502018) (lf 1130480481410842632) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990887) (lf 8707538817509052563464) (lf 1990887) (lf 1990887))) (node (node (lf 5167620109) (lf 89620667662364) (lf 1098987168514834502) (lf 5167620109)) (node (lf 59926672416781) (lf 900806795349000222) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928551661581) (lf 1130504671069667342) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 738667307118886924) (lf 1941613) (lf 1941613))) (node (node (lf 117108257235091) (lf 963877534855512118) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772698647) (lf 8264961094718503436332) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834291348) (lf 90170355744804) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986815065) (lf 891790796914212878) (lf 7986815065) (lf 7986815065))) (node (node (lf 48932092911641) (lf 900812294651969560) (lf 48932092911641) (lf 48932092911641)) (node (lf 4362575925) (lf 963869284625989684) (lf 4362575925) (lf 4362575925)) (node (lf 1827037) (lf 1071964473856475204) (lf 1827037) (lf 1827037)) (node (lf 3162407) (lf 1062939679260966944) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221666949) (lf 3482023) (lf 107757508788272) (lf 13221666949)) (node (lf 125906229469349) (lf 7896026204447548293148) (lf 125906229469349) (lf 125906229469349)) (node (lf 14430036103) (lf 891797947497889800) (lf 14430036103) (lf 14430036103)) (node (lf 7315693605) (lf 828737101985349640) (lf 7315693605) (lf 7315693605))) (node (node (lf 1171471) (lf 89620801896478) (lf 8707908156658962727000) (lf 1171471)) (node (lf 1433647) (lf 1008900885806055468) (lf 1433647) (lf 1433647)) (node (lf 16040681671) (lf 137998641790996) (lf 16040681671) (lf 16040681671)) (node (lf 1648386740300070958) (lf 828739301008605196) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 7822230220957683957892) (lf 105564056043584) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361651925142) (lf 963864886713696300) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415255) (lf 891803996086911014) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056427) (lf 1062930883167911956) (lf 2056427) (lf 2056427))) (node (node (lf 237595) (lf 7379508360984463310872) (lf 237595) (lf 237595)) (node (lf 4362592311) (lf 8265105215404137693238) (lf 4362592311) (lf 4362592311)) (node (lf 6510321749) (lf 127553751547984) (lf 6510321749) (lf 6510321749)) (node (lf 3506487) (lf 1098979471933243424) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355786375) (lf 774708756306296856) (lf 1108015258624950320) (lf 13355786375)) (node (lf 6715398561535624495238) (lf 918820094212669468) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57730333745221) (lf 698136016963354636) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986815079) (lf 8707745983091911983112) (lf 7986815079) (lf 7986815079))) (node (node (lf 5436088335) (lf 878297596391964716) (lf 5436088335) (lf 5436088335)) (node (lf 4362477615) (lf 963870387090407478) (lf 4362477615) (lf 4362477615)) (node (lf 14430150867) (lf 85222217875478) (lf 14430150867) (lf 14430150867)) (node (lf 2007157) (lf 1062926485121794060) (lf 2007157) (lf 2007157))) (node (node (lf 100615582834823) (lf 112163273293900) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107974313) (lf 8265006131814288850990) (lf 101717107974313) (lf 101717107974313)) (node (lf 53332287348761) (lf 10402529328) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178761) (lf 8707908119275567382548) (lf 3178761) (lf 3178761))) (node (node (lf 990878240020267148) (lf 900803496679899160) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1581121) (lf 963875881829974080) (lf 1581121) (lf 1581121)) (node (lf 1008927826794610844) (lf 1130537662458789992) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3342661) (lf 134148203872288) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3539285) (lf 1107975676205858852) (lf 1597573)) (node (lf 53328528793629) (lf 810740302372831260) (lf 53328528793629) (lf 53328528793629)) (node (lf 1613893) (lf 1008918475173527628) (lf 1613893) (lf 1613893)) (node (lf 123709958095064) (lf 639585919246123016) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 7379454317793297612932) (lf 774704902311346204) (lf 1062957271447371844) (lf 7379454317793297612932)) (node (lf 1400875) (lf 8264952079822667284510) (lf 1400875) (lf 1400875)) (node (lf 972888033719779464) (lf 1062934733606715404) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1621353597059760200) (lf 8781713103371979554824) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 12013723795) (lf 918833290969448500) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447589) (lf 117659019477078) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510599237781) (lf 138001863180320) (lf 121510599237781) (lf 121510599237781)) (node (lf 135805928259766) (lf 738668409583337486) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 18143619768329) (lf 6346382606463792283672) (lf 18143619768329) (lf 18143619768329)) (node (lf 2056381) (lf 864790092823658548) (lf 2056381) (lf 2056381)) (node (lf 123709622395033) (lf 1130534360702631992) (lf 123709622395033) (lf 123709622395033)) (node (lf 3359007) (lf 972859988790083606) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630618117) (lf 3195235) (lf 7969822193439333613606) (lf 4630618117)) (node (lf 1351843) (lf 7084333436405832597532) (lf 1351843) (lf 1351843)) (node (lf 8412670172895966150788) (lf 698140414741495816) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925315) (lf 882780298318970888) (lf 1925315) (lf 1925315))) (node (node (lf 112710479093899) (lf 878296495940796446) (lf 9003056051943247773766) (lf 112710479093899)) (node (lf 90673421238057828838834188) (lf 954849990877544478) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 112713566560397) (lf 1130512367651176462) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429788191944442740780) (lf 891789696731185164) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 99516339658901) (lf 107214598553654) (lf 99516339658901) (lf 99516339658901)) (node (lf 93694038668630720082395158) (lf 864785694777147436) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426915254295) (lf 1130512369127571492) (lf 65426915254295) (lf 65426915254295)) (node (lf 958553) (lf 1098956382189256718) (lf 958553) (lf 958553))) (node (node (lf 84628054252200188107210760) (lf 92369178312728) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094074909) (lf 7896071254737473241142) (lf 4094074909) (lf 4094074909)) (node (lf 1810587) (lf 108862053679174) (lf 1810587) (lf 1810587)) (node (lf 3326247) (lf 1098969576328445984) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1006706695) (lf 3219847) (lf 972886377069330480) (lf 1006706695)) (node (lf 8412526040113757855906) (lf 7527136358968959959068) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 48933166964805) (lf 972862740790706184) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906709733) (lf 972852292208689160) (lf 15906709733) (lf 15906709733))) (node (node (lf 10671480967) (lf 98967322124340) (lf 9003074085033454960744) (lf 10671480967)) (node (lf 61026049777679) (lf 918829992770109486) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040648847) (lf 85222083919892) (lf 16040648847) (lf 16040648847)) (node (lf 1958063) (lf 1062926485121531916) (lf 1958063) (lf 1958063))) (node (node (lf 47830836387863) (lf 954873077803057219) (lf 47830836387863) (lf 47830836387863)) (node (lf 1515577) (lf 8264952088618760306734) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571270) (lf 1130522264866586662) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 115457101795695841518534718) (lf 738671708118220820) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1269907) (lf 810731504132325400) (lf 1269907) (lf 1269907)) (node (lf 4228309023) (lf 1008906380545622070) (lf 4228309023) (lf 4228309023)) (node (lf 6241820749) (lf 130852286480464) (lf 6241820749) (lf 6241820749)) (node (lf 3391803) (lf 1044942872669356064) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208417415) (lf 864780748853870616) (lf 8560172056890246201400) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 954848891365916700) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852041) (lf 137998104789004) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449927751) (lf 7969885227341442498568) (lf 7449927751) (lf 7449927751))) (node (node (lf 5435924489) (lf 900814488306475052) (lf 5435924489) (lf 5435924489)) (node (lf 3691421747) (lf 1008911880922333248) (lf 3691421747) (lf 3691421747)) (node (lf 16309182611) (lf 1130512368188047382) (lf 16309182611) (lf 16309182611)) (node (lf 7852433461) (lf 9076897039547911536652) (lf 7852433461) (lf 7852433461))) (node (node (lf 118208171532435) (lf 116556554731587) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107875993) (lf 900815591307804718) (lf 101717107875993) (lf 101717107875993)) (node (lf 53332287332377) (lf 127553751547952) (lf 53332287332377) (lf 53332287332377)) (node (lf 3408145) (lf 82466593570838) (lf 3408145) (lf 3408145))) (node (node (lf 1302559) (lf 8265096191712208519192) (lf 1302559) (lf 1302559)) (node (lf 4362477601) (lf 7822338331533634011208) (lf 4362477601) (lf 4362477601)) (node (lf 8523604055) (lf 1130537662727225452) (lf 8523604055) (lf 8523604055)) (node (lf 3260743) (lf 1099005860212703264) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597575) (lf 3490135) (lf 891802891542118436) (lf 1597575)) (node (lf 4362346527) (lf 963862689703706652) (lf 4362346527) (lf 4362346527)) (node (lf 97926681079912863791333380) (lf 1008922873085821012) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843877) (lf 9002650693891923230728) (lf 843877) (lf 843877))) (node (node (lf 11476770955) (lf 819744752848519196) (lf 8707836088069808390212) (lf 11476770955)) (node (lf 15772000427) (lf 819742001921966110) (lf 15772000427) (lf 15772000427)) (node (lf 1679563) (lf 1130537656284774412) (lf 1679563) (lf 1679563)) (node (lf 15638241449) (lf 639588116121894924) (lf 15638241449) (lf 15638241449))) (node (node (lf 29139004497941) (lf 98966986260532) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322458773) (lf 11275321468) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705007206597) (lf 16844980256) (lf 134705007206597) (lf 134705007206597)) (node (lf 1112522164304265398) (lf 972855590743572494) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 48932092846103) (lf 702645113075236888) (lf 48932092846103) (lf 48932092846103)) (node (lf 2056383) (lf 900818889976905780) (lf 2056383) (lf 2056383)) (node (lf 1008925627771322520) (lf 107762542051396) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3490079) (lf 8707745990788493377558) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9463472261) (lf 3309929) (lf 8707908129171172032550) (lf 9463472261)) (node (lf 1351717) (lf 7379508363183486566428) (lf 1351717) (lf 1351717)) (node (lf 12027736542807803314182) (lf 747682759421771784) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8929278100447367282850) (lf 1062924286098145288) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112711552835717) (lf 819741998096760862) (lf 1108004263508508752) (lf 112711552835717)) (node (lf 130304812884133) (lf 1008893186271871006) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886822541) (lf 1130531059349127182) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676941) (lf 1062926485121400844) (lf 15906676941) (lf 15906676941))) (node (node (lf 117110136316053) (lf 918841539252813888) (lf 117110136316053) (lf 117110136316053)) (node (lf 101717107859607) (lf 900814491796176940) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151126) (lf 1044925283906158628) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852466233) (lf 8707538824106122330132) (lf 7852466233) (lf 7852466233))) (node (node (lf 119307280507029) (lf 774702707247513624) (lf 119307280507029) (lf 119307280507029)) (node (lf 8389107741) (lf 7527172402059630149686) (lf 8389107741) (lf 8389107741)) (node (lf 1826971) (lf 1130531063107223622) (lf 1826971) (lf 1826971)) (node (lf 3178801) (lf 5369102368) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2617368583) (lf 3539325) (lf 129749620490288) (lf 2617368583)) (node (lf 1368103) (lf 864776898818342940) (lf 1368103) (lf 1368103)) (node (lf 57729796874311) (lf 1062934733338279944) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443613413) (lf 7231952413996934955016) (lf 16443613413) (lf 16443613413))) (node (node (lf 1006739465) (lf 116561320149076) (lf 1006739465) (lf 1006739465)) (node (lf 131404458746023) (lf 900818892795478068) (lf 131404458746023) (lf 131404458746023)) (node (lf 130856783528078) (lf 1062934734143586324) (lf 130856783528078) (lf 130856783528078)) (node (lf 1949932) (lf 828739302619283468) (lf 1949932) (lf 1949932))) (node (node (lf 84023517546404981246148614) (lf 109964250021960) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362543159) (lf 7527091332868290822190) (lf 4362543159) (lf 4362543159)) (node (lf 9076798002144061472918) (lf 1130537658029604902) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1040449) (lf 7305793440084505690132) (lf 1040449) (lf 1040449))) (node (node (lf 85835946946058649289785356) (lf 819738703387082776) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8523341855) (lf 900825487046672448) (lf 8523341855) (lf 8523341855)) (node (lf 6241755165) (lf 138005219033168) (lf 6241755165) (lf 6241755165)) (node (lf 3375425) (lf 108857020432416) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4899020807) (lf 918817891968114712) (lf 972878680488017976) (lf 4899020807)) (node (lf 101716168335497) (lf 1008892086894460956) (lf 101716168335497) (lf 101716168335497)) (node (lf 99135754527527676485861384) (lf 85221546786828) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 6912794663) (lf 9076689871766028861448) (lf 6912794663) (lf 6912794663))) (node (node (lf 3288604681) (lf 94568939749420) (lf 3288604681) (lf 3288604681)) (node (lf 16308953267) (lf 954873083440300104) (lf 16308953267) (lf 16308953267)) (node (lf 48933972254741) (lf 1130531059885998102) (lf 48933972254741) (lf 48933972254741)) (node (lf 134706416484532) (lf 675618014800035854) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 118209782210711) (lf 117658683949142) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288604825) (lf 963865986225324078) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510288921) (lf 130852286480432) (lf 6510288921) (lf 6510288921)) (node (lf 3162391) (lf 972859988789952534) (lf 3162391) (lf 3162391))) (node (node (lf 86441664369572614550798358) (lf 963853891463200792) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115624304824) (lf 954873080487510088) (lf 106115624304824) (lf 106115624304824)) (node (lf 1843423) (lf 630578716770140168) (lf 1843423) (lf 1843423)) (node (lf 3457353) (lf 1108019656671526944) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1335443) (lf 3391835) (lf 1071946878650286116) (lf 1335443)) (node (lf 53328528777241) (lf 6641602571436743295004) (lf 53328528777241) (lf 53328528777241)) (node (lf 125907840344261) (lf 1008923972731666518) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990885) (lf 8707529810309797806088) (lf 1990885) (lf 1990885))) (node (node (lf 7453250302387237781643) (lf 918820090991370268) (lf 9076897070334237114436) (lf 7453250302387237781643)) (node (lf 1417261) (lf 8265006123018195828766) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 137998239006734) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 666609716033650700) (lf 16040960235) (lf 16040960235))) (node (node (lf 83418980732527781374738436) (lf 900819991971561526) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002839869819446395028) (lf 7527082324569524437036) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8117540287063797563540) (lf 138004547862560) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986913337) (lf 828740402130911246) (lf 7986913337) (lf 7986913337))) (node (node (lf 31337759285257) (lf 711652312329994264) (lf 31337759285257) (lf 31337759285257)) (node (lf 1400987) (lf 7896161325630509187124) (lf 1400987) (lf 1400987)) (node (lf 1007711) (lf 1044942876092203076) (lf 1007711) (lf 1007711)) (node (lf 3227941) (lf 9003056025554968707094) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000375941) (lf 3162479) (lf 1062950674377408560) (lf 10000375941)) (node (lf 99517413531813) (lf 810733703155580956) (lf 99517413531813) (lf 99517413531813)) (node (lf 15503794375) (lf 828747552714588168) (lf 15503794375) (lf 15503794375)) (node (lf 7047258181) (lf 738665111048454152) (lf 7047258181) (lf 7047258181))) (node (node (lf 918828891447050372) (lf 963857187447791646) (lf 1071986461069115472) (lf 918828891447050372)) (node (lf 1062944631225090188) (lf 864785697729937452) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062962225558880396) (lf 1130485979774369812) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1067481769849749676) (lf 6789140486433576091660) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 6641530511650192507012) (lf 963877535526600768) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802505322647) (lf 918828890439909420) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311441748167) (lf 137999849750566) (lf 119311441748167) (lf 119311441748167)) (node (lf 7047159865) (lf 882786895388737556) (lf 7047159865) (lf 7047159865))) (node (node (lf 101715094446217) (lf 783709906368053272) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685058221) (lf 900819989488533558) (lf 12685058221) (lf 12685058221)) (node (lf 2056395) (lf 1130537660177088582) (lf 2056395) (lf 2056395)) (node (lf 3506485) (lf 134148203610144) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4765048839) (lf 3506559) (lf 1098997064119550000) (lf 4765048839)) (node (lf 10847144912192639614982) (lf 900805695703154716) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259986953) (lf 1098963530357309448) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 7305793433487435923464) (lf 16443547813) (lf 16443547813))) (node (node (lf 2214715401) (lf 13087604860) (lf 2214715401) (lf 2214715401)) (node (lf 1071952929991475342) (lf 98967321804852) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6510223437) (lf 1130538756333289492) (lf 6510223437) (lf 6510223437)) (node (lf 16577896691) (lf 9076680866765797359628) (lf 16577896691) (lf 16577896691))) (node (node (lf 118207768879251) (lf 1008918473160097827) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825639449) (lf 819750798149206062) (lf 3825639449) (lf 3825639449)) (node (lf 5973401685) (lf 107762541953072) (lf 5973401685) (lf 5973401685)) (node (lf 3187075) (lf 8560181044298291658772) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663780156267462668) (lf 864774699660869656) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819292335) (lf 8265096213702441074752) (lf 12819292335) (lf 12819292335)) (node (lf 15101304989) (lf 1130538760896692312) (lf 15101304989) (lf 15101304989)) (node (lf 3195205) (lf 118753162035232) (lf 3195205) (lf 3195205)))) (node (node (node (lf 110512261111943) (lf 1008895936929988632) (lf 891820483728162884) (lf 110512261111943)) (node (lf 128105521160357) (lf 1008898686111711262) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107668906183) (lf 882790748511567884) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257831) (lf 1098953083654373384) (lf 15638257831) (lf 15638257831))) (node (node (lf 10035389081661311385608) (lf 900827139535339566) (lf 10035389081661311385608) (lf 10035389081661311385608)) (node (lf 64324987412517) (lf 109962438099016) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762089264516544363790356) (lf 1130538756467507222) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2023543) (lf 78068547059726) (lf 2023543) (lf 2023543))) (node (node (lf 7896026202252887867526) (lf 123158389555296) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 499763) (lf 7379517383576880857140) (lf 499763) (lf 499763)) (node (lf 119311441764553) (lf 138005219033136) (lf 119311441764553) (lf 119311441764553)) (node (lf 3424537) (lf 738672805482364950) (lf 3424537) (lf 3424537))) (node (node (lf 855771350710796430) (lf 83571340443672) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 565315) (lf 1008916276016054344) (lf 565315) (lf 565315)) (node (lf 1826975) (lf 630578719991365640) (lf 1826975) (lf 1826975)) (node (lf 3457357) (lf 882795691481890852) (lf 3457357) (lf 3457357)))))))
set_option maxRecDepth 524288 in
private def p27550 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18541fc827d06d60f7415e82bb0e1e277425b80ad0c6a1b7c8dc80228217184c2038149133621bc08591bd237d042e1e180b9080e042c8d8913f085e198415e410b878602e48db81cb0d02101c0f590d5021602b41f08023021204348dc85ff0aa21c5a161c4870c26101c03f8085010e0b0c8df9129219605244cd83e1021621be8e08229044e21ba8e0c941044a21fa8dfc39307160e7c8d486150292266c86a81090bfe080a865c4870c2611f4203807f010a021c8948149039602e41e181eb21aa02b48db90ca8217072c1e181eb015a4354011810b02120e942da8202a197432c113822523772fac3a88be8a197266c0a491b3045221fc011812b025246ec86551b393be1d444f05129890e184c244807f010a021c1dd809307f209f41ed83dd057a0aec25b89dd015a46dc06a8f1893bb0ff489442c3890e184c244807f010a021c8df91c1080e05248d891b313ba0f0c89f842f015a198416151c1890e122420380850776024c13e82bd057644fc25985e30a2e02f404a8f1893bb101c0a491b10786277489f82bca37f101c30a91bda36244fc36d461587160e4c1fc46138c2a169c30947d3870a1f6c3e951bb89da17f42a747c590961f12865c9f513de27544fd89cd0abe1bc438290caa373101c30f84ef085e178c0958520a36f101c32e842f0bc6146c86a51b58df23c62894d129132a082c4ce51298422086c50449dd8cc2101c05c842f13ba41de2f190d493bb101c3309143025610ba4cdd07713ba08a410c899a93bb41dc4ce821713b941de1088227044a2a7a1f1c3e32251276683b89d9045227ec4e686f113dd27664ec84df13b941de113822517be2e343788be89e3341dc07380fd1e363c6438d8f1ca36702e42ee8148a363178c2ed8148a35f072c0f54149829208a41138223132126368d78225042e08844c651afa35e2644105899aa35f084410d8a02a35b039406c8ec8a357025405e517783a2072c05e5077a0ee03947958f290e663cba83bd17720a940f607380f301fa3a5a085c0ad21aa042c011503ba0ee03f481d903ca35308cc14a8022a34f43641bb813ea34b0ca412f51a387b60fca8d0c7670ebf1d7c3f48436a33f005431b519d8cee10de2008436a337100402f8438a33303e40758ee49c27039c709519784621a1431b51958bee134a8c9c2770d0a0194135519180c245728c7c50322e946363ce918b909e1da28c4c68f04ba461e87288328f6f21343db518581e23baa8c1c0f51d7120068b68800a3031fa44268766a2ff11c422b8c48a2fb1bac66e517b80c2134a8bcc6ed0dd62b6a429c8531017212c4055177a0b21c6c82d5175880e121c8b9c03d085945c631b87450dc2170a20bc3ff082d10ce2008432a2df1e6c8b6c84d0fd145ae115823a9da73b4c079905aa2d303c407e8ee4a2cf018c045516581d603e407b8ec8a2c70ffc31f8463082d45862fb860ca2bf0c04320803104794576149809b01a9456e8ad80f501b63c128adce9501d23ac2062c1090281030606080090189040626f82190201058e1f08162a2b3178420e84bca2af07241e7814d03ed45560e68202a0cb14dc830c7650f250ff61138223043226320a4c149132a08844ee41498436089452941438286002c0a443fb845e00ec32f831304fa094a049c3fd070e0fea048c093000e024282ec0470851152e00c809902fe152c2e1477f90961dfa81ed05d207a1cac832503ba2aa40ec3949060a2ab1cfc3939042a2a7194c213515184620cdc13c826ca29f190411d514d81da03ac0778fb6a297150c2245149868244d28a3c68720631b7c19d871285ef0bdc1d2502fa05e1c9c81850358e7e1ca481a50b785e20d1283bd0b720ee41e4393907ca16f42dc858872b217942de39f8729216d4516084817e8f97210c3e55143880e08bc0248022a283139c2e1513f8cb212cc217513d8bc2170a41fc84d107d44ee3308049085544e641287e4a26f213c3ce51358dbe1c4a3d2c109008a0c5c0a247638ec61e9204fc1d1013d44c6341868b05b91e3e898878e84df08c41375133821205e2898c85b104d04d609d812b0045049e0938135004544be14982e08263178c098512d8bc2147a895c4cf1fad44a62ff81cd01a60812893c1cb22314496118868b04dd448e1de83f8a22f072c88b47e38fc61dd642187749077212441d51218dbe1bca88fc6bb1691447642787dea2371a2c136481190b6204240bc78510511ec642887b08ecb1d9440a47c7902e20ac3e351198bca445e1de81eaa22b1f9441287a2a1f70eec87d40b98bca02e2889c7bd10961e1a888c7df109e20d2887c7bd1096214a886c29305b9442e30e870ea2131a04387510784162a9a882c3bb07e5440e1bb83f2a2030dcc86b50ff816a07aa87ec233046a0e9287dc293058143e63ec878590a21e1287bc23f077e0aea088c11104051eee42887baa1eb139429b50f385e243c614983bf074943be0e385d903b543b60f581e707820512875c2ef0661058e0e68163040543a632e842ca1cf1e6c872c84d0f4d20b63af882d0c351ed642d87b4a1c7042401150e1839a081286fc4e70a411f5e3eb90dd90b61e3a86dc85f0f2f20ac3cb485990b6216286cc37121af0ee41f9476f877e0af205cc1cb01720f0c0f541e98f0a21443b74131839604c40f450d5839607a2869c49b09a1) (q (ReplayFast.packedGroup 6 0x1680c901b237e38fc141901708023e0402e852d135208b433b84390fd6213c3ef87610ee605540448025007200dc7a78ec1020e13dc002811f014610520aac52d0802017421c87e9109a206c3f5884f0ee606fc0aa8f4f1f4a041c01984f7023e083c2bd49a9a02e40647c0852d00ba406c8df8e3f050610047fd89a9046219fc13681bf064a0ce47a79023020e4462915c02f020e13dc0ea811e9353405c80c8f810a5a406c8df8e3f05063fec118867f04da0ce42aa89a8a453101c21651df8376477a913c71f204147c63ef884f00be47c2912c73d2021488e38f90228f6f1edc3d351ad8cee017c8d6522187b20d0c1c483f2a43f1cac80c521d8916477a90dc67f04f6486624491f4a42f00cc27b81070832055c3ee8777909a1dda90ac32704bd481e2038043240d473e8e791c52349474e8e9807aa427125c26b51a5845a46928f2c329064e479481152118d3a1ab2907c10702ad26ce33e840908fe26ca906c401065a43b48ed91c5a38a1fc2905cf0f01be3e92904c4090c9e010c23d9207896e10aa257c4b5095e170a902c4fb2041452e204867b08fe452a901c66f086d480607b8fa4a3ff101c11891690d921b5a8fec5dd098247ee2d98610905f213c417861aa3f308c413651f78cfa11ec8fac6530d3547ce8ef9010a3e31fac8ce51ef845a014c8d2c675234947b63959022a3d70ce413651e987fe00ac20c5145836a45128ebc40723ad479e3929022a3cb15347c051e38e46408a8f0c7850f21462e8c587dea3bf1cf480c51dd845a19d4196825e86c70fa41b151d9a3b20d8a8ebc04723ad476e116867704bd454633f9150a3b30fa47d251d7890a10b28eac2c904b9474e3b691d18faa1fcc8ce51cf880219cc295843886f30f841bc51cda23a1faa8e5c72d204146b68d687aea393145418a8144a38f1c8481151c5904a1eb20aac185038606fc80c8f4f0a5a041c0aa51c38b6612ea8e0d16d106546fe7d291bd81ee400a8dbc2cb04b918b631686f2a36b0ffc32484f5083146b63ea87f3086d45ce39b90208aaf102423e91728aab15542d88556a2eb139c2a951698dbe197431b515f89ee106288cd0ed2232055a89fc65d0a2245d2874c40721d1446e196886e82ab100421c815522331ecc3f750ed8ce614c421c50cb906e40f603d876b904a1daa81dc1bb00c6023a1a5c68700ce11221a4c34907220d2a78cc0370e293b8e328869a9d9b08ac8af486f845a21ba4ecc17f0016022a4d9c545089121be335805b04bd2156116810703160c9c12f81570f561ece421877886470a0c2458090863f0c8c1c4831e8dfb17ec21e854e8def176c2fa860c8a9701cc88d41818bee18420bec181002605f227cc22f00820932102c49709a5078e2ed85890c19078637e861f0ded067600c80af21d9052642a8111908e1eca086c6ed0dde2f8204ec4d909a2027406a410b821a042c243847d091201fc0428087089626cc2a5899b0bfe05241e0886f13360e3c1c68387080e455410281e1033a078c04a8023017e12bc088419d8292101c0f385e30bca44fc21786390cba19840ce84f901e6276476844f99d923d44829905920ae400c27c830705522c820f0c4070212078404e8022833b03c40ce41e187820e3c1c681e1028a142e28585c28a970ee436d86d90cb21a7c35f841d096e1bf42a54ecb812a02ea4eec6df0de926ce24386128f3b032c011437986420de20cec0fd0f3a3b8c7608ee71d3e3bac152819d09f226ca086c4870c2604323afc3df06850fde1ee83f684771d7c41941eb845600b4154823a821b121c23e8489080e0214043844b021a27740e68ecb1d9a07940f585e30bca44fc8db842f0c721984865879d81e245a47608ee31dc23b9c334822b08020a9434788351066213c426879d0fd208ec11c800105fa10e40a2852d02123a92765cecb1d9b46c40a44ecb839a07ac2f280f301fa3b2c76691b71e3127764cd89dd039644648db854b8a9603cc07e8ecd1d963c663998ed08a97432c07891691dc61ccc7754203a07a46b474c80f11e2904360858487091201fc0428087021a080a20fc6db03fb1a7c35f410d872e0e54203841f0292266c43783e10a9607f404a80bf0046125c25a85c3021a43522a5c407237a435481d8f190e2217f410081090a96008a81dc4070cba46dc28d80af004604a41bc903b0df1107e1ec83db07ba277483b91bd083e006c11786350462188c31580bf050e1c3c20e8371236946f620385e3096a10bc8db861f0c3a1c3c78c5077812a035220fc3dd13ba43541cb8395080e41dc05f8023083a107c257810d0252170c37e83d91e3217ec388507787ba27741ec8397072a02bc04c91b71e321c4483b91b98bf6170a83bc711080e1b84273870f0c3a10ba101c10b090e122403f8085010e080a38ac095017d080e20383f90292266c43781cb0e2a16b42da90d504060814084809500451c561fc81490396266c38a80af012a025c8db81ff040a3c641d285fd067a1c4238ac3f910de266c20380bf004612bc25a90768e231c443138714a3630f741fc50778bfe04460e681110b8504ae09590768217042c24486d8a25f17748b0503b8dbe40ea894c3db225d432e82c90550e66414a161c5a7058518562fb860d058716ac268410b890e11f4244840700fe0214043861305861a0408583bb0126) (ReplayFast.packedGroup 6 0xe1441587d084db09dc032823123261a1416a82d704d946de032827709b140563ea87ae84db09b4199c333074908ee0028739202e206c00290190476114480a913f2395468624b84c08477406400290172396206c89f823b2029462611691888477001431f866904761a3a8c4c2cb231145ce8c3868e84770014334823aa2d31cfc80c515f8b72156287cc23106721a24134501d8bfe406e24b84d0833b17940ce44d984621362404c85110113e961ff863f22bd34c687c83f0939334c480c451988022722285c5190a153c3e11682cf04b910661ff841884bf08b412f4ec1845a19ac90a4e3f8cd24682699c669086d34c639c80049517009c0d0807a9397033401149c98a5a10e24d9c22d236d215629988158b4a20544258820909f19ac8de484d8e52408a420c63f10731994347457b87720fe226cc68923d510b639d800483e31c6c8104005a006001422584d9237e38fc0f8806720360a0c3708f4f23ee40541ff867d1072070c2bd842d011d20e680d8005089607c433e84d9237e38fc1418ee320421cbc80c46e1837e1b823f7c0711365141e28385c28fbf13342e14773881201c42a684488ec3016c42a46758bc2148226cd1f3203607c426c80672296408c8089227203607c426c806713663e048a590230cfa00142258409089214a48088ee30cea152688c8f4e89b3152480d865109b115260f88549203619f4002844b050a1a6a2a4c1f1000a112c80d867d00e640442a4827b0d36194481087df2036001422581f10cfa1d822a4d0110ee638fc80c91ed203207c4204901b000a11a480a844b1a6234cc33e8073089217ec2a49173046247fc8b486a10d62170c28b91528ee7406c0f88073229647920f8c1f120051b1634e86c483e307c48df8e3f00c21dca3e4c84f1071136681087312021135624b85c2868313542d984d883e3405c20080050896406c0f887c92032117422783411c7e40547fd8283007a486402f8677011e19ec0c281b9037e408c7c08f4f0a56041c19681570ef2210c3f7843a8fcb212442047c9a036206c191c1c306451abe1538645094e48422bdc0050896406c34d8ee30c72193c810901d054e129c2bd87e5104a20f43a486ae83e347cc0f890168f4f0704370c039011d185e32991d68af7194c80a86390c2e00cc20d442d806e3b020f8c1f1085a38fc002844b223207c42168e3f0af606ec80880050896406c3d391e7037619ec2a385930b2a176c38686df0dc214923d3c03d011515ee0f88ffb00be40447c081590f5e1f543f98677080215ec811853108751dce8e78f0e8af7001422581f11ff6017c80890031f0205643d3884d0f920c9c2168e3f22323d3c0c5857b202a44fc810830523b115ee0f8842d1c7e00142259119203619ec0f88ffb00be40447c081590f52213c3b986771e9e062c42a8033020e14a44e481970af527267c081072022062c2798121060a1f8c810442da0060014225901b00ea114c1429015080e194c34d867b2046476c21641f1868207c480c4341800a406c22e844f1c7e486c80a41f1a006475478781f123ca406c33f8231068209b413d80e11c7d07c67c091d5203619fc1189011000a112c9058e3f04f6486c34d826b04da3b8c80a864f07be408480e81f1011e00e401b8f4f063e3b0430b8305094e062c4e591df139107c68108f811e1e400c8088d3103823e940ff8f4f063e07c41f4830501262a2a8f2d1e52045475e28991d6a3cb1c9480847cd90b61f341c251dba3b64042216c42d008603b476051db8a22489a8ead003203619fc1189011000a112c8ea827b24361a6c1358ee3202a193c1699021203a476c01c80371e9e0c7c76082bf0c2e0c1425382a7163e2c848efc5e10989476e002844b011947569008e3ea3a3150c3884005800a206c0308f0f2006473e0728fa4a37b08b48ea481b9f4a46f471f47e38dbe1c3230bc6530ca2481480a457ba0420c1427d8120886b100421a41978ca244820acc32723b5001680d91bf1c7e001433e848302b20a0c7718091011a40840c281b9038606fc01e80371f0240647a78fa5202a3b042bd87e32455056633e840909061124808881b202219f42048483089214a47c091d12032065c8e7827b02b23fec045887523ca016c01e8039202a3d3c90b861710a9473e34d8651239d05668088f8123a240640cb867d0812120c224852904f602047fd900323ca3e947c08ffb00b608b420480f101ca3b047878095099e407c165867104ba1eac421877902ae056408281ef004641dc11a875f123d4746808867d0812120c22485292296408c88c8f4f0cea1d8677187608ceb09ec7fd805b0cea215288cc1c1135300e40454005a37e38fc80d89a90506001488c8088800b406c8df8e3f13520a0c0c281b9038647440468489000947468df8e3f203626a40dc81c3030a00f4002c005202926a64d490112006474490e808aa3a300dc76080f11f4926a68089017243a40444d491df1f01473e8b99010841f017c10791da935340444d4808d223300dc7608fa501e2400a4d4c05d04f63fec1168677064e083c12f454b8462152a40dc54d204626cc90f47e98366023a3efc73720311d8681090112296488a2bdc025007a46d480a452780720222291c5230b52149a20ac05f239d083e8e887ae82ab017c8ed411f8bf21842051c1871f49))) (q (q (ReplayFast.packedGroup 6 0x48e492f5279809248a22a0c5410a7e170a090c1210479407e167901ea4ef144c37252758c9a105c8b5849f053e1c5291ac049246943a602390e8a46b09d491a52658ca649923efc4c90fbd26ce33889b2a4e709fc32a92718622094a937c64d082d49b61808ad68eeb0bc41a341218eea0482935c653090a1a6a934c67d24cf11fc34d526588f610aa920c68b04d50c3e1879240a4c7115c34751678376459a930c4a315e9473624f8437239a105a861d0c3082d497e01682a322d5497601983010479496e245803b050240ea21dc5290875496602d832704bd495e32f8252a4ab0bc41ef8346a4a7195424192518cfa1a6a927c2810076019491a524d8caa0942925c4e7237149262f091a08b6316c43065247806a19349218301248b1f9c3b1823ca48713dc20c5237a3b21e6a861d11d246d419e233923a9fe7419c7f980fd2185490615a824ca47f1904347523d8a5a115421c523b8c9a45ac88a8418a47344dc91bc8350d1d48d633f8655246747e4135825305ae0942918c66104a548be1c982c0a45b1984128522b80c606e404452278bf6484a912c067090602323d0c5ff22a91dd63ba87a0a44700f4244808ca43f0d3c1a4832715cd04be09783c10bca435290ec0350c821a3c41a911d226e105c8b5849f053e3c62811c66b2045485e3e18330898b014c54544bf897e16ac26252158cee017c16589c8a41b0b64905c68504dd21be16c886ea05f40bc801520787c20d1a287c4ef0dc6044a283c50f0a0d146602e8518a2931a248a446a386da0fca04bc2b30d46025a902c3d907e9480e1788318a4030b841cc82990046044c2d885b909ad47fe2db85c109a51de68e68778853b146c2174097812e0a728ebc67723ad47ce28e814490970f7442551ed8bb645828f5c5e5230d479e25091629d83016c76051e5862a14728f1c5f703c5477e39e8ffca047408c42751db906647668b68772a3af1dcc8b688332031400e0179002a3ab192420c51cf9ffa06447d14a9382a2053c54951cba222104a8e4c25f238a10e28e3c03d233b194c21551938cf61a6a8c4c03d00ce022a8c3c3bd21a945a61f081fea277135c24b8099813202f277ec0052276211c77e515384f64546032808ca29f19ec3f151478462008a89dc00501ce03a47d14bef89f62fba892c02f0cd2400c87fd1cd087143ce2fc8200a1d3146c87450ed80ce2112697c6792431126624c809e9a5b34b469785c2a0bb0e641a650358bfe0802817d1112031408e8c39018a043406431f8033106a447420c484f80ae213a80fc66b04b9406631f868ea02f1a0c2245011a38a0552801c4a322c527264e487729ff719642154fa58b6216e42694f818bf243827a7c05913b31dcc33b82c913931fcc80a825c90df1a14135485b8b261654428c5db030121362fb8204909717fc87048498d161122423c0e701fa3c32422c67d0891210e0c6921683e311f40f8483180d22762415c66b2311209631d868e904740d4817482180be483240fc40121d9056602f8158845708ac8a741db838e076a0f9c1c903e507e60e481f88fb7179487f474b8e821d2a11cc22b047108f6115823c83bb071c0ee41df838e077a0ebc1c703ad07660e381d888270ffc209441b87fe106a0fdc1c903f507de0e481f683eb07240fa4259845a096221cc40108710976116825c84b708b412d474f8e861d3a21dc40108751f562338fa48f331f6c3cc478d8fb61e323c0c82b0f011db63ea876c8fe320943f847ff908e1ffa3fbc8470fed1dc642387708f7b212c3de47af90a21eba1c2c85107091fee42887fa8f9f216c3e747c190b61f02402c8491009186e418861a8b4b208c2d2481d904216923e7c81d0b491ebe40f85a4870b1f3c1c2477980b2480a37bc57d0ded07ae32381ea8ee7017c8ce46e5880e4172363c3db22091a9620391528227073c08945178e8a1b9214ec233053909ae118826a84d308c413441e5839607920f3c1cb03cd07b60e581ec84ab08bc12a4253845e094a127c22f049d0946117825084cf08c41334429880e10a2217c407085d13c63a386a48893102422442fb846a0bea206c40d09e10936117824c840307341004207839a081a0ffc1cd03fd10ae203842a884f101c21345098d0e1dca216c06f22a108ee03991248147101c89d4005800a028c80b823b00be3fec216881a858b139c2a740a39036001405190f32031028e05180050e7e1c9c3999011204640842a691468147028c808881b1f02001428b805d0a12405a15fc2bf07160b122a4c5ab09ad145e11d881b0146404400285098a12213480c4509814648920f8c03d081219742ab842b0a2e142426a41058d9e1b52051c1052032464c40d81052032070c05182771f02017480b84810121041640d80a3236e478a051cf811ff645a44e4881b00b608ec0338481020a028c2a441059036016c11d834b20460cb40e18005200621bc3d787ab0faa210c42287790d8e055c08281071e9e00e48e481f08d8f001440d834b2046120403384090cd614a42248683203e0b2c38086c6a2d3001480891691f023fec808800500b608ec40d884d869621327d2c0331f4946fe09f80190175464e40d823b000a43ce8e3834b890210242a1834a86f30e441c38378885b10b480891b7238d1f462d385ab09a51e2e32c920685af0f7c87942d58f16) (ReplayFast.packedGroup 6 0x1704261839f03960e546478deb267a0b746a982cb120202ac44a4891871a0e7c16084c103a2073c11780230c42095499f81cb072a0734457889111ca347486c820d11d923961c6839f058216bc2e081d1039e13048a184c311e208bc01188a1046e23cc1ca933305ba350c69c44c191e60e341cf82c1039e0e540e884c1266e276447282dd0462008c47e875111f123964ec88f103a207344728d391a8637ac16680d51971350e47288f10b82073c2db81d1094a373c26882cb0812451c6a54d3991ca073c0e88c8f19220b2c63982310046101c99c49d993b24cc464749d985460a9c69c44c1871a0e7c16085c10b5e35cc2608c7691e70e341cf82c10b8216bc4ec8d7318ee2284260c4c11a4e0aa447884a51acd228663b8d73071a0e7c16085c1039e072c2d781d1045e450c01184c31abe129c47980a5114127661c6839f058217040e783950b5e074499a8db926820b6c6f0822f22864cfc01184c30812350c6398c6718fe320c02b89d908a2114c64582811849350e1538d4311c937861ca838d073e0b0499a934105b636e42e081cf0b5e07449a182a71bc2239401184070986350e47884a71a860b24654534398e6319c63882c9054a23926f0cdb9054e0e341cf82c11b724d0499a88cb0c4617042db85af0982134c4788de126714cfe0e781d1267d4d060e881cd0d9e035299fc251045e188401148f1839e074447888f300454ce699c84a5094231fa99ccc87094e365a6dcc38d073e0b040e781d11b72008c647822f1a720a8c0e5888d266e029c47853378b8216bc2604de18b8216bc6f084c10855378623e847b051136e61c6839f05824cd464785c10b5e101c2618da31b724cdc69c4db98c4209446dc8de105024cea6dccd53081236e402f8677080e368c228863f26721fc421b53398cee20dc9318dcaa66b17040e785af03a208c401184070c42130c99a8c8f267234e4128933d84e64cee0768c56a673101c6d19337854623cc2518dcaa66b16bc2e0840709864ccc2d785c1080e130c15288f3266a31fc2508c86a66b101c99a53338c4210242039333054e23cc99ac4a7094a365a999c1cf039631fc6418c710c8a0944138827304ea31ec6128c8b005611ac02a86690d1e20d441b911d0ed6106403d84f3030a067c0a08c6891cf3244647863b071a0e7c1608c77039e0e540e88c7305ba0b2c47282a518e208bc8a1802318fe1024641805f08a220aa472c1cf03a2239c4728022a6630a9463841f5829e07d2944c68b00e64a22501c2291405093e189824ea65f02ac0ee532d84c20dbc14546b18d621adc31b532b846608c416d53298b9a4ae2993c5550ab2139c2cb532589ce15fc28f5319862e4c62991c3e10bfa05dc8aa53218b9a088c98f42018bfa0594100515f8bfa05948aa44db8bf6457c26d531f876602940ee4a0384460864501531da11a39ec22990a29cb311342328e58a5bb098416f48538ba21bc43a58853220f13942b08500949b441c96d8a4d042e4b7298dc06d0ab14c6632f825485c70dbc131828485bf0b8c1c982de949b441c96d8a4d041a2f5298bc26106914c562ef8610949b441c95e8a4ca5a31d5c6014a4da5a22932983c6ed0dde2fda97ec5850c25441e97e910725b61d449835107a20e298297ed2fd257a4c3a989c36d01254bfe97f93118eaa1d6460142698d1209a2987d2a515f72bec986c75515fd2cd659a875516714c2e378830ca61313b4089510387b6440a983c20b14bd4c161de86a2a5ef01ac133409f893a027a954c3b325521bc43c6885725ed0a861508308a6070cdc0379132a5fb4b6c97e930314c208244f45303a5b64bf498082090ea2297a980c75113cd436e3a790db03f54bf696d92bd25fa4bfe600875117fd4bf610a875513d1443e1dc86a28617443c18552dba5b62a9297dc2ef06aa0c2a97cc37101254bde35485d50e954bd624b84baa5e713942af8536a5e317d430852ef84ca1d7a976c6b90d6618da975c36b07e54ba61b98092a5b71d445534bd5a5b62f52973c5dd0c194b9611f8318a5c70bc418e52e18b66130296fc65924514b7610c8bd2a5b71d445eb52d98f8a1e4a96bc68504d14b5603582e0a5a71e3440752d18eb6297a967c37700fa0712966c3bb07f14b2e11f831aa5930eec95752c789ce15425dcc70317714b162c29160a58701ac01152c18dd61bb45c952bf87b20fe295ec5df03014aee2fc8162a573045c0ed52b786424ad61cc82bca5670e4c15e413d827a4352958c80b09f94abe1ed83f88a0b14142e152ad8bbe461a17fc2ef0f990abe17f82aea5574a8c25552a9875a173c05581df823a077a953c5db0c1d4a961bb8092a5471ffc3c452a18cbe093a94fc7850ef94a761ec836521ad0936022824ca537098416d52998caa093a88bc5df222d4a5e2ef91ae8d470f6435141018152032417281f902024a563b88794a303014c22e867700f6460421c52938c9a497a948c65500760942947d0ed090605ac04750ed890643b2871c06921c54a3633b825ca41b01ac906523f8cd648fa8eac4fb23a947262948325239121be035886e896b010c25a842aa517009c2349242a4f3198493c47c78f8e14da939c04524e54a26330804924654a1e022865f062e094a942c8130a654a0e0218428a503190492f527f8cc20124217527d805601ea93dc6410cca)) (q (ReplayFast.packedGroup 6 0x31b6327926898d301848ff4c67a3162a2a0eac1d51b95048632583070241315e13f9268984b0e7c1c681cb03a202f4060804105792cee01b808c9583073c0e8823100e6008a0eacac103aa323c1cf838d057a17040e585af03a2030405d804309752b060ea8c8f0b82073c2d781d100822b0459d85c10b6e134c6b9806101f6315a59dc06700da315c0718cb89583450c25d917683ab07540778c5683ab037465c80a103a928362f981f883ab01840ea48e7839607345778a19041a29fa450c073248103ae0ca852d23010366450814711ce31dc07580d91876018465248e781ee03c40728c2500c2319a450c1471a0a31b406d80ed193a01846184625806a19345609292828f075450681470c4a1b446e346259a1a051c6438a0d0c4a22844378d389143239c68682311bc2051c6cb863f190e17042d784bd0c4a0e7c0e7838d03a209dc13982bb1b72001492f9137106a228401184091b5e114450fc669203122860028d85071a072c1cd8039199e0c644508301014e287a0a3c62501ea051a560d115082d284e94086412471051e3128d0d141a051c4378da6828f239c68682311bc231fc0e6827b04ee09cc6458c7b18e2118c0a380851675051e01a863f08c6073c0e581d100461024641866924c620d488e9137083208f476684f305fa051c6344a0d91ce34341188de10c4a073c0e58deb141a09dc1398a13158231c46458c9118fe31ec01a864108c6210441a911d226e106411e8ecd09e60bf46348039028d2b0631288e71a1a08c46f08deb141a09dc13980f51427321c6cb8dcf1b8e3614002927b08ce11446e18daf06961ca46ea4a0d9bd617042d788e71a1a08c46f084bd0c4a0e7c0e7838d039607446448a13190e26c4204802300760aec50680a71581284e4738d0d046217040e785b703a2284c01d8d2c942718944738d0d1bd608c46f08d37004a00e44d880f5191631fc2318a129a6f17040e785b703a234b6011840909a1322614f8d2d191236e2696c03b267d32261188de11aa632242318c8b054634da644c2311bc2354c0e781d119b634b42048023004a00e407a8a13839631c46458c9118d219343329021108213dc41a8c89226e120411e811d142537ae2e088e71a1a07542db864f04f619fc6f584d09b73321c15180049aa7354c63f48538236214a686c39f072a07440e68d0d1b720b7406a4deb89061a6a6dcd3411a1934b62e085b70b5e16f464182a31a593436686862501ea36e26f0c1cf03a2101c01e80229b7334343128da781d2319a6d1c44d1b3d366e8ed923e9aa70a8c6954d438d9e134269cc0db196134761cf839503a2073406a8d19899e0b72686cc870c4a03c468a4cdb886226c266bc3750509325664a8d9b08ca370a64ac46908de365a639ca4d1a192cee5268c6c96670e541cd914b0fde0d1a590c04526312c7e5268d18944b07344ec4a23988e11446214891944611ac4484a239896118c62148f38a221cb462f48e78c4a239c479862493b3293461849b18b8216dc268490180be20aa47fc055087123f60e781cb0b5e16f40a091e5027d23e631f86411abe012469348ed88c640ba312cd6718ee03cc68244c1835201ea190c74d17e5093e31286be83d707345268d0483ab13041908c7703aa357c01e81ea83ab0c8463b8d73098207541548d27007607ae61d80eb1a0907562d785c1081e130c1908c771ae6129c260838d073e0b040ea803b008a30ec66281eb1ab6067c4d8824f163e0914560424f998a072c512840f0b5e16f447c811d16662cec23584530a3e16046b788451ac507ae0f5865f198a103c189824f163e09fc47c8d6f08d62cca0f5ccc5081e16bc2de8d790a4a23b20eac5af0b82103c261832118ee35cc25384c1004a0e341cf82c103aa30ec69384a70c8a07ac3d19139082e23c62328d6683ab072c5128039198a075468248959446029c599432186420e341cf82c1098222546d188f118ae00ec01c8cd713b216bc2e084c3191e372c25188a091e30c840768c8e912b323c01e933a86430e341cf82c109822254473832111e20c8401e88fd01e2343247ec5af0b8200f42618039054e129c45080f5199d22860e58a2503aa03d468a4321804a17041c685af0736309401e803b0072130c63f89d918e223f4645867906424ce4450848b1dc6020414189b118f60c641af8b1e914331a463f85af0b7a322428f84f716750c866348c7118fe0e342d7839b0b7a32541908525114123f611587a32272479c64348f9839628942d785bd023a045c59d89b10b1a147a476c4fb167520f641e9139082d228627d830716412256260802511ce225447682a50c8e45ac3cf883b1142316c01e8da6914323b432382a50d3a1ab4479803d267122561c6839f058217042d7840f0986225445088f3984a23c607a8c4a914300ec63880f11a012256322802503960a948b5879f0f4620ec89c88a11922316c2538039144a2b0444a841a91431914207869d114123b64768049007a30d2476cc43007634aa473c0fb01da321a472c053136522be0288189241d228699c86ac912b020466d8119136109ae33f826a912311c46cb44c1871a0e7c16085c1039e0e542d781d111e61304117823722864cfc4508023098610244488895054e4ccc6488c7f190631cc47382dd0596322c1408699184a114c47f48958b5e) (ReplayFast.packedGroup 6 0x946278069185e01ac61b86770b6e16f42a8804d1876312c22a9215247a208462d87f318c640543408155064a44d43978c5e841b00940278723189e03642db85af039a312c618860d0c0a08346218461149a12541a68723009e30c41c6839507f2239a1a6c1cd189e310c230869914990c061bb8284841b073c0e581d1039a101c0219143004608c446d88a511820a14106820912820b661bb887e804b07541a6802518e2019c16c81468307022c04681c3050d00961a68409009e07540e580d90602112c23f84791896314c621863f03062b04012803f008230ac61a877718be195c1cd883510821a3c62d86670d3e465c36f8c628737447489b916309b2127c14f80c0830711e4621847f18a618fc61d844b186e19ac8119019185220cc87284cf00da30dc335844b1876073c0e68c5b10560b2c02d825b087a30bc192818286031d3402780d903aa1e2c1a683011122314a180c0d905b2193c06c80070da200fc02088452296318c61a8c2b0fde30bc2e0838d0b6e0e6c62584d71a3a1d8c61f8b330632062c1958301138613842c28b848e9b013c512434d809e07540e6874d069a1e8c06c878b144627623d1cc690f4617042db8d428f4707342e085b703a20354269434d869a013c629874d03aa17042db917b039a051c3c58c77163d055e02f81568eef475418392448e9b013c391834d18a603640ea84910cb2010c25b88f3085d1c8e06c81d5006e0b6226cc0350c9a45aa16cc1cb03a202ec03bc6bb0179013e2e085b7009e0b64268404f80ee102456087231a3a13640274723809e01b426cc0fb192107ae00b919e809f013c0f5834d8b8216dc3a684d083d707ac0368ca501c6359a0f5c40900ee2b0469e8053009e07540e781cb03a2051c0118c8f241208bc6af8d270c9a23c41a68d6b03d61364673819500f61da488e913724de45ac24f8c9c89b335ac6b3822f00ea0e342db83950b5e136414283f31a0a183430288e689b335ac6b385b70b5e16f426c81b50a3e31ec682860d0c0a25aa26ccd6b039e16bc0e6817b11fa4c946628c7b034221e20f5c04f03aa051c9048d5f11e207aa1a6cd3d072a0e6c8a587ef08fe35f41a68ce7065a247a03bc007028e010c03b8d5f11e2001c0a3803f00ee33140208d270086357c012804f03aa1c8c6b187a309b2356c92387771ad601443f78ce68f4701dc3918d63000e321c6b3472383aa013c3688cda89b309e426c87228eef206c0cf903d0f4501de03b82d913611d3636881d485b30754368804e82af19dc4e44077800e013c0ea85c10b6e01dc12b86d11a3a135a03bc15700ee013c0038147008200fc02181d50b5e16f416c851f01f6365c6678dc30eee13dc13c86d11912373c6ea874d1619206e326925c8eef365c66780051b0a491c6e142d9800e193c1c6839b22961fbc23f876306322ccc07d8ccf000a37546788d8506020cac5bf415781f6352a03bc04f000e051c020803f00860b6423281d50c9e352c667807700f2119422588450a523254002914b0fde19346ea8cf1020e1d8c6c2925d06561e6c3bb81568ec709e493442d9800e051c02180fb1b2d013e03a81d501b2013c225878b1122013c06c81d508961e2c6cf84651b8d013e0278d6f01f6371a027c0d900ea07540e581d105b2013c012802b00521d8a027c2d9009e32e406c804f05b2206c2048ca11582010c6cb4ca1809e0b6440d8ca1039e07446549143000a373c6b38d4b0c8231ca654cd1d1abe0384654481b85b2013c40d8ca180da32c240dc2d9009e32e440d863f05b2013c6b38d1d01c232846e78c7380a620aa40dc2d9009e036465c8409158201040ea81cb103620d488e913718e6030414f822b000932e62678cb19ace32460708cb0903721046e742d9809e036416c881b00863242656c11b047932460ea81cb01f6038c6af8ca5099e35dc3329019106a447489b8d0d19720302643c0e31a3a329247cc63f0cd61a3a40dc2d901b2206c0ea81cb03a203ec05d8cb9222a343240dd17701b10b66027840901b201d40ea81cb03a200940158029004e2b0416c8659096e1e2c21780c308f20ae469a8c8719810b666958cc90cb631fc15c825506220a2a027c0d900ea07540e689b111f2013c012802b0052009c40d84b705b1206e0e581d101860ae46958cc10cb21e2c217851309251d8e64880c30572206a027c07503aa072c0e8804f01f602f405d8c73053e0ae43f38763103531ce24f8c8b19210b662488c72809f075400382d91a5a127c027911d191603ec64842d98082001c14f804f226e08ac07b8d00809f013c3f580f71a663442027c1d1039a0154029804f1a8e32b416c80d49a5b072c06048f991f2358a686c49f096e359c8b18d5e9973075414f82b90456349a647c1cb03a2323a47cc05503aa072c0e88c8f03aa072c0e888f9017a02ec24f84b71ace0a7c15c8d5f22c6349c3f387638ec608aa47cc669039601046938cb90086357c47c8669239932e6060829f045645bc21b4c9d853e030a648c4b71b2d323e012802b0052357c69384b70572030a645c63f082d31fe0208c7e99130e7c1ca90f925aa1362391cd7d0e461c646bc47239afa19fc77186d1136211fc3918d6a990f146c3998d3a98ef31dc6e34c838366022263fc65b0572094263dccc509ee357a63bcda31b6931c60038037028d)))) (q (q (ReplayFast.packedGroup 6 0x2e1291cc3d70be60f6c130836b24721e5c42f83f507120e2c1a28cc505b948e61b583d70be628340fb80c7029648e434f523d8d4e1b4a197c3cf0f82437419781f304ae031c16d523b85ba0dbc91cc3990ebd48c636792dc98d331a43c351bf807e46fa916c36b0125484e3a88baa84cb099416d520f8caa094a905c655057d456689a85b922b148263289192a40f047498551ff8d9e1b5a8fcc3af0ba604740ed4c2b879e30aa8f2c61d0de947560249230a39b054c2f8833125b207da8e3d113061946f60058013011136162ec83b71b0a16f28ddc04124ad467e020803f0631462e8c08da7179d46063818705183d45de8f0881aa2e7038c715516f8d320a328b4c007028102fe0088007017d456e2f983d703ed28361eb8a0c887f1a4421f84908ae315c42bc857317e915c64f7857113c945261dc91a2a28f1b3c90943f1878e0fc28a1c6550ca20c7a8a0c43d19b717ec66d4ab182a205345585135883a44b214cc299013d4496119823105b905ce81f8ffd05523b1a0b6c17302da008a88ac03f00820c7a6b7c5e1228135ae6b58d6f01ae038c76450ff8d321b6287cc6df22161bca87ac4ed0b8543c612b834298ef1e4c634c77f03592d9e09e83c10396179409787db033a31dc59942ad8632197c18e4149876a0ab40a4874a965b31a45968b668e5f17c42b0872e84df0a1c146806504dd405680a89faa1df00e40a04b2d85ce0b945964c7b98f60ab2833c06902f141960308088a07b294c3ab8a76a05f41dc0038ecaa0471d5c5f44ca9995246ea80fc5e1097540563a889fc9e2b1a1c38741638bfe058a29bc70509ca157c0a985369b0b1e346c24d7d9afa2de2766c5bb0b5a147a74bcd9f1625382e0a581ac9bd74a7c0d84dcf8ba6373a6f0d077000e46aa0b0c161206937562e983a91b9f04640ed416782ce4bba623cc4715dd372e08c91069b8f10bc93f8043057509261df82490b81008600780210281370e05381d89b730edc26a4db5819e40d26d7c3b721dd34b621f834097d732a45f58d2d01260dc46cf44f1a5da13c431b4beb97d61d44696472f89ca1cba6d3c701178d368e2288e6c9b3f1d4458a4d9785e20d0a6c2c8570e9535f63a88b7a80ef01dc15d4d79a2aa01a48704d77806e02226b9c0cf03fd35be7058e9701de3c526b5ce0b1bf203747264d6780c605e26b1d15d20ee0b026afc5fb09a1356e1cc82ba9aa703ec7824d4b806e022a638c5fb18e134ee2ec8763023234ea6a3c0611a7a02226a1c67b0e1d34f600480d49a774b4c8834d398f821e0a0adc5ff22aa056c8704d3780c605fa696cca917d234b41b88b128b8300dc15d424b8496170269ac06523f134b6654809317d134ae032920a9a3b00e418f4d118ac243d2686c757184534160a683309a0301e42bc81b099e317cc8ab4ce7a1f24b5c11d826725ee136e03784da99b73e942a84ccf9a62075a664c5fb00e5331637f86c10e9d330611f82be99531d5c654415b82b6033a638cc710aa132e621e848e996303047544ca98eb6308a652c6bb057932860de9154993b10f41a040d38bfe1b3c06944c38b5216e426140d381a6484a64ac4a720d932462d392e0991f0e4418c4c898d7646aa627c5f3189d1e76030808c819f033c3ce49cb87a607e2068c0d11395321e0e782f321e130de06483d3186d31ee088878882731bcc18e4129825204e40114c3f8d3230fa4fac4fb204126764fa815313392a564ea8bc7029e2a52278c49b09e131de094802298e316e42684c6985ce0ba458d4c6380823b2a62fc06b23f1316e8ad8ea91f6e037477f4c5381de3aa2627c0c903f11f5e3eb83f09897010c2174c4785ce2b4a621c41d0b1a148a3bbc5e30eed30fe1308087051530a63548c2898771d6c5c64c378be207e261ac0c9185f05340f9413d878204f2615c1530be207da417c5d9263d1ba6374882e985302a415646c98d921b2c31b4b7f85e2481a599c3c121a904061e9810088f3114423c4b1f8cd62092260c05309812b0601a9066944b19a49314a2388c6408a325c45722490676004819c841b192c10648538762214a171c07d05c5276610f932883eb17c40fa49c9875e4ae24e1c3bf2595131623984c49363014c80f496b806a48ea4a0c0332485247e02b91bc90370ecc40d45bd876e16f247ec03524dd23ce02f928c91e300cc8ea48e7836a4c0a09ec5e30279207e2a39148861f010418746c580ba207a337c3dd1f010b3633782cd0d891f6e0e587da82630ef409844b38cb612ca14ec65d053923062048ac091230124916487f85024a42424c489238d01ce039884890f30f748af481b8bae4cba3d1c5f90b16183a3bbd0d5235e025409a413b827607b23b1c5d102320edc0ed475f84c21d7a26ac5d709a91d360bb91688e5f41940fb47238be2053c0fb469f87be4a6a333d0e114990b8616e82e1012a4b0a2e0c3bf256a0c6a2dec5d903b916de036907689ab029c0ee44b380820ae412a44ad895a12cc2e14479805618fc334847900f61da43b3911d22da10642af88fe88f319a4015863f0ae615ac87f8418853b011c14e439ba1da17ec24186530aae471c2f084e709a90d3601a864d08310c1e2f08497249508f60318109036605fa106c3070479013e88e8c8a809b45cc12e4025809e1c8c6258c3b004a03a46144025809e1c8c106806d188e) (q (ReplayFast.packedGroup 6 0x10243a385bf0e8a0e8c2da85ad045e4e848b886370d064e8c3948daca74721043948df0a743196c32f939f0cd61cd46ab539f904a4e6e39a8dee9a1334249cd873b1b06360431f8a251b0d4e76334866b1a914e6e3a38745045e101c33086370d024e429cccd41272f1ca46ac5391a7224e5639f87271b254e469c88d891b2644fc38d8d90a7231cd49c893938e52377a9c8d13f0e5237ca684cd091b0636f442087350e7e36546df913f1b653426684873b1b1d342633488410d1e18f468492151a89342690a8d411aae1cfc89f8d4e993f340c684884f193d4e3e6a78d6d109e32d29c6c06504ee02329c5c05f009945ae152916aa713015c164804ca70f019401d8273011907961de81e4a70b11342508645086e000420b404d8cd601329c1c11918d2373a9c0c5dd03014db68aa8a4ca65717e41ee9154a27b05348ab835318ed0d8e24b913c832306441b1518d854a46328ddc3132375432e0158669219640623f4c06300721fa23dbc32502a90bae02f82cb13661edc175519b80c2022a41ec67723351abe253802f107a1aba94dce49089e392a89cc3bd253538462dc85ab0a392cee7088b3a883744e420d52758bc214728b4c01322d1437e2ed857d21bd47864e491e10e45370e34986d483b70ebc0ed4c5b80d609aa61fc7010a7514de2f8853693b3175c6e142038406316a3d1c36f187d11e602a8478833b072c0ce44ef87524db20fdc3cf03f50fde1de83f6873f176c3d1420d8062083214cc3af13b10336066829885f30be4277438d873e0094353838d058148069959200a24b00d493a42e1a24a0b8290fc14b243d210e1ff8842a597073c965424b8ca2092a794c5451e514dfe73184631d050c6e18d90e906314df61c38346a6db0ecc9b645eb8bd617b42f48ab4a6f7144418e49cb8192272a95bcd6b01c2036c0748dfea2e716d42df84d6a0a717ec2a84df581f603d46fa4f2980e21122708c011000e02ea704c68b0c6d354e794905281bb12dc06e4acda2e64adc6a98e0889e32b3479480fb1c210a5e31b829709e13ca65668f28a6f3187422453778766076a9bac2e516612c7617382e916394dce1c8838706354dc62538eb0945f08bc5175115a22a46aa9b7c5b50b7e13429b6c3b7165d4dae235908a825304a486a4a2f84660af2510c65b0d7d28765178a2105ce2872517c2e905ca28ba9b4c2a505463b9a9b3cc4b0da918b632b862d0d7d4d963299228a6c70914023831ea6c3295c0538bdca69704640d6516587b20f6c11d4a478e06291a6fdcdfb1c8e03d472d4e2b8eaa2c1a629cc531bf34d2c8b280f301fa37e2629ce2b18a54d7e24b901f23ee13429aec6230c621afa127c61d049d4ade8b980e101d238ca286c5cb0b9a172453340098012001c06a45058a1a141264acc9520f53a5685090b108be39e26fbc3bf256d312e32c842681bb196462540d79d2a037475880d71c65037606e80e31bed4d6e0339359807602329abc78f03ed3a567828e9501de38228b9ceff22e63eda9aac03b0f392a0e32e86f295032a045414e2b9c563ac40768e329c5703d407d8df698a73edc6298e2a85e70bcc0928112957f01a40358d96957b2af455f4acd81c203a473c4a8395060b945434abf959a0b9455f4cd78c4e18743794c07847e335a540c2e905ce2a022e3c5cb0b92171c603499b8c02266a09cc31d0dbe0ab409c4abd85d20b9c55e41fb8be2054c0fd4149815605229a9c37b01254d460a18f3a8efb06b43bd877d0f821e14198837f1b9d43c637790f0a69f15ac0a78c770e454d361e89332a5d7085c5474a95877a4baa4cec99d152925ae228896a8f8b0f3c3e2533d8cbe1bd2985d33d26162ea299ec6ed2679463603d918d22d54a6e2f191ae83d70e0c0f586369a7b018469e808a9f2b196c12a4531a0fa3e542989072a0cf01f483b4ab18032419a4cecab113390cf694d8ba8825b02cc09681e4821f0cf4087534ba2ca37fc0788e4ca69306e48aa5347a37a34da00cc019002603529a2ceb50e5a3ae20f5c1eb003a03529a1c4cf09190bee8028739200d043e08786e305f547361e791cc83bf0ebc2e981de9413071c0e48a08a6834d04110821714114d06529820b153d2a26544820b14610cbe0a6832e8277178c1e180b302754cfe1ee87a0989f0f546274a6b822e29aa99ec6eb17414cee0218714a673178c9255337817e352a0b0c0cf02c2008a8b8c68722e14cd626e8102a6674ccc67847c58f261f1468253338f261f143818d04a6630f3c1eb8bcea65f0a441d68384a6530ef48d84d0585de0d4c682532587621d2a186c35306194bbe12092eea523090c14350f1875e4a448fc43838036005406a42d187060bb487882d0a6330d4c198471389d21c4a985c6ef182d0bfe1e682fea227444c4e4530385de0b52977c0b70575481e1d791f92226481a91fd2ef247e2e32977c35d06aa2ec22a4c5a70a914b8613083df221913be2778516a5b33aac7e180f51f65369e3818da6a5ab1bb46c252cb8e8a0be41d252c38032002c05e52b9803202f295ac35306114a7e21e849294d7046c535529b86a22f32949c22f04620a1a948c11d238d4a3612080b7057d49ee1dd9242a4df00dc05e526387ba4b32705c55b1c15497e34c86daa4bb1b7c3875257a226075a922c7571755490e1ec92eaa48319f431b523f86ae) (ReplayFast.packedGroup 6 0x68e22d84571b8906460ab827d04e60a046c58d511ae2068c6db805f0cee06441238325065237a40d386811bca26cc3d687f108761c420d3c7451372069c38b42479ae2362c1c78397048e0fcc68d83e905b72ecc3a88bb484b3197c379423d9ae235441d0839705ba3794165823c848f35446db803b07420e5c1ce8345048e1c2c34082dd1bca35c41658d8b08960e3c1cb83f31a360fa45b2856922ce3762123c74513721c340d3cda10a8e113c6ec4191850209cc6a881a31b6e09f46c58397073a0d0c67b8159064e1eac3e58d711b161d141c7839707e6346c1f4819117660bf4376933d1bcd068e1408d7104e6354413e81a7034635446c58cf7064e0e741cb83430742091c26782dd0479091e6a88d8b19ee0c9c1ce839706860e8412c41a7850209cc6a8827d1b16055c22583a1072e0e742848de9068a0ca40d3824704b30b6c11ecd711b160e3c1cb823c848f069c14082731aa209f46c58157089614246f48329073a0e5c1a28d7107420e3c26782dd047b0fcc68d83e916a5069e1408d7104e635440d1c2cb034d055e14081a302ae08f46db415783460a040ab827323b2354211ec1a30502055c872827d1b1609cc6a88d71047a33dc3a28247196e0b2402b891f04b2469433183250a9a37a2123c28104e609f40d18d710812055c8728d8b1aa21d1c2df83a30b6a16b411784cf1bca19c4165825b048e0ca48b88de8848f196c36a423d80b6056419389b31b6e09640d3c4431bc9068e0ab916d21ca09f41398397073a068c6848835223a069c1a1823d0cd6213c123843900b649644d98ca71b1e362428c84cf1b0510e63a285b50b7633ac64d8cf5087233fc4108cef0aa2017c38b89b30d0233ea410c7470b7e0e8c2da85ad045e102434391711372196c32f8ced19f233f43218cf2887333d419484151041091e427866b048e33ac64d843919fe0ca40aa882184b633bc16584cf19f510e61a5877319dd091e33592592236364c1a587731b0508f613981a702ae45b46728247273a352402e8436834f09cc13e81570346342441a911d034e198c335823d2739069e139827d02ae068c8728745034e2084427825f064a208c21c86870a9b153438b4439a2da43944d9825f064a20c43a284390e2e1a043b98dbc887314a42a384390e7e36ca418c7451b1e1a0438b85290a9a10e46c1482382ae43944d9827d1046329c6c784cf23b2360a411c15721ca26cc8b691a5197a37c426787731b8120860d3827302ae45b412384371a91091e139827d1a82055c0d18d09106a44744109396847b0e741cb827304fa20841a2840900761d1c3a285ad0b7608bc4dc86371a8a197c1238d5711e2330c11e81b3021215148f9482188121d1c2df83a30b6a16b41178687069645c44dc8d4f0cb6197c6a28d4d1aaa190c6ab41a7850209cc13e81570346342441a911d21ca1d1c2df83a30b6a16b411780011042069c2048687069614248b889b90cb6197c4118d4f1a8a46d46ab4823909e208c65a8cab236a32ea411d3430da9069e410800104e609f40ab81a31a1220d488e90e513aa017c5aa8b61034e0b2c6de8681137236546458823093e479c8018dbb190a0ae478c41a780be20c41c7839704b60c941f9883d07d226ec0d3819b1b6633342a3823c96c30e843a28397058e0b7412d8681064a26e438b8d950a8e18fc20c8db309e61f548da8ccd1b7e06cc3d249d584e609f40ab81a3107a03f46a649bb96c2021c4dd482184e609f441089d496ab213c02f8cae93ab20c49cb805f0e52370241ecd1300be340a418cd8300be3502411cd4d00be36c2410c27304fa20844188397073a0d141078823041e20f43db8d92907b083c194873f1bbd20c6410827304fa055c0d190e51062213c65e8329194d20c665180e91a992086139827d02ae068c87288212732213c65e8729194d20861ce839704e609f41a2815721ca0e84418825b1a8234644108b54906309cc13e8157034620c46ac82cb099e37c2418c39d072e09cc13e8345041e1eda410c20f1a9e16d42d680871a9a340c3068605034e27523dbc7290e4e36220d1d0e5034634fa107c4810a8a06ec41841a39aba3b0467487291afe1cfc6b6834b0a8e35943db871082af09f414087dd02ae35c46ae87351af6197c3948d7f0e7e35b489f8d61224218fc27984190a2a00cc663415790661f7413e827305020e5c1ce8d091b1635440d18db700be055c37f841510420ca48d283451bb233dc3d681bb0fe220f4294823d19aa362c1c7839707e6346c1f4819b13a5055e140827304fa20cc68487dd034636dc10781571aa1083e1408de9034636dc1398d510e8a0b2c6f2820f064a44224dcc7470e8a08bc20386610c6d190e32184f50942104a0d1c28104e609f43a385bf074616d42d6822f08124e446d081a31bd245c41a586390cb6197c6ec8de31bce13d420984a11b91068e140827304fa10246c587470e8a0e5c1ce822f0dfe0d140d186370cbe1c7c6f344438592133c65b41a39aa20ca41d083970d060b746f282cb16aa110c043848116b226e46ec852f034633dc11e8cd4a72310246a88d8b0e8e0e842df8745074616d41cb85ad073a08bc330847d22e218dc6f483450d060ca416e8de505962d52684c7470b7e0e8c2da85ad045e342420488f90cc245c49c848f9a742350447c8d80a743))) (q (q (ReplayFast.packedGroup 6 0x512385c65f0e1524be0229270903f1c8438c8de68e17055c3a292870e151f2657f875115f91c2e76686f2847b1f24225870b014608f440f845908a6366240fcc4d089a311211ec7c908961c2c051823d189236542328db08e171c2c22581570b6a12f444889b924f219e435d935e897b055c2df85ad097a31fc25d470b903e1f2411e870b18a9207e11e87c922fe313422f8db08f931f2403085b5047a16fc26947c98896055c9ac423d889608f41a187c8847b207c13a823d1b4216d4204822f0b5a1d1c2df83a30cc245c46f4815723aa24bc6ec89d50e3a379a4eac3130e4a362a497c81f04ea08f46d08661089608bc2da84090b5a1d1c2df83a322e249e42888de70e3237a240fc23d089611cc40f92790e4216d4204822f0b5a1d1c2df83a30cc245c46ef851112471cb46f9481f8e8a36743e5892f1b591f2e394871b1b021bec6d547c9845e08f462286610b6a10242d687470b7e0e8c8b88c6504ea3154626844b24f211b4628851108731c6c630423d847a118c235844b068631320d1cc5d18720e841cb82dd034630f21a1c15726b508f613a81570f96315401d823d0cb6197c6f38de30896019c047840f0b7e0e3c1cb85ad073a372425d84610942376481d87a703860d2c67b834719aa0ab46c58de906560c145c0423d82ae09d43e58c550896019c01d808f08121d1c2df8745074616d41cb85ad073a08bc37491710c6e37a43418dc908c2376481d81c319ee0d1c6c5832b047909d61178655123d068e1658aca83231d14343834282af068c0c881571b61064611781910dd2197c0ab827104ea37244108d8682af055c0c881a3045e10e432f86e901f6359221cc19104ea10e43dbc6a70db51e9601591e68873055c21c865b0d1703ec6ba44398d16068c0c88271045e10e4374c7470e8a1024704468b8346064413a87470e8a08bc6db8de308121a2c32d863688f336046d087351b55110e07d8d7083531f2437486aa8347068c0abc157032209d462a82710e7631020d1c1a9032209d40d141a9832206a44dc868908861cd439f87291bbe14246f94443832206a44dc868904e21edc6c941a988be19a40c882710e5a06a46ae8d811b221e94122823f203200ac41a911d1916127c07680e118fa1c5465341a98e5a06440d484790886377440f819319fa1ca46f9854712b5207e22f80552195110e02a81910e8a197c3d28317103e110c3b4911d0de613cc491481f88f2067c0c98cd3197e207c3948cde8f4b1d1499e41a98e5a36ac4ea81850352067c0c98d9d199633b428a87a493ab1cb46d5845f0cd2015421b87f30fe21db441b807b229a20940138c811b4a332c4ddc3170965256e3a289578d121c3247fc8ff1a9e1bec6ab89530e3635624a9c745125d23fe20487470b7e0e8c2da85ad045e1c9c6ac91710cbe1ccc6ab47178e8a3c520c8c15711fe1c5c0c8872d18c124be34385430e19064637d8190924f36ac3998d9c924718fc23591e891ff06443a288ff03221c5c491892701ee3482493c72d0e2d248e37d872d1af51bee3a288fe898b014c6b2872d1af638fc330874506261bec28d8511198e13146b648ff86264cf23e5c4651b911c2e3858db68e2f064413f815703463152385c4591b9110ee90a8de4834735c407d8dc8832306440ab828a83231a4c1178655123e10ec385819102ae1d1c3a289b90c6e068c6b280fb1b61068e0d184530e2d068e3a28d450cee1c946d6870d0e1e14a42a38325034605548e288fe88771f2c385819102ae08bc62a8655123e312421d89b9124510ee61c867700be30f41d08397073a19ec33c834518ca0b7462e91a506520b2c3d682470fe210ea491c91f189230e43a2872518ca248c0d185470e19248e33b805f0e8a1c348e4870e923f1d1c3a28409248120f63a385bf074616d42d68dad1b2a10248b848318cce343a411c7450de5208639a8dd28a1319843a285088f971cec38547b78e361edc6c8851119ad1c5e34c89570ea2256a385c1571882342c07c8d868a9b4dec93c44a7894e105a284c5110de5110e235927c8687150c38b419182ae0a2c3498190848f2d643808b5e832308bc1ce83970686055c145865503221d1c3a289b90c6e0a2c2da85bb081215641ce839706861a641238509088631946e084531b59110e2218329065a33aa284cc391a92114c6a24443925e1c0449342478b6a16ec2048559073a0e5c1a1892312a6256c3838d931ab20c9c67f41a3834631446d984531b39068e0d18c4508ba36520d1c44f08d231220c8c7451a85055e3a28397073a09cc13e81570322068c1a182471e2a110c1ce8397068616d42dd85510e21110e225834b088649e489f8509087310e46c145098696110c289913f273a0e741cb834308ae1c442948d870e6a355c66e876119f9110e9ce839d072e0d0c221845119da35146c087450e6a1c3c3888dab0c3a14a437987610a2a332a221d39d073a0e5c1a187451b06352467787110a521d8466687350e1e36fc30e85150de510e639a8dbe87e7375c3948d8687d3280c9a0424784fa064439d87211b25068e0ab844b04fa09cc1cb839d00c6068c2848345048e1514107901722e5091e13e81570896068c2848191034e068c0ab844b04fa14249ca8190834706440ab83e90346091a1f4c44b0076459a123cdb308da36c20d3d3931b11) (ReplayFast.packedGroup 6 0x190e01d823d02ae16d41cb848120764db468f8c7f18dd183627a840907e612f40ab874707421d141cb822f1bc6368463f865b191a1ba431b8d71094635443418de505ba18161658ace89eb10241f984bd047a1d1c3a285ad0b7608bc3e588230c8636846f284a10d0618dc32f8de70cce376428e84f51bb216d42d68d1b0c1a181460246678b6a0e5c24084cf0cce346a321c23d0b6a0e5c3218da911a61204267883091a708bc3a2874708121a0c31b865f124d20f603384810696023c81d81c3068d190e32186a70daa055c36788a08c870fcc25086a7081212f411e81570e8e1d1411786d50d0618dc32f86431aae20f43998d4e907b355c03385ad0b7612043d38cc30a4a2fba416c1c3011d190e33584a10c762bd43478481106a20cc88e90e5099e4e3c3218d7b01d232ea411c7cb08121d1c3a2822f18aa317434186370cbe318440fc71b0e6631944a98c508fcf02548d580890046048c86a47cb8d8248f2116c6630cf219ec33f8dbd1b82352434e86dd045a20b237dc06319051a3637d868d103d1f266f7871b12a63fca379cda50cb61b163e5883c87e701546d882751b921b1402a8db104ea372420487470b7e0e8c2da85ad045e197c8b886fb07e51bc63a38a208d8b374c38d87331bae254c6e242598b7e16d412c464992ce1d444b1405580aa36646b080fd1a1d10ee02c8d3284b321bc26942518f9636b2103c7b7047a055c11786550875067e33c936e80ab12f411e81570e8e1d14117825904a2195402a84a115ea2354324405584a2195412c8645040e00cc08a823d02ae08bc378882309e63b3420c86fb0fba1f9c6c3916d0eda0154626803b091640ec8c98cf30d8a375a02ac055033d1bc608a87470e8a16b42dd85251ba6275427d88d70c91094612c82070066045425e823d02ae16b42dd82510cbe149437886690de627d46e946f3a3ce444450f46f19b92379c25084fb1601094612c8645040e00cc11e874504a219a43479021106a13cc27d911d23ce1bc2128c2590c8a081c01984bd086208f40ab8745045e37242508af511aa105c24887e1007620ec128829f24221b246f24259840e08f40ab8745045e09646e6865b08763724334902109e613ec378c6f31ba510ee3a387450f921a4431b88df0ea2238a12cc2590e16081c08a82591d9a10c411e815708761a342468af709ee13ec6ee443b840e045412c8ecd097a10c411e815711a62a4c27d8af711ae123c24688d91701096610384bd047a055c21d82590de2234c54984fb15ee235c46c8de317022d9246cc1570e8e1d141178c7f0cb6192464648d382ae128c58084fb1bde2c0c3688de68de319a4476820708760964334823d13ea2a4a12cc74504b110ee1038115047a16b42dd85250de208bc2da87450b7e1d1c0ab823d0862197c21d857f11a618dc36584d088771bec32f843102ae1d1c2df87450b6a0e5c1ce843b0dfe256c46c8b110e062b9c1a2919709a1256e37f87470e8a0e5c1ce87010e0a238c5758345104b465c9b7443b847a055c39b8c7f0876326407a8d7e88771d148a7895b0e1a35c46a8868108751cde6f1914f1fe51bc627986692041081e25e81571406081c2518b608c931a4431b42079406055c37892870b7616b439b851d097a081c2508b60840f055c94382070c9213cc11e8acb125e196c6f1882514492b2e0ab92871526081c56c8c7f159631f256ccd8d0e6a378a549c1571bde31fc64b46498c7e19246f3420782ae4a1c022843124e6483c09b8ad916ca49cc32a823d02ae16d41cb839d0b76122c92d8aff0f4e269c8c9855900c20d1c57c820715c62a4c3838cfe95b3055c2508b050e922b62501c1570de24a1c6e98afd1406372257ec6f10e6e13cc3348157250e374c324823d0d1e209641a8833223a45b45a9473782ae1bc49438431047a20946e9873715fa12444ea4afd82ae4a1c6e98a03a4e6280a4eacaf70dd62bf239bc8250de235a4022815713aa055c9438dd31b0e30b439b8dc4985b30b40ab9287008a08f42da8397038231ac6e4848b24b64db468b4c6b9b0e19a49cf883321ca022403080651966039464f44a7805e129a616c157250e374c32d892f14071cc46c3482582ae1bc49438431104a12842518a0316ca2e04368936e9703195411e81570e8e1d141178def1aea2e0431b867f0cf2355490a8dec9703234c46b848b09ea376a5b2c15716ca31fc3458c5896cb309c07d8c789407128c2508157250e280c5b28157250e31fc6c6939b1bc52d9663e8c9715971cd46464a0382ae4a1c218823d125e0c4432d8def1596280c2484b0388624dba56ccd9102ae23543a38745072e0e7411786550c6e19fc33d83451aae37cc1948ae4904b055c25e8b608de312f40ab8cd1160620943788b0102ae2c1437d917c904b334458184bd047a055c2d685bb09e614947668ad9104a3352581c1570942128c66c8c7f18d52b6657a8b070afe2c0c8a7870119bd2096334882511da31aa412c63f047a055c63f8cd90942472c41246f1897a334437887450de633440ab838f073a0c74129803b008230b40778c6a8de3055c1c785ad073a16ec32d865f055a336466e852509422c0458286f115b12d86583875116092d5602a8027033f067c03d4b53883200046994ad7a3e223c2565cafd15ee1bc456b4a038076275618881bf237a)) (q (ReplayFast.packedGroup 6 0x46c2374c3bb0dc34acc96646c58c7e00d486146af8eaa1d644c5468d8946128475b468b843621ca344cfcd26e23f8a340c0550579199e08c89d88cbf1734312464988be3982321cdcf023237aa312c21f0c4918ee08d913c8c4b182440b82988c1b1e3c30446058676024a2dfc117035916d664783f48a9b01549194501a3f24b4c280452f86ca481227ac3b909e914862298e348a130bbc1aa8705239913d61788365063913161118608897b0a0412944a78506024a23cc937082224ea221d04908a6413a21cc97f0ea2261220ac5f70b850fce08c8f42874711ac6d1434585e20efc97243439b72029c9554339894a3f4219ad01d03d50cce323918c86430cd419942758236045c50a425f95b6283c08c89a284b301943704251877a4aba11ec3bd0eed081e2518624834f191425341a383463dcc2978fdc834714b42958f7c833f191c8b541918c8228920abc035083104de024805511824a2202ac191026e371402a89b902ae47540d18d870626374c399871d033d068e395873f033f375c33d8dc88323064409b819f1b9106460c8815700aa47541c7839d090a185c2a6419f832204dc6c388210a1201520c8c055033e26e40c8868902ae475418989230d1a067e02a89b9032219fc09b8dc8832304dc02a89b90322097c6e44191832204dc0ab80551bae4754189871b1ba506460ab805523aa0c4c02a89b90d0219ec3438137047a35a46d88dd31a9a37246e8863d120104de02a815723aa0e3c1ce819f032204dc243913f0a260c740e18090826f01544dc81370d0e096209bc13703464e5409b81a7034706440cf80550cc2055c2d685bb07f609420c8c0550cc2067c2ab936f0322015209bc19f040e01540ab8661112216b42dd81370912121c6f181a307f624bc29086bb24fd068e0cf8055026e12246b884871bb2068c6db89b90cc2101c11e87470e8a362c19c88251aa104de0cf81a3040e01544dc815723aa2244024823d014649e419081370d7636ea09bc5bf0b6a0d0c09b827486870e3c2da839d0b760c7489f83430cf6153c35d87371b1a1cac6ed43439b1635c46ec83391aa21a243958de88673105490a8de90d023792190c05524f2028c0cf81a302ae198402485bf0b6a16ec1fd892f0cea070c13ad17b011d068e02a847d0685067e19c815700aa47540d18313033e31246308275103e31520d1c19f00aa26e4330840702ae1d1c2df83a30b6a0e5c2d6839d045e0ce46248c410dd245c43418c39068a319419481a2833f10c43a38055080e1d14330882500aa26e419083390862067c62a4321847a0c8419c8c3d1872485462e4339840e055c07d80ef1aea31fc63c432186420ce407d8d3e867301544dc8681086208f407d8d7f0e5213146ae432180aa26e4340815723aa31943948c41062610e212fc275033d0966340936e84a324bc290422d8b6a16b430841918cc2101c3a2822f0d910156116827504b20fcc221822f045a0644374865f02ae015413a825900ea0fcc25e823d04a2128407d8d7b15ea1c6c24a89531afd0946117822d03221ba432f827508f208b40c881570a960ce4128419180aa08b413a825907e608f4221863b032235846a2938900a632ac41584cf1b5106461f98055047a0964116827508861e9488e8835163e23fc47c405580aa096434583f280ab06441168275081209641f984bd047a055c3a2822f18fe196c37892ed0dd21a0c02a84a3191a324c63c8c750c7e31ca02ac22f045a196c13a80550d8a36820c8c22d097a055c1d08397045e06446d286670cb61b043748d6105ba18146a24191864208b413a840904b206446f188d901da35c20c8c259005601d4116827507e60c8424a84bd047a055c31f91630fba44748728835160e064441c86f2832308b412c84f51aaa19ac029825f064a1c0c0c88ff289eb08b411786e90cbe1f22190c4bd047a055c57a422d84b201d41f984bd00aa08f40ab8d95045a12441908dbb18fe4984642432180aa365411683f304b201d424884bd047a055c2508af4845b096402a8d9500560fcc25e823d045e19541908dbb0c8a128420b87e1107608b414f921109ea36f2116c0551b2a0fcc1908dbb09420964015823d0c8a105c3ee90e50caa0ffc0ab87470e8a08bc94c924d001e18dc33d867f045a37046a48dbf23de0c4c6c1425987e612f402a822f04b2195413a8d95064236ec250936f09eb1d1c3a286790c9218da190c05504ea365432a83f3097a08f40ab87470e8a08bc63f86d1190a36f425186490c6e19ec34883211b81096602a84f518920fcc02a8d951b6e190c6dd84a1007612f411e8157071e16b41178d650c1a321412c8d491446235465780610fcd09669b7815704b1183631f86af01b618346de886f195d190e02a8d9507e608f40ab8c7f190a3594801911d106a036c657860d10de21046de460da73a23b227ac3f302ae13d4306864318b2311463f86f3184e199447646f388120fcc0ab87470e8a08bc63f865b0c6e198c34188ed1925199e20487470e8a08bc6d28da90cb61a0c31b464380aa08bc3798643081212f43a2822f0e16199c39987271bde37cc378868725d9199e20487470b7e0e8c2da85ad045e376c6ee865b0e3645c46ef464380760fcc25e823d02ae16d41cb839d09020d2c41e864320764db42a584a319c62edc681832d1a49) (ReplayFast.packedGroup 6 0x139c34085f5095904fe1ee83d907b6087c20483c5072e0e540a3813f046a24543aa86ed123108d689791fd25ea17dc28184ae84671bb44594147828e04fa10fc4090bc2176c48a81470eaa261a0a3c6350c561c3c0a386a91fe61bb448c87031211051e376890e827f261c48b88c3125224143a183ad039217cc177870305221f4c430874f0d821b5a05dc751130101363818928802f005c026821f012617fc0a383b9077a02ec31586230f6e0a0c34d848b0c260e0a05dc21f0126051c1de83b9027e17fc02686a70c56188c31a81c306ee1bd405d84090a46486436d40bb8c4618d437a800d045e006c05d82a8828f08cc11a8147074917fe47b875111f504fe006801f037e04fa154c5ff05520a9c80645ff9d860a94768421f809a0fe404983bd0772087c16c4383803e003409f822f1116233c43288db022e0e0c2ff42d991ba1d44470421f8c46003400f863505b20dac8d386f5045e087c303888d0e523efc1528fa88e5308bc44087291c8522061528e530e530664362c8810ea22212303cf491eaa03dc710421f802a007c117892710d61d2448b88a70dde045c4b685ff043e08244bd88c30dee05fc99545ff9e760a9479c440991fe1bb447c421f90d6087c49f438390ca087c445433588c6430a180d013207e0a8c76c410b8ea22462026c02521fa013408583bd001a006c05d8c5285b308c411783008217042c1de83b9001a006c05d88e31245042e08583bd001a006c05d83b90c4618d425386f5268a03d47f0872d1fcd042e7de83bd001a006c05d8c5326ba0ee431186350126254c08582831f761bd43968fbe82173edc1de800d003602ec1dc8623002a18d4044808d037e070c37a8fb922b23efc301930a809b009487e83bd001a006c05d894b0706250c87e83bd001a006c05d801505b203cc6fc804d208e0cd4471929302161b1219ac015094e488a026c22f000a00b4006801b0176080c9ae849f009a0cd42539224866b08bc002864d005a08c4814800d002a415433588e321864a4c22586c4809b08bc002864d046240a424f86310c56188c31a904d0cee013419a86d108124152026c2312052017c11780050c9a08cc16382dd0da24154228804c85b343f41de8ec90126181c45288db04360b621c1c02521fa0ef44a5800d003602ec00a80f101fa256c9ae849f040637e444986d101263b941c182c70bfe112c3ce86c586ee022a2ffc2311d8a19ac11780050c8218ac31186c527163b743948ee0870703f411880f11d8a19ac1178005001a00541c185ff22aa4d24915808b0896042c3628edc912703f411880f11d8a08cc16e8ee90596240c11188929297003400d80bb12a6252c4adc0f101fa3b9a4a9d38126b9252e006801b0176250e76780f320ad24fe37688a6828f003400a801b039602ec0a34915922a1bb44bd43f38ade0fca03bc3bb001a08cc117801b00ee28ba49dd1c71b5d084e2f8814f042524de03c8e1a9267250c3ab8986924f23a437688f690d721ac3768880911b23a443381171119248e46788dd0c4618d437a86ed1d7124464808fa705463ef2480c2a9054e3e8a47fc9170dde25b247cc6eb1221238e46580a51115237e177931891b3098485b48d79ad64adc6fa8e0f01da3a6205ec011000e02f246acc691b5d234e0a983550e0a0f3c87548c18e8217443d745a18956168427f489b8bf21f9a337c3bd0bbe4a5c33790d4801734dc00591668cdf4cac412866e9123029463d932090e710f4829483d8ae60d849c148398422313a109c213079620c663b81f689a710f426945018ba60474280472f829e1cba15bc2b1056e0e92195c32b064e40b2416cf9306523e0a37ecfa50df9200622b84e3100234ca412c095007e003a411c0612231208602b89b282af00c488e9137195a055a40fcfe91e16038c71d43f3843e0fca162c5f505891f9e2ee86108f9717b49ab8608801f003c871423d801e08f2094c00f02510a5e007829682db003c0b64161801e05823e4c00f1b691e960078b668d93003c364478f801e35ca0adc00f02b5034600780d0819f003c06742e1801e0b823bbc00f25d9049e00781268d63003c3584135801e04d239bc00f24011cae00791a88c6f003c31b4023801e008a2dac3b90b691ca601e806708fa11242ab8307085512f601d84bc8e4f319c945471b807a10a22ddc7450b5a16ec37a81e10cba147a38bc7170aa51c2e032827b0f4d1bce13b882c8d5f1874386468ba60e4b045ca468189ce15f428e463382320762132c00f07be0a4c17882d7190e07441c6919f00462afc132462f87320e2c18c427584ea26941ae89a284eb0d7c1b08ad484bf09d412f462986d24952310c80b0ff911e61ed910c88730f5c391440b85520a8c82b440988a2430a203c3a10d01030e22b84711cbd00861f09154803b070486a400f8d5e10e495e86af08724e040074017871e0fe2007c6af0872008400b801d001e4b2496683dd01aa1022007c0210c5e1884007801d01861afc35784390c26024c36d832318a5008635784390c2618a40078633003a1bcc49b889b017a029c4a5840710e61a2c75884dd126616242c1893b004224fc38681190e023a82203c94b0c2618a431984070b0a162c2c7893f0e1a11e43808ede88131024205919487db0fb41f790388de71d5c3ad898a88f311e449946f18772))))) (q (q (q (ReplayFast.packedGroup 6 0x3eac19a83fb059911ee3b98fb0866b19947f841f184e647647d84183845600c47d580591e16009c7f88d231a4a060c7f684cd03e20b363998ff6830734943308d230aae11f405185e1030504de39d8fc88063016478580271e9600c409b822b8c8e38ea0d9c4711fd104de0168fb11fe204dc89b883503663f740c88fe883673fc46918d2508fa33240f8872d1fed04de940822b033e3aec14f8ff3096e3c6202cc0271fe201647d58641026e038471d847d1fba3fa421d91c1144904de02c8fab004e3fc47a58031066a00b47d88d231a4a00f406d8ebb026e3f7466481f11fee4e340d441378f163fcc0cf879b22da11ea02cc6610092009c7f88d2301c238ec0d9827300ca04dc2a68fdd0d0a01647fa9387089634cc06d87ed1d761f9463f82cd1fe506ce0708e3b004e3fc47d8884f0f5a1fc425880271fe211f40d9827d26b5199644b8fec89633f7423dc43b1fd10cd60708e3a804f3fa40138f0b060703a47e04027804e0184165ce3b04af191c7e0402784ae3eac0138fed090a49e42888ff7059609fc3988fc88597095c7d58049004e3fb424292790146140c691886d1a4a0b2c7ee920f06063fa47d88fc11fea348c69283350bee0d8a19ad21509c22faa181c67924d5009e6928d2304ae3eac16580271fb90b2e024847b108a49941839278804f095c7d582cb1c76348c4368fb11e960684013805308ba474a165cd2310da3ec4692828107363f747e08fe908aa3494691839b1fba48546978ff484af3fa41078fb11f82486c446420f805a3f020d9cfc90e7e3fb489f87351fed060e8c787de805b06cc7ea86471c7600b47ee83031e16133c7fa8fe91a4a348c1cd8ff1007a11f4033823704ae060c332846d1fd906ce1818f0b0c9a00d43238e3b005a3f746918d251fd203d475d8037041e067c26c8ff3053e1c5424f84b909620b2c7fa867103660cd42308ff11fda150487642cb86063c2c01684cf1fb9083e1818f0b005a3f743cd90e5041e096e2678ff4841f3fa41818f0b0c8e38ec0168fdd0ce20b2c0d989b304b6118402d83251fda083c7be430381d23fa20c5cebb0f163fca083c4651fd100b601681071c7611647f44107805a041c090cfd5089a3fa2083c3030ca600b4225803d245213cc7f484551fda459c191913f0c2e3df47e48ff71e9600c4083818b024100b6323802d1c75191e07d8fe886073fc46cd8ff108ae3fa2016c02d1b363fc211cd1db144900b67a78f0b00c200b475d803723b21e6c3ee91251faa12243c592231fe60a0c323819f054a3f2401882391e960c0c8748ff6805b48547fa9237005a067c361c6d11fe51aae0748f0a836748547ee80fb1c76019c33880e901ea3c2c75d80370cca3f5490e8ff10906489404582831f9206cc7be92590f52447489b912483671fbc0d98fed248e3d2a332c067046e095c6918d25073611f47f8808d0116190441582870372016c7be441384e60ae47e08fb11e32208478541a98e6a3f22001c4a10d3a1994231863f07fe1aac9c291e711fa104c3f5800300663eac0d48f4b250e3fda355c69d0fba1f8441f883b0d861d4435548978e7e3f22449c48b111b03ec71d488b89d20d8a442c36d0e21220615f91d5097d102e2058ec88d0317bc61f45b38b661a0215bc055056d18ce2e986328747118c1d141018bda0402436c05524691bee01c86fa858b15f41624869843a3752385c48b0e15096613b82588877115c21d48678ca22772432c055249d12f632a84bc880f0e3c203438180aa34a2168c38105a1218612b921e82530f0409442978d920a5a416c3b51851040610c81008497193c12547d387b22a523dbc3cf1a091ca6273857f10e51bf62fd91468df321a41089329116101de03b80168d0316e4263854e8c0f0ebc26a45ff887a1bf2257c73b1fe110262728500872f0d9c46c43958eae1d6c4c343838b06184a195c9111d6e240475382a51d510a8e1518ac08653052c29a42138ad6084a11ac5732705087e05281d68037123c141848c802f087c00d801707b60f641ee862b002a007c31a870f065223ec48382e5046a4ba40bc4235846208d41b888e0865318d400b83d90c561c3c10f801b07b60f741e28231002a007c049837106e605e419488ad0be623344328703029a3e2416482cb21b50ca645688650e0605347c94235846a0aa44168f8a85530cb41959026846b410c1958f92843f006c00b83d925f22342085c7511251006e085801b11c1042e00b83d90216006c495410b8216006e3a8801a8217042c00b83db11f60b94483410b8216005c1ec83dd028f18ac31186350e1e1bd483482312056005400f832d06523e44820837702f1006e00b83dd1186261c00b83db120a051c00f801707b200541ee817907b6006c06a83c50c5618d4387821f11d621b417280c904223bfa10fc2310192087c17288e910ce0844999421f9e223c741968ef4828f051c00b83db002a006c1ee80d502160f643118635043e23ac17280c91dfe3c6c10586f90262225a10fc635002e0f64315870f028e0f6c00a801b07ba0354064821f05ca4a94465421f8e063c720a3c01707b64a94466413f8bda08644e5410b8dce005c1ed83d907ba0f144938409027e4d740858987122e230c49489050e860bbc0e4932f0f861d544698915028e25ca085c6ed0215051e2f08397072a) (q (ReplayFast.packedGroup 6 0x3fb43998ff700de3eac90e86aa800701147f880271faa00bc01980351d763d2c7d58273250e31fc7fb8ff303520fec7fb802b008a3fc46918d25061e09b47fa80031fba12040f840039fd201147f8802700063f52015c0451fe2009c7ea80471c7600ac028911d19163fa425191e71d763fcc39d872d1f923fdc02980c51f55014e18984b280a33f0441a80271faa011c71d80451fe221040708ff51e16133c50f8fdc808f009c7ea80451fe201ec7ee8669008e20d480c4047804e3f5402980511f62019404787a71e9601147f8863f223a23c47fb80471f92070c1fd89a702ae3eaa062d11d226e23f41a684d9093e13cc14f862c80f701447d8807b270e3eaa03dc05300a23ec4032808f0f4e3d2c450854b00e615147e0807b1d7600dc3798fc924aa49b2047c0511f6201147f88277026d01ee0138fd5040e3fa2029cfed00a601447d8827700f5014e7e08fed00a601448a88fb080a701147f880271faa00dc01c803b1d763d2c7d584f70545014602980511fb901660228ff1004e3f5431f823880a7083c7d58fc100b23c2c029935a80b3009c7ea80451fe2288c7f44053841e3eac0298ff31f8201147f8866b004e3f5431f84cf1fea20ac42080011066430c872849f08263aec4768fe880a7083c7d5803b045e01147f8866b004e3f5431f868f106a20cc88e90e5034e3aec0288fdd26b609f47e08fc9109e3b047858f7d104a459c7a587d51fd901460138fd5008a475c7f84047808a12ba005c1bb001501160238fb1018a014402980451c76009c7ea86550076494c7ee80591fda122c0848f4b020e070c1fd808f0d363fdc030867911e23c2c3bc8ff4820f011471d80591fda496c7be848b00a2014c02381071f6104260228e3b00b23fb492d8f7d0916014402980471f6249cc083cfc906920c9c5714059808a38ec02992531fba01440238fb1004e3f5403d927307f601647a5407b8e7a3f2202ccad71fed01460288053808a38ec02381831f61014622580591f56195402892511fb901460138120808b011c7d880271faa01147e4805108a611a47ee8fed1f8200b47d5865518ad01460138fd5008e3ec402881071e9601ec0298108820f01147e480471f6249cc06240f58f86237a03dcff500a201147e480471f62014c02c8fab24e63d2c545876721ca03d2028c0471f6203140838f7d008a3f240238fb100a6009c7ea802b24e609fc7a581891f8201ec3b4911d11e23fdc8dd8050820f01147e48fed008e3ec408380591f56195413f8fc111ca3fd433c869b11263fa2083cfed0fde3f7402391ad1f6101160238fb100a6009c7ea802b020e01143d6876b0fe2130403d8fed03263df43f7815c820f009c0838fd480df009c7ea8417128212842518f4b1fe626ec75d4045808a01ba084c7270c8a1b0a022c0451fba011c7d884cf1fea03d64728fc0808b01647d5822f008e3ec402980271faa00ac0ac88f302aa3df4163832502fe1fcc3b680f500f63d2c0c28045021201bc0678ab082ff011c23d415d8ee63f7202cc059008f011c13d82ca81eb114c5aa40478596011c75d8fc101ea3fa2023c0271faa348c4328fab0c9a0194135867f1a6a0f7c19280471e9600dc0bf886f05a60b84912915301123f74225848b02ba3fb47be805d031505fe01b806504d619fc69a83df008e3fa40bf86cf0e6d062e0d1884282ff00dc0138fd51a4621947d5867f1a6a01940238f4b085a3f249478fdd089a062c0dd817e831700dc0138fd5011e122c0bfd2471fd9011e023852904ae38ec38590ed1fda1bec0d14047808e316c1358065103d011e0138fd5008e49cc7d5864d006a10b47be82571c761c2c12c81bf1fda112c2418fdd00ba10d43f5911d083246d42798ff7062a0df41288142808f0b2c37d806504d619fc69a83df1a4621947d580390462009c7ea834705ea008c023844b1fd20c0c78580951f82081c75d40478072454a013c2571c76011c7f8802724363ec2013cfc102fe009c0238ff10c2e3fb412b8e3b0912062c3f481a30aaa3df40168fab24e621847e4418b808e3fc412b8e3b03070a04062404783063eac12b8e3b008e3fa42438fed089605fc7ee8669004e062c419916d0a3210ec7be8f0b041e3ec411888251f82284c75d418b83063eac7f4817f03223f720c1c04704ae38ec01381831fee146c14e8b21062e4a1c05c80870285060e02382571c76121c0f8417f84ae38ec6918d25073611f40238ff0818b083c7d5406f9e16038c7f4405181da3aea023c02721d23fdc39a802721d23fdc0238fab24f2144c0f840479f92009c8748ff70c7a011c0c181b3041e3ec413b8fc11c7600a402885130dca4b7c24f8ff3033e0a943cf9137107620d435686190d1d01460c182771c7600a47e081b3004e348c6928fed00de3df4028819501da0ccc0c5406f8462011c08488e7036a01bc19b817f004617f4062849d0a15031602386e5033a03120d9c18300b209dc0d98e3a8307060c71d81b3004e43a47fb82cd0a262752166c02721d23fdc0f8c7331fd9060e013825900b3083c7d84027804e3f02024c529115d00c639c8ff0804f060c7ee80271fe23fa422b80271fe208ac166913f1fee18f40c18fdd0cd21a3c0188fab04560b3424380591e1601840248833011a08ac0188fab030607c47ee42cd804e3fc41158fed0062) (ReplayFast.packedGroup 6 0x1e442c5887d041207dc8ab929d124908f60d481c70bae0bd415182d3077608cc4b485db0bf208f4307423385ea06a40d1829d046615a42b5814b10ea4cac52682590d462482169c1a9034623d416988ee85eb06a413681a3126224f4169c56905390a8e2eb81c703520a8c995814b04660b363a8897484671d0c20284030bde205411942a38546175c0e387430346101420182cd0bde0a742d285690f1a293440d42cd835247b44b442a38bae071c3a181a9080a100c2ad823d053a25a445f858b0be621f42d2820905990a763a184050802100c2f7870110a908f62ad85d7038e06a40d1932b0296083c4a889690b1621f426e821b05a625d2107c7430bde07420f5c5cf0956188427f41a98c2616142be855b27020a7411e81a912ba21dc15187f5101207ac4b041a9847a0a7410786130b0a15f42ad83ff080606a443d82a30fea1fec16c88a3222e028425585d512dd0b661ff8403014e175c25541a9841e184c2ad83ff080a173c17a880d09fe0454956830303520b62181c1eb11510bd611e829d041e184c2c2855b07fe100c3fb87ff054612ac05080a7222e218a11ec29d2702083c30985850afa156c0d183ff0806253443a894f0b9e25540f881eb113a203411e9116853b4e0414e82f509ba258217ac1a312a90a760d186130afa4e0414e85850ab60bd443a81f1257a227217ac1a30c2615f49c0829d0b0a156c26e887703e24af444f429d853a2572170c5dd25e10b662e986130b0a156c1ff840509fe046444141eb87fe10140f5420f84da083c4a242d387fe100c1a142cd8f1a206a11ec7ff014212aa103c2071152175c4b041d1880a100411e407b892e492c27381d1039e01ec0b48447258d01ee03d8023084a147a165c11f119109b63ab826c8593060c94242a387fe100403c8474853b13744a74259864a096214bc429084e001c9bc4257824604820d1c1a304ae09b63ad898884d7071c3d742658dde140212dc71100ed096638887070005095e3ab81a2847b060c4098534841f1d444a441f18bb20ffc20281f083674b4c6e741a98bb20ffc20286eb09f9068e0d984050802100c0d181a9118a26240aa932b0bf21d0c454814b03c6071c4b785d30c26156c2c189750bde205434041a98352083c30985d907fe10142ad858f0ea2221c0f8c6eb043607c43b1420f847a17e40f1820e847b06cc3a888c8835306cc3a888c902aa22aa0d1c949128a068c1c1893c834706cc45c80171132071c0d185ef0ba2157c0d442399022201a119c40508021c0429e41f78be60f5c3a181c9080a100c2eb87cf03ee1e0c0a789c9122508ae2f881c9080a100c2b088c1045508c620284010e0e14f20fbc1c9080a100c2d2879903ed08be0e48405080617c42b587af0457204c0d342078bb2175444f41b38366184a0f8d2b10f0d06ce0e4855b0b0616242c781b310fa21ec2f888830ba206a20d9c5830b1206cc40481f10ab617c40d388190f32053c103896f041f1d444b842078392101420188c10422456c4c441f18ab60ffc202896912ea07ae37585d109f906ce2c485830ab6204c0d98599034e25a42e88974836716242c181b30be617c44bc41b39026156c0e481a712d225d40d4c3ff080a100c3a086eb256220720d3c4050802053c29a41a3a3c624e20cfcca90eba067665487590eaa2fb20c8c5e3009a14920c5c9c91a72237a0c1c403080a1eba0bfc06d108905b69b98d9680a74da4205405180a2014a0b0c03d0912194c42483072451050601f92b90281049e2fc812722a90576327869a82b70f0c8d741598bee406a015c02b02b2264c08e89e282b3045c08d8a5a805728dc4e3811917250036006802a82af00344124155801a19ba0a3c00d04c9003e006800e826f003411e4135801a247a094c00d052d049e006816c824300340b0410b801a1f22084c00d0f49041e00686c881a300343c740cf801a056a062c00d01a102ee00680ce811f00343bb407b801a049a037c00d0d6101360068134806b003431b4023801a008a017c05b23b9007e0e18612802f17e498a400d85b201bc006802e802b177c962400d8c56003400f8635002e024c1bb836b06e21c3c99492c90176005401a8003009a4ab40a286f700f5005600a801f02f218d431186310c5607ac37a82310df2023c0a381090d8a03140a6810682133be41648f86820f1d4446140c58422231a047c08f10d502ee085892a811f084411988c280f71c14381897680ef1c14001406f80ee00ba02cc5db0b2500be017893280a71a3475640518d121a3419c404d8eb202ea017c395005d011e3818002808b0bbc1c24035930e18ac31a870f009a000a018c701000500be3a88946805b0dac8a2402b824e44ca013c28b00760a1a001c0451fe2009c7ea800308c63fa2001cfc104563fa40158ff31f82000c7d8802d1f5600ec11780451fe219ac0138fd511da01645118ebb1fba3c2c04a84b30572019c78c8ecb097204a2015c0451fe2000c7d8866b1f82009c7ea863f0d1e4e2441a88331e1644748ec8fdd1fd2479c000882b04b5000e0228ff10056000c3348fdd09023fb402280308007000c01580271faa01147f8863f0d1e430c419849f22da3fa425088ed1fe63aec01784811fba10ec785921d1e320ae47d5402f804e3f540228ff1000618fc3478fe911da3aec41a911d1f82))) (q (q (ReplayFast.packedGroup 6 0x3a7217ac1e9005a0b6418183bb24c61a8c0238ab304160bd2181c1e903b10bd695e8a7083bb0ebc0ee42d983d2081c60e41e984564e04181802d04d608ac0f482d90416024c1b9885105e90c0e115826b03d2074c01683dd24c60e7c88080c103e20b740f08ed083d30c0c0f4426b8eb609aa181d2bd04550bd60f08fbf05bb1bb43758b9e825b0f0c09640b5816a449a166c1e11f7d08ae3ac822a85971c0c592422f948e29ca0f9cb770e06091a0f8c1f10152029c51341f1967a0294532402d805a4e04117402d83e200b40eccbe50eae3082016c1f1181227dc11782cd059600b455982dd14e2029c2eb81d916ea0bd461041d987a603241728b45161e0eec9218bc9029a07cc3c8878503b2272408a8ba705ef0dc411f85b485bb08bc0f889f7059a0ef41fc83d9008d00b611781f113ee0b3460485f902aa0f749958d7914e2024c1fc80a707720eec5d380c1022e3a6c0168b0e859707c460489f7045e0b7455982cb16ea30841288a710bae0bd69648b45263e1e0c86e8cf1179248e458742cb9842313c3c887950f0a1dc42fb931505950b760f88c09045e055453880a724c632c2023c04718410b3610d821114e2055455942cb94e2029c319829d1826478c5fd41f18eb607c212cc74505ed054e0a9861a83e307c43a889f883e309640f8826a8593140c1b1429b97722ff20f8c22f27020b2411781e903e2086c6dc878d10ae0f6c1db85d90bee1b3c36c86d70d4e193c3a582cd0d7e0a6c86982dd00e6078c37582ca859b1a9c012864f07761b1c149912908f21acc13c867f18be00d43a2832083e307c4164c751181507c610d8db90f06437416682f505b207c416442f59b721e2408882a3060507c610d81f10776490c17a83038ea22dda17ac83916210b663a88ab4859b086c05383dd2656052c96680c1076e060430985db0ab60b2c08c93831d360d3c86b814285971d4460a41f183e22f2c5bb83cf18690b2658c8839168d0146028868883d31d4453940ff83d203fa151c2e5052220b214ec079266909b694a80fe84d71d445f34259a57a08ba11ecd171fce14140f041278782049a119c5d9139108c65e387112302000a023c047179108be1078c1d04571d4460f420f8eb2081e3aa8c2083ef05343e541f1907233c45ac41eb95a20b9456241278bbe4a5c86a803f07c2049c04a8f8083a31f148ab40478e22011a0d4c65d084d060e34a86da80f716042f0807a82a7054c0c189830306054c0d440b5815e02d401141838eaa060a0d4c75112f9060e4c487590305069e1f087a083470f6489141839306054e0d18153030608bc0d381f71156177c88b91870142045416483ff080a100c0f541a3830607dc0d181a90aba25620a9c153035306a40c1897882a7060c0f885f1040e07440a9814f110d054e0d3818303e2081c2f881d102a624b41ec814b03ee174c0e3836d0d460e244c4826b068d07460fb85d3038e07443a08988840f157c0fb41f18346081c45d826d03e1081e0fb81830aba23240f8c183045e069c0fb83dd03e24e0488089651236029c16c92a303bd07c60fb888703e226220c1c1a703ee0ffc2028743046617bc11581c70ba6081c403823d0306157410782a309fe13f40a58707022a0474373932b116e13d445a41838bde1d0c0c18813034e07dc0d188bb2656052c10782310ac2248495d8874847b08cc2f7874303ee08ac2e981c703061e441038783034e068c0f783d7047a09645268875185647e4490910f12190966115823303ee174c0e3855d053908ae9c082cb046617bc11781a703ee068c16682f5129a227c2ae85df02aa096445e822b10ed0bd616582330bde069c0fb81a307fe101417a81c906061fe43fe881110160c3c2ef8155230e22ec08a855d09fd0c3e0d381f703461014200889d11121574194932a860708bc0d383ff080612a425586a90142445c447926311110bd61658233045e069c1ff8403040e1fe425484ab0d4e1aa40509117111e0eec169d22f25990b360d383ff08062584454911702aa028446284ab0392081c3fc42cb83ee173c2e8938112c109b62ad8612845f08bc2e28180845f068c117895903461d444aa422f845e060212cc1a703ee0ffc2028401230e0ef408a86a309fe201c40882070a66072438388b6845f06a412c82cd0bba184c2ad82590bbe08bc14e426b8e821bfc15142598bba13744b2422f838e137444f41a783ee06a413681a3080a10042018931127a15740d3887112921d0c2f7822f117217e495d891d0e0e14cc40980170c2222642e2826a845f0724136894903ee4e0449a85cf05e9069e13681a9127a069c44c81c703ee174c08c83ff034624c42ae840509fe201c4a48207880a100c3a185ef0f9d069e0fb81a904da24f40d189310aba0ffc202822f034e204c40484ff0ba225120d3c1a904da24f44a485ef03ee068c498855d080a10040d385351172052c0a885f9040d08be2ef81f704da045408d8b33121507de0fb92bd04b222ac4c485db22c2162c44381a912f21d042ec822f05950b269c089648547101420082c884b325c40fbd2bd03ee1d444544207804224720fbc23303a6071c0fb8569053a4e0410341f7834607dc9c0894c847b0824391423383520b320fbc1c70e8606a420284030bae0bd415182d3077608cc4b485db047a22fc2f987af22c2) (ReplayFast.packedGroup 6 0x21e400484cf01961b6c7fd804c8033004419983bb0032011c030808923620022023c3330456024c06583330022132c23a8019008e133c2fd83bb0c021b2c1fc839307ba2ac439480850da21a5415e892f01b606ae26f8e2a81b738cc1a18f7503123d02042c4910db61ae4047842f0e8a13ac00485c32652179a023c33301260ccc1dd92bf0196004400c8601008e09ac368912b1c663f8422f930c808f0dec36584cf0bf61b6c34d8ee30c3e10d432a8df72212055c99340198022133c2fd80c70d820ccc1dd80cb2486011c03080db010a1b2c34c86db011e13ac0d5801902f2457483b815f0e52156487b827d0dfe0fd409683c50bda09b40fc84df0f2e217c3a781ed8eb230420d5c3dd0781057e8ae90770575036e008804706660eec8d88d3c81671d543ac8bad17a229e45be862505320bbc1e681c7075e167c16a40478666024c19983bb008e09fc36886e0808f004419983bb2486483414486db0572314a008c047066602cc1b983bb012606e40e19141002102ce02392a50665018e3ac875513fd013612b930c808f011c1b98203017a17ec9378037093a134c0454047819601340238203159a02446bb848b00c64502023c20306664ca409685ed009a1b2c23a86c10776032c36d808f05661ae43a284eb0322036c26f826b08f202cc21e879702be217c8de80470dfe1b8c1d283c50e9e2c1a0c8c3d904b1036e36586db011e13ac35c820305660ccc994804d0776032c13380db089610f40af91bd008e1b7c1d5415f8922124c2bf8dc681b7032c0488acc816717b423d404d8666013436886e904fe024a04fc5cb0b921d54608404d809a027c15c86da813f0ccc994812d0bda01341dd92430d9611d436080cb04de0dc4374808f05661d14566807501661bfc37183a501b60f1426f860308f209ac200809f230d036e050819106b60d1a059c4eb0166011c00982f9011607842bf85fe808f17ec0238d67088e1562026c33308ea032c02686d111ae0afc66084bc809b4ca409685ed0776490c36586c10db6023c35c88d700ea036c158823f04fa0fd41c883c502be1bfc02684df0c0611e4135840103da027e08a847b0f261e5c3bf885f03561d3c0a68bc2809b027c46b85fb0d8209b42f181ed009a10142ad826906b6032478f873b1e550d6e2f6875506b509a6134834d068d036e46b8d2b00ea17b436083bb05760a1c1cc834f06e2057c37f86df01b6137c301826b080207b408a847903621dec86e847b827e455c5ab447993d61d444f640db85760a5446b829f000a09b409d85e301b607b4215807f009909b62f685c704020d343048347104e0d6c42c83d70e9d057e3a2815f03c2178c99c81ed0a2a16ca100c7550401064609f80c904d9036e27984e70322111c23c80db1e4e3c8c4b58f2a81b7036c7628ee11dba3b942288f4e88f34154823896b20990c3e14983bb061d11d601280d908cf1a9c612443b8dde2ab221ac64f241510b62d391c2884b0e64089872a803b187c8854011812217ec1018037011a00440318067040a1f4466d801d24dd106678f903901c2396a20bc12b008d090612085c0882713ac387440b847e18bc87b440580c6019c963407b8bf601ea201c08724f1100621e87d087ff448418f42eb9f6e3f5c7d682eb1fc90fee7848fbf01c238e21f0d19105750f062fd915502de02ea1d5cfb71fce3f847d68f050c7a4e22135c75504d50c3e87d830f05790e56035806105150dce0658acc86c702f46a5435b96be07445a842698b9617244f5426784764bdc96b826704d2136a1a6c5ed0c1a04fa1a3c9c10ea626fa1a1c9af0ea626b219cc2c10cb60aea0adc4e702b50b7612c82dc866f1a5c94843358b0e21ca199c601033d0c2e1859324861b0bbc08b830c865311cc2338e60864317ec0948317820e111480d407189ce153c0389174862b1d5460d4313a4f20afa187c041235504862c3812086070eac1d48a78816f02dc9468880816305d4058425784ae0c0c228852086073f642358e3084af3f2c7e7845f1c5d02c605d80b0839f073c87a40b184ae02c40114121887a048217ac23f0edd04360868b8f0dd62e2a16ec6bd0d6a00d212bc25700450b6698e83a30c9241fa135c4e109be2fca12bc72b0931057e2758516815b05a40af4047815a011a114c6cf25c108062b6857713e5056e1e185a909da056c86a80b3028905960b492ce82bf057c01140cb81960864096c7550eb22aea090c09d02d231c2065d263019608a4113875513c1032e135812d22be0e4410081650196048412b930884d709ac11482230eaa295a135c8790446089c3aa899884570f6496641eb9dd63b7427d8e9e83b30d6c08b8cce837f004c22440478166008a016c1bf008e00b49528b0e837f0764023c047005a08ac0df826b03d60f6c049825106ee0db444281b5000603c407b82d914fa082c50b42d98bf2226c9a480c11c0507ae95281ea83e32f9c3818bae837f00b413583bb0d461c4493192a514fa06d4001820b142e00b4023822b01260dcc09892ad05ba07840df81f085970bbc1aa90f083e307c407b80fd1cfd07c671c80fb1fcd07a61658b46836b2b9c3818b10808f00b40f482d9060606d455992bd14e2082c049836d008d06d616c8303005a07a417a815507ba4cac44d839f14e2440406081f118262e9c08e8093036a)) (q (ReplayFast.packedGroup 6 0x125c1758107065301bc211901e85ef07a43828b2885a300dc76542a3852209a2150c2ef079a4cbc90b429d90ce277432b86d2852b031c168425384a609961328329072d0996230846d08de399212cce7b1d2a116c7364253a6fe39e2127c14d0be620c2094c129020e370a118c3d70e021cba109c3ad0f760a841c2413387ae437442c8a0d22b6031c0a592dd198a04ca03bc23104261c4403b8bce84271c446d3800283a3455c0e8913d0f221c741094235829a0d6411a42138f760c320fdc361042505261bf91cc82670f7c14e402385c60a5401141258a6e41840fd4023824a04cc011411189ca157c13240ab815640541d284790292055493180c104a64c8c995811104b2184c2c185470ea2275c4f384dd0e063bb2088c6f702aa04444ff4149a57a05243a8824e84a7214423c82530ea24af40a48111a4c60f8c4db89c10d520b940884253a57a27fc01689f1132e093c053932b02960f742f783c325e6204c3c281df08ce273a127c99f0416265a0a4c99904162682088c5d513e626dc4e089990dd60a440a440aba02a0e9405592c908f24af4088824f24c60ff2127c5f30ea2265c4df89cb0f221e1430389d9139e045417b89ac822327044cc89ff0bae36e43c1878721ba202c9318613030226842ad85db139630dc4f9859d005a1bac27e858306b502ae23c80ab07b226da055c3a5202a0444055824f07c60ff2127c11104a20f1440d878321ba283406385f70d9e135c36c86d709360d32055c3a5202a04441288259133227fc05586a91b0a0ee436786eb23461b5c36c89f306e2478c12740ab93fe26dc4cc89d10d5202aa088c47908024af41ec8413076a0f140e3881b0f12044420b874307aa0a8c4cf825307ba119e86c89ac876b0f1420b83b305220b941da86a9245a26b2209c3d90be6104c20bc751137d104e4e587910f0a1ec440d82a3132d100695e89b7138226644ff83b30d520a4417283b487fb1d444cf43d98ea226d21e2c751132d0abe14882ae84a7265c4e789bf136a094c4eb43c38e0227da127c24f02b90eae36b86d918da0b0a1d2d1b30eae1d6c4ff439998961a9436d40ab81564b521cbd08d216211a473d438b9322276c08e89c484b302a4053898e83ef07dc4e44215840e28e408d8a62840f045c08c8b98808b011420041f7822e31a204fc3d50e9d011604f80110c02067c1078567008a17a499481f68207040c3a9839683ef18040cf83dd0af61d5412c4045841e159c300819f06e617ac0968215029e081c022813d0b224a740fb404586e6083c2f582070eaa0e941d6812d041e053c10a81c90c02067c8918251078a0f64059872302fa0f04148879119c20112103c12d042a18040cf820707720e2c29783c2871708543a9843922ee040a103c5670b92081c12cc397074a137c32f42078ea60f5c08182590639027e04f860124c6067a0fbc17d1eed027e0088601033e1d6404f810304a21d640968207029e159c10a81f6813f04b43ac8207029e159c300819f0bd6172426f809e863b1d541d2409f842a1f2c32f83d307ae0f3c04f8bd083ef172405983d309be1f2a0f6c3671b2d04061cc838b0639027e5d6810116f900463aa81ed013e0f8c031809f0022266c12883fc802304b4300819f09be00442e483ab08261d540fb83c086cb0d9404244138fa602121d5c373012602141b5875507850dce3aa83aa86cb1b3c87f434d8c9e1afa155c6cd06990a76130905d0d3d089e10a85ed06e5040e3aa8a7882030d948a4409f80c6089c04f80b38eb21d545be409f813e1d540f68755066604040088063075604b41728291264602cc9948396816702a426f81d30766206c3c4877102220a7408182ab0aee4c440428075046e02cc1b8916e82031d540088101075510063aa81ec876b206c0558c7a855f0ed43548741103602ac3c187891b0a1f3408882ae878f4be404243c38bda0f041cb917722ad0f063ac8bd087571d645a643a58eb22eb21cbc75914f10dce2b7863a84a70a44129881a86b727a420889f2869b1a4436c434786be16fa1a1c5770aea15b44f1433984320d32154c6ff05510cd61e18416861b0ebc18642eb8e8a222a16ac01100590ac623e918884ff01846bb426f87be0e5a136c37103c109a61d9889084bf061412f4147877e051a133c5cd0989096610491e084af052c394425387664c0a0fbc3cf0aee07da124c119171508ae9ba8b6a83f30f1c1e48b5c80b7016c32541ab8076022a0afc02508ce0e32090c03b007218bc124401186664b24008808481b73c5c0718e4e81971aec92f4011866600441dd86bb0db6024c13f86e08023057c00881ab0195004606d833307760fe42fd83dd00220482065c22b0666024c1dd83f907b2057c67383dd00220f9c065829f1a8e07e2115c011193a036e19983bb07f20f7406580da83f3314c83b806d05d5057e19983bb07f20f7400880cb21fe036e135812d013e1d543ac8c0316fa15d41a640858eaa1d6458b404d8db21b5c1a0864f087a111434d40478826155200cc0ad0669004600883330776006443c8009254a011c030919120ee057c19c92e904a5011e1998011003221e400484cf0776011c2c3849319721b4434a842f1ac605a439440478666004400c92a510f20eec02386790da21a6c21a8655057a37841c99122808f0ccc0088019254a) (ReplayFast.packedGroup 6 0x2792265c00d164d13160068b488987003454244c1801a2d0225dc00d135512c60068adc895f003456344ab801a29fa254c00d15d1126e0068b1289330034514447d801a294a23dc00d14ed11e60068a5c88cf003451e445b801a2c2221dc00d143110a600684e2884700345184421801a2dca20ec00d156d10660068bfe8827003455c43f7801a303a1f9c00d16f50fc60068b4a87b3003460043cd801a2db210fc3b3043d011e02386cb18e10f2e2be912e879329243a88a4a878f29540538bda8783124c248858924fd0ed6505822115450e9e04a926e872f084410589df044e29521c6c7d103010dce006801717d10d962149283007a37fa01ac7450e8e00d21aec3a91a6221a2011c23f077e43dc011920286a34a940cf433d80ce112219cc00d179e0d545d54315801a2ae41058a76849b093418a4301a0ee2b3217ac00d15110a9e17a8c8921ed0a9618082a5054e3afa199c4c90a810c7618e8a8d0dd62a4218ec6ed08750c567298f1b01be0fea132c0f920b1094e1298265062a0e5c2329094862b11c49b542dd9c8e40e40778ec685ab003459642ab801a2bba151c00d06ba4912134c41901d203ec706401580c600b400a826885430a8458586ed15b50a8637586ef15bd039e78d80e720b10a6607e918484d7417c7f580fd216909a60068e97254a089a133cfe71c7203ec7df424d81ee039470b42479e2640e40738fb2848b003419e422fa0be03dc7434227833e177c03192c50059088e11187510eae2bc2111cb170eb62bca031d2bd00c5086637186cd0e19018e0318251033d076e0ed812c841f098491d41db801a408a096c00d1845018e95e8063024b00346be4063825a018c092819f07ba44040c1c00d242504960968063033e0f748808085801a2ea2031c12d041e021409892e9001a018c5d04085810a060c3ad81da810b00340928085156d083e982819e840300349224183801a0804092c00d024a04c460b4125819a04940a4c00d17d504960068b85151e48fc0c1870502920492100cbeb001a30ea031c00d170a018c54741db801a2a7c0318bb083070034975412da57a00340c1812d033e0fdc1bb8d9e83074af40068d0d001a04b49948be882d71d445f1412da57a067c006813105fa07849858529260a05ac388807702d204b20b5c5290e2205a4834412d81ca03c407b8f331dde04b47494169801a462a096c06120ed049617383c9042e1f5c61b4103801a2b4a066c00d17d102165e6806381920492025c00d1629011624b91b8804b046c08b8a6e80230a4c1dd90fb071a0b72006c3c1063a0ccc006801104324ca40964011801a088c081400d8c02067c0068315010a108c0318011001a018c18a804505fa180408181430d9e43fc2cb83f280234ca43e9812d044e0ed2006c601033e0114128800d06664b24022400d8c02067c0c1802d001a011427380110033178437e86cf23fe125c36c86a70d6e357c01281350fbd00360818045005a076c0608879008a0bf41b9812d0bda1b3c06682010b02139c39490ff003205a40b5800d0095080613593110aea099a0edc6cf23fe125c03d86b70db204d46af418383060a8c081804503b608043c190dd00c610e4069812c83b717a402283730796040c2b383d9041d060e0c181030a1a01141b993210f0a20a40ed820f86ca4c420c1c1030b9a011417e8373263e1e1441481db2622163420e81830556104c1e38b21010a0ddc1e6413f86a20932022c0450665032e3a182fe81670f0c1174045810a02cc02292a500c502ce065813f0165032e05c80ca827f032c1de808524864ca41b9812d076a0b940e483d3027e0bbc3c88d07265d08062e6931f053210820edc5e909c2158c30440cb85fa180408180b303b604b40e6820f00c6045c065802d05aa17f41b982e504d21a9c04286d70db6041c34c82010286165c7a940cb874e138404293110d32032c36d824706e5083e1ee8103038e21e4931820f06e609a43538163048a0ed40a582a083b7173409f87910f0a4c7c14c91f906e6018c18a82d50b9a0bf409f87910f0a076c988856306710e9e2b385e90cbd09361d383f083cf13e412681e6885b0e249be4423a54a0212210c9b70ea626d2124c38b082e092220dc7010e0a2ed220bc117023629421e5c75913fd051e1b4814684572c7411543438ba6372a0c1c6b7030509962ad826486630d0c2b841538796054a11ec0b3169d01160c2804483bb345411e41db8b1a10740ed81dd022a02842098c430cae0cc2209c58d188644d427486f480a7014c00243d78ff620242d043cd810e45ba0a9c3d707a62daa041c41b02a5012e04184210a464a840254331898644b2150c3cd05de17a41aa85650e0a0a8419885a30f8d10061b7931687871c043828a4a848b455412283c287fb1bac52243d989c2099a1d6c70115d5099e1d68266878f178493a8e11097613a403743c588b242aa06dc4f101b6354a1e1c1ff22aa3b2c64842459922010c2164089848a3472032c06501110bde38082f6808f011c2a843c1878e0cca1dac75507810c563ac83148673138419c43ad902e4c821c2c62723c90dfe6318c52850f1bac51d4027850e009c7ca435ba41a1b520f8c70103e1091e14882e5048d0d36083901a85470114031426985ca0a8a123c6a704d107ce3888003048e1c140f941078d96)))) (q (q (ReplayFast.packedGroup 6 0xebc49d41c782962352096c42105ca13d207ac0f505ca132c1aa84e081eb14841aa823c810b076c04284d301260ddc24d40a580ae4394087400d801a01da042c1db048a107493182590de2146409683d10b9a1314042835305de4ca42978117038e0f740c280770e0617f48aa80a50296084c07a4259830a4ca42e84257a2260c32124c4e92652119a122c12d0a3208440a4934d0109080610084da83930f3c0e487cd051e0cba052c117014a3cec8df8ea8848709641e283a30b4a39ba0f4c2f703d108ee5868751161507fe3778a6c83f3045c08d80250ea229b20f7c18f1c3d07960a18507254d077e30f86ae839b1c647a441778ea213620bac751155d05ce152817282df177424b8414827f0a7c05480a514b104763529366821f19c4787410797b61d445ee40d38492105c51a40d18bb6492a066ca570ea22952065cf3b01f63d0205dcbd5016f1d6c96840b185860602037d06d20e6114c72d405b8afa0b1408792c6801b0034013d329033d0036991800c80271d441ec400d819a004c2d8800d015604fc01380cd043608cc3c387bd0dda0c32013c5770199004e3a8847a801b04fc06685b101a602c4009800d0a7a108c2e5852109fa0bbc1a99206802705240cf83dd0bfa1aec05b8242801b067c1ee85fd22aa004c058819f01a604fc1ee80cd029216c42fe816f004e028400682050176010c01b805b09221a64261405b82860ec402d8597083601bc23c400d804e02840ba813f029216c405881430026034c06683b1087a15146a5805b00de135c006847880df071c08e81df1ea2386c7a9878308de032a02dc5050a1a00360068936804f004c01385b1097e016c0098027097e05bc2fe8205017600f4629405b8562314a013c19f029216c405880d101a60f742fe81cd00de13ac02284ad0972016c21e823b020e07fc91385450da2235c048802704da155c0bb4107887a16c40cf84cf020d05de198905e820f314c04884a70db1016e03784eb0d6e406c102920d0da2016c1fc8389020e078428b41078a8e44842ab848d03c9016e27585290ab244842ab8ed12056416483190511f22016c82540d18bfa1d14068806f8d6e0c5c03740d18b5a0f742fe91a125ea010c76590e08163125c2fe81cd060e0bac083901b088a0ca401a4013819a0b94009875107e1004e066813f0762067c1ee81490b6207bc0e683bb0d76101c05b8307016203440a1801309da15c4212823703f20b0418c84bb09520284151413f8292060c066c52f0b62174412b85350936052409f80cd010a16c4269811702ee125c1dd85fd039a091497783a11ade4d42122c3dd0bfa090e058915483f30eec96585a304860c82058c16f016105de24b813f053e05242d885fd039a134c0428117075e15342038d6f0aae07840a184f906be15cc20c8f64819b0f8c0bb80cd05ce14da0ecc23d05ce136a0bbc5b126460f8c0a481770142021426980cd03f207620bbc5b126460f8c09f8257029214d435d84d3019a492412281f906b904fe09f80a5098904fe26285b109a60f340a480d3010a14dc17280d30766071c08b81d70f061e143da87d9027e0f742e6812d0a6e0a441ea87cd05fe146424d874d02ee0dac14a413fa646146409f80cc879b095c29a40a9814e02a424c42578292095c04240cb879a0f6459a851b0522032a2f3c34f0125040e08184af85ca12ba12bd32304ad106607d864284af16c424f80ab0a5e086c1d784d50f0e1ef43bf85d702921464096830d07a20d4c08b821b0aae3404381841904ae062a2e8c52f0436134a2e6c7430e8204b22e5c423043614f22d8c5cb0b0a16c22e5c6130b6117265ec80a714a116c643c819e868b0d9c1a245a5878a115c74143c584b20e8c23684551ce10e8e238846f07890d761ae84f884b3096474a847308ba428a16cc5a90b61030e2d282d90746030a2e3cf7b0b8e38da220c4470882164a2e3c1891e8d16fe7bc81891e8906d60da83ad8e0a0eb22d9d07120f6128c76c45a585b21694232844d1ce1169673284592105110e2d591fa847308e468841d9875207620fdc11903f5051627384ed0289106e20d929b1c9d106e221846908ba41120f8c1f108362f9a261c57b26a50c4e6258312843b08741d4883c893328ac3a88a2c873b130c1058498863310ec99484aa862310ec10584aa8547086c08b9257054509ae2ee92f480ab0e7402a831883cb0cc41354039807200dc0f241e78622079a2d1c3bb19490a8e1778117256906760ce81490545168625d814f0955167e32986590db515de3a885128aeb335c771457189da4c242128389057915be24d856d8ea2012a2b3c3891ab51596244803d2451019613b806482ab0554113400d801a29aa2b1c00d207902ae00680aa80ef003403b4561801a20022aec00d1339155e006930a8aab00345044551801a4cc22a7c00d188d1536006911e8a97003458d453d801a26f229bc00d16f114d60068c0c8a5f003453a4523801a257a290c00d16b5147e0068b848a3700345dd4519801a2f32289c00d179d14360068bf48a1700346024505801a27ba280c00d178913fe0068bde89fb00345b844f9801a305a27bc00d183113d60068b4289e3003460f44e9801a2a3a271c00d17a513860068b2289bf00344e644db801a2e3226cc00d13f9135e006899489a700344fd44cd801a) (q (ReplayFast.packedGroup 6 0x9ec7fe8ff90ec2208c7a642a9a016403c7bf80c707960a0c13d82a906923fe416f82cf0a410f2e1e58004879b00141a5914b1c7a01b40718f0c85c719f423f83cd2296150c2ca81df0e220b8c34d43cd88fe133c78680050cfa403c1e683d31dc61c6480643d385060f2a1e6d00f0e4a3ff21e5c0e31c790f161f383c5044e089405543c5842e28121d9c757167d0ec674590bb061242ba0cace2d1f8a06547b843af8956084425d42138346084a1d1c1e11c710e8639d87250e623ad400192091d710e7e0c086130d9e4a941d542c78d764bd20bac17515590976808833e84b30b1c12e87ad0fe20cfa008c02b002209643fa43558dce437c150401f803e0d521aec20b06b90e3e11082a48717294410b8a0687130e24105821714210e2653d822114010df6086821706390dce17f82f721210d761108a9c86ab0d4c1b682ab85561d5c025435380f6012a1a3c44b0d1d0cfe22584368673112c2194333889610a2008c47700210cbe2348010865311ac008432189ba004218dc57900210c662328010862f118c008431388de0042187c56900210c3622f801086171174008430988b2004217fc45700210bf622a801085f3114c00842f788a20042176c44f00210bae226801085bb11cc00842c588e20042160c46d0021013e22b804e80470dd401140d381a60e2a13ac48504e90ade9418312821f4ca41b9405780ae043a02ac38f00a90ac6329856484af0ec418541338be604ca104c7570eb630420fbc28324d1074623080108317082408b83cf029a062c2cc81d083170d7c12b81f70e3a062a157c2af1e56037c73d42af81f2384a152ca9b0416293a151c0b700b2160c2be8426851f01a498d42758156162c35242698806475203cc079002109662e783d684a74ba40cf424784d2091a122c0e91c0d02ee16e80bb1bf5090e02c823d899e1b6211ac67d06661122119ce1b1c3a03a4702406f802209d41be809100dd07260e48a56843f01bc00841d784a6125400841c982322f8a0e3c4a5192900960128a40835b0be4965850f067e1c42027c4290ac2200c000804e827f070418f855681a7061406940d98dd61bb45d240c39392045c6f540198032000a05dc0fb01da3b5a037c06f1cb2395c22c906a816f124c12180108143167c914405b8b663b542508ed680b3124406180108057104400840138a76167429c4011817600ac0088013051e0a9410d84cc80570044526889b0022004c14782a5043602aa008d2ff0022226c008802b00260a3c02d8bf11036016202dc0110056004c14785bd24c604fa02cd263166d00460e3805925b600ac97f8013051e02dc1d78233139247e408b835f0b36175c5fb81d717e2028410f8b37077606b45b783db052643ec06c82bb046e0adc17683090f721efc0e4878104b20abc00885f52262016a0d6c1c70056004c14780b7046627242eb8bf123f22fdc1af811725b64bfc1e983cb269e2fea05bc05900564bfc1528013051e21441224059854a06b44f481ad00b200ac009828f016e300a0d6c2a526024b6c97f8059253a096467887930efe184c049855b069e1d440d640b78ec62fe202cd29d00b208f2015c2a3005602dc97f41ad80260a3c5528bf7029a4d2a015c1ad038e00ac009828f05462a9c6018b9717f20edc94e823504b10a8e0d681c700561e0c86e8751172a2a9494e82a2835b071c3c3877f25fe17e430886130bb6156c97f932b02960a94009828f0b264c8c2a3825900060d6438181ad02322fe2157d2ff054a004c14789e717f615ac1a3814b029e4cac55240598dee4bfa015d2ff00561bdc02c41c7a5fe0a9414f405980b2071a015d2ff05fa0a9400981430056071c0f086ed1e91071e97f82fd054a004c0e3802b028607843458f48838f4bfc2ed8013051e1e1c3bf878321ba0a944f3811706be071c2fc932b1c16183a0e3cc03154a0a944f392ff0872071a152d30f01260db4157823d054a2932157d2fd261d0a961ee85f91942184a02cc75100b102de37b805880274af400980b709c60ef4042924315f50a8e6788258853f4e04055429b85361c643968f6a85373da43908f6c838f1bdc5fd402b822a4ab40154059853e0a6c1478bfd054627a42b58059054a2e5c08b835f038e2a9c0a788d51805071e15189e9054a2e5c1af829b051e045c5fe856b00b20f6499581c718050a9602c929d0479016615183d9149a047c02c861285470a7c1528a4d05450a961ec932907ba0a3c60192cd11362ce41cf910117e62fe49548b9685474c4c11e429b85362934994829f816e2f5a14dc23d016e2f5c1de924315fd0a56258843b0812116a09fc13f11290a3e1478a5e852349e418d428f8ea2298212ccbbd0ea22efa122c1d3005636bc5ca423d8e22000c14d87010e0a2efa107c3df041d006600c80f701f2416a00cce5501fa3a0200ac01507761a8c931801900f60c5200cd26307761a8c00c400d801a006600c807b08f5006600c821380f6104a00cc01903b7144c03dc751010900662a88555029202143a88183033e0ce428482ef0dda13c40ed81150bb21bb412b84d9059613dc1db87410292006403d83f7014e36e41578d850f061e1c1f886a705fe1ef41dd828f042501ee2c084e700f616ec33a401989ce0fcc367801907ee029c6c286a70d520fc4187912884270af411b92fa83b7) (ReplayFast.packedGroup 6 0x161402a804b055600f407d8fc301c203b41138113018a0e82089c7311e1103169c09114811b2bc43a88af280ab0da402e404b8556089c2c2858b0ab6012c56f875115c1012e150802d009608ec204875b1435012e5768409142100f601e814903c21604016803d0a9e1b3c0a4829d00061c04025403d8b0a162c018803d157a01740f082f106d2059c66b8ee3089217dc36780592036047201ec58b03c216142c5803100160efc01e8cd71dc6017417883690522314c56685b700b100f62c2858b19ae00f40de81b700aa051c02e403d8b0a01740a386290e8a1c32018c1c10376070c018819f0b161614113803d018a044c66b8129024202343ce80670406213405e4129957a01743f1862882270c7c9aa8203063e2cec15a92e300b90316113803100160e2201ec19f044e162c01881c10016031407280f101fa078403e803d06fa3cba01ec79d006e00f40f540c5833e162c01881e105420314784879d006e021a062c0e91fcd00c6018819e81330e3c1e282a480fb0d741c5403180621614113808100fa080c2fb8033202e44ea019c5f7040a02648ca4031801607040dd81c300fa02042c58585044e00cc018409b841e100410c875e806700b4113808100161b3c062820f0e22026c019833705260a9c88681e1070e06b409486bb074e021c1be8049000500ce38882d1006603c407e801b1dd9026e2fb8227001601cc139815909a20e9c2dc811305e6159c0f08161006500c683b80d5013600c409c82a71502287410580b303da1dd413981df07fd04e60f08154810f0a64043403181aa127404d90770bee0f9401884d101070d2c0414031870e0e4401686cb00621f8c09c815582aa058607880fd06fa3baa0aad2d9010e0fac0864087a3063f9a018c3e5070e0d2413982bb15022874115820b0061002e1f1808702aa17e495d81610336163c2c5858500161c44879932b22aa02cc00d8387072603c407e819d1dda02041d38ecb0bba1aec15382bd04d24bd20cecabd0f3a4d542e041618336058404392bb0bf205541f1858519420f740ab419b8c26021a0b0c08701264aec0aa83e30b62055e38880b3027f006c00c40b38e2207cc00182e703e1021e1f18087002a0d442a7408787c6021c1728124810f0f8c16a854b254a12ba02ec02d0e22013e1d6800280931c1438080d917a100ce388800303e20ba40f4402f805e3f3c17c8fd8805f0c341948fca803f3abc1868eb4803707c411080b2800300cc0278001091200ba000c04f0002006c24182fa8037006c800804f00ba012419c87ed100a3e8c7ff80871ffa007c002804f0666128c423827f1d79021e000873d2009006e000804f200a006c8ef405d800240143398677201e3fe48db91de809f0004802804f20020bf4002404f800a000480283811a4e07441608fff0736401a024c00100920bea00fc087003d012600090050ad60c3c2af8529009e00cc24184891dfa4004002852b0a5a403c7bf867b00ba141405585e1009101760dc80631ffa3e8c079819d1d7a0054168404f8002184a024d1df20620cec389851c805f0bec000c0330092013c2c78005005e401c24384811dfa3ffc800863f0cd223b41a38ebd106a20cc13f911d22da0002027c049009e40042408032809f05847ff8005005e10c402c8efd00ba013c75e803704fe070c0e08ffd033a005478c91eb1d95013e01790070946013a02ec02f200e19a40248087033607dc41a911d00030cfc8018ebd0002017402f91631efe3fe424f815704ee02ac7a6813f1ff907de01790070cd218fc1a38048833719a431f87f1106e0d1a0b0c049090e00ce0198e3c810701cc1a44049805e401c0248e3d058a0012024c02f200e01247ff913f0e5a4032024c02f200e0bdc800834b201e00bc3909006805f00bc80080331c7a122c024800505d63ffc158803d0b16466c77e4049806638f4245802f20020e04693800505d63ffc158884901060a0c00f8048810700cc71e848b005e400400282eb1ffe486c7fc913f201a185c7a680831ffa0c7c18284df03763dfc193851f24420672041c0331c7a122c017900101063ffc1758004827f066c7d14083830a00cc71e848b0b2a0e04693816080930c1c2ca4033800a03e47d1402f88fe020c71e8005063200bc8fb8ffe805f1fbc7bf847f0066020c09f82791ff21a5c0fb900f005e1eac3d9832d1c7a0c641e98fff1e1a185c0bf80491e9907de0418e3d006611fc1c08d272296001c2fb800506323ffc91482c924c904fe71e83811a4e3ff4142819300e6161429f816f0155020e01990ed0b0a349c1c0853f02de02ac3f78f7f010619440fb91ce810740341a58719201d00ce33e87ef08fe0e046938005079a00cc786808321da0e6c033853f1ffe04fc171854905523b8c34d87a7201a14943278f4d201213ec250850a827f020c876803305c6489a041c03307963c32019c00508fe0e04693806d046a00cc71e83191ffe194c25a80ef1d7900ce1e6900f08fe133c805866d02fe14a4693867d07021fbc7bf8033060e165c0e181c11ffa3d340418ee304f61d847fc4083838604fc80640338702349c1cd8fff079a403c23f84cf201619b403680050cfa0b3c771869b0f4e403431c864f1e9a1b7480484fb00661a74250852301050b3e1e6900f08fe133c805866d02fe14a43f78f7f0506))) (q (q (ReplayFast.packedGroup 6 0x600092bd0add000695e806b02920004098800b011900060358001008a02ac03c857f257a05240f0855700ea099a022d2bd00d6052400083bd039617948f587db028a02b403c857f0aae07846908044815b4af404d406ba54a4af499487d3042608440bb80848003068c00040298342003e00780e101c63d42007cef301f63bc2000c3bd265217ec01485e523d61f6c24b8001001e08142238445021202d48998145039e154c3a2870e801f00a40358029224e02bc8f583bd0fb6003c24b85e50bf6072c82987170b8501ae00083bd0fb647ac95e8149028900a695e8075010a00a40558079253e1a642b64029a57a04c400582530aae0784132808c8003449c05783bd0fb647ac05c85e5257a01d4098812f0016048c05680b5038a05940f3855703c200047df8f9101e208bc014806b00da40ac0759050803f007c711416b82d62f82083c209020d06e618982fd03a2397a0dbd169223106b6302932a833b0f3c617405f80be09720c3c56f245a067a0bdc58f053d009e95e8148802f005c013415982b2061a06ac0bd258605ea04ac0950cee017c12c80d482eb05d47e641998332411a0cdc19b21163984185907e8337066c19782f92141066e73682ed1cf1061e0c3908e8333393417c904c830f429417c8e7c82eb38cc17c8fd682e33e647f1818f1cf9059e71783091f9505861d98b2a82b3056417583091ccd056684283191ce5055e16281210d4a431a0aace2f062e38d20a3c1471fc216fc18485451fb1051e0cc818f1ec23cd418485451ebd04fe18c8fce8227044c8538e7f05f2424209cd0b906323a22099c317065239f2094c1ff147d048618c8313212d044e0899087061239a2089c319022504761868e3280b716cc0e3805a8223171c0888199030e389a088c1ef1e6d00be0178e3282072e8c08c8a3e820342cc8528f291f3103261908214811704042ee81110156013c11285db0242012c048836701161c6c06282810d2604a418f81970239022e04883670a86151403389a901161dd401d83872405012e10483210095013e0888103009e4c8c94e898c809f4a7402781010bba176c06486a51f9a0c8408340c9809e04042ee85db07321b647e680c51f6a133c0748f00809f4a7408085dd020e04042ed81030bba00c408880ab00562f8403c8db90642013c3c180c70e9a05d40648b63044604cc5f141258eb60492096c751039104a608881010bb6040c2d385a922d21e9c38590ef06ce0a040b88559032e05b2092c757183504863098100823b450c901869b070e09ec85b4111a5fa0402062c0c502223f3c1758fd882230c5c17f8fca8207177c080d29d033d03fe83c906d05ee41ca07ac47b0ea214ba078c24d07f503167eb8fcd05ee3f82059c29f013713643a884d281330a7c26c408d8aae0b32031c0631caa03a4740406381c2038c82d40559eca03f47a4404f97c229442e483b701fe1352025c0791c6500c6528802b149d007e1228e248017067c01882510016007c0064031833e013c049401fa626067a005c19f2626002c0cf8031010a067c07880e501ee04c41de825300aa440c2b64015803e163c2c3803d002a158c00f858f002a0524100801f0b1e16342c3803d002a00b400583e90096044422d81750f461424280404b8292076402582e70846044427e404b88fa044427f4015803e161c01e858d0b1e002c00a804b025a02340a4812505ca018a046c39d05ca0bd2025c01f0b1e161c01e804b011a0262031c4c100c6126204cc01f0b0e00b2046c01f0b0e00f42c781490b1a156c00687a3093645e414a40638222138202ac04f002a002c2ab81e101ea049472e8f211db6419c257404f802a0ddc081404b801600c69528310803f007c989801f012600c4042801f06ee15b2018c01f0126161401e8031003e0ddc1b6802d110a013a01ec063005900c600f80310386024a018c0fd01ca03dc00f800b0062314c70786db0f16090a018c58b1c1e0e7c02a401f806200f40cf858b0b0a007c00580fd01ca03dc0258e0f044e1b3c046932d0e2204fa046c07d0d2e05fc0ac8099084e00ac730404b844e002c0ab836f009601541ca907718a50156004936518a6378404d902e809703f407280f71c1d00d673582eb1ced008e84990a905f23a0200fc19f0b0a162c018801f044e002c01180c50069008e566817f0d9e02c200fc023033e16142c5803d0062012c1ba801f00e60a240598c5309660412017cfe106523f3200fc02f24f20a2404680ed01c2007c02a878b06b5023671a8e3105fe38ca011c19f0b0a162c01e803106de008c025c28b051a01cc93c802f805e012a011c03d033e089c018800b004602340808034822739d41758e7e8203067c018803d0046162c005808d044e03166298acd001237849b2809b8bba0b1a046c69706de0984142808d04520952046c04118a5008e349836f0b0a089c0058023006a026c1378261036e1f8c142810106fe1a7a01acc53205e2b32011c6970d2600d460381470046098c180405d8aae0e8a02acf03061a3c1a025ce2f1c6a0bdc718403d807a0fbc113804b00160fbc11383b50ea22a82025c20b142100f6018803d0556162c2c2804b018a38e402a8e2d00ba2af438f8735000638d4125919280bb30cc71c8c3100ba0b5c04682e915921bac56140558b0a0152062c04b0556) (ReplayFast.packedGroup 6 0x340a14005801600140ac80450d4a4d940218038801700140058e731cfa0bfc744400b80160b1418490ac801742e418690a4800b002c00281330271002e0058e7d1c6e03f4728400b800a103c0b7832f063242cc3f781711fc602ac04d817f01be3cb2003c321020d00160ea80050016001c032816f092e023403582c90a8206f2003c005000e002e6f18da50ca604d2003c00b000e423c090800521321fbc02b8007211e001484c817f01c63c9202bc09b031e02aa005c08d000e00140ea80570016034437286a521720c4c0ab81470371002e0ea82970016021c85c85c30626140c86340578146001c00284c9098e02940398297001642e418990c70a2249dc8128f31219a40dc8678f6700ae439c10640a58b56001c0028445017e3ca405a927703721a947b381891f39001e0028e671d12194c05284270856021c0038845016a02fa052c65318b2075401c812f008648a42818064800b001473380a51d0a0b0473e40a5814a15140809277022206e2080c0a50a7e31640ea812e814b31640ea81bf00e6391462c81d5014649dc14b8e411c3e021c2888503011a1f7c74885c31c2a0834263879b014a3a3a002c2c50362071c0e581cf00e601740519277052e021c28885031ec6062416282dd086207546e69033000a430408087df041a1a0c796879b217e43944d841cf838e151402e92770221072e16282dd2165071e16282dd2166071602e81b8837f06f4281812e837b00e409780432452187c30e81bf081906e605580af01360a5a0d8c2c5211d063e7cb8fd1031e399a0d6c4870e3500d601a82ff062e3d5a01acf5f05d63d6a011c023006a0c641849088834b00ac79f41a3952e1d4454c41838436033200dc03d0036058c0c141a18342006c84f90d1062e43120d0c1a11fa5066e0cd81a3062e0bac85741a3a10e0bfc84d41a19fce0c5c7f7419383263d820cfc37922a9066e85d8373214d065685490bd05ee424a0c9cf5d05ee3d620c3c28126a906060cd81b90336060473182eb1cdd060e38080e48303066c1848319210103961da82170416295a054c49f01ca3b7415f80a881cb411c1d380e51e4505ee1cb8aa081cb03947e64051857e0144195816082ef195c890403180fa00c4015838e800306b4000416f84d600020b4c38d000105960bd8000806700cc000415b86aa00020a4c275000105161708000827b0a8c000413b8c2a000209bc1e5000104c68ca800081a30344000412f82de0002058c0b1000104ae9788000824f049c00041238886000208fc2d9000104261e08000820b0e0c00040f7a3c6000207ac89b000103c63f3800081df4a9c00040eda55a0002075d2e70001039e08f800081c3445c00040cf8dee000205fd161000102ee0f18000817317d400040b58afa0002057c58b000102b62c480008137161400040958b060002046c5f70001021e2ed8000810b163c000407f8bf2000203dc611000101de305800080e3177c000406b8bba0002034c61300010196897800080bb4e040004047808e017474083171d19017619483192179011e84e8e6b058a424a022c851000100e68fe8000806f08b4000401983020002006d2bd0001002e4228007233900062b7819f245a002c000800c8017067c00080f50436026c0058039030e21e40b487110031002e0cf800101ea086c04d800b0072061c43c83dd019e05a438880371da500e6000819f01ea0c5410d809b262601ea000c19f26520ef400081490072002c098806b0aae078404691a301ce394c82c806101e641dc7684039833e0ef495f8045013602bc108819f039601dc2fd80392272011c05f84470699011e2f19187077a04ac89c9329026e02d48998acd0e524cda01cc09b015e08440cf8077029202b400093290aae078401c4045813602bc1088149033e000499480b9010a02b403b81830bf6056c03880470aae00e6046805d008a3f9c7e380870072019421e80e906f63ebc7ed8f0900fe0252023c211033e01dc2fd913902760cd422380bb008e10140348acc8177067c2f19187022a084403b84470bf600042ad857f03621dec3e080bb0dfe1edc0ed40bb851e15648b38acc80e307841c2925d0bc644e419a80710a2a461a05cc1a3033d02be0cf9329042501ae0cf837706da0d4a022c55703c20cc42cb8fea80034ca4000803d008a068c0be4045a57a02bc000803d016600b4994806b075e01142b58f76815f01ac0228001007a02cc99487d302fa02e407b80ae81733dbc0d28f8e80d7011495e8001007a02cc01680752652052c0c781930aba16841b58194808b4af42b787d3257a000401e802d265215740be806b0292011425584b10a1212a2022d2bd2652000401e80b3008a15740be807900ea02ec07080ed01f61a6477b8ea501721b6a05dd329257a000401e804502fa1574059807900ea1a647c686db01c603bc77a8ea30173090c25b933a80d703dc07c8f8c808b4af4000803d01660ef499481d30b22178c09e804500d603dc108818f24864354124841d02fa14543768f9080d7011495e8001007a4ca4035836b0aba05f47b780af81f63dd2035c045257a000401e8591257a04f4000803d016601e403a93290d3201ac93d80ad810a0d7c0c1406b851a091c05d83950572041483b4045a57a000401e8591027a12c4016932909560ebc28481a30951)) (q (ReplayFast.packedGroup 6 0xf60bd872f154100c62f3873d0e4a1cec11180430d3202b4864402380261d441ac83611766004c3a8835f06c22e3c082834f0e620d8401e822300461c2406780b9009e01dc2a18051150600c2028c361007a0d3c3988223004602e402780770a86033c0cd81770db500f6111873d0e4a1cec01e80950d32432201ec0b906c2013c03d401386be0d641b08bb51722004c05c807b020a022a018c031033602240504023819e02e434c8197009e01dc2a1854700460a0413d816c8047008c9b1803c80270d843988be70026204c404804517c60d0c0068a5680270d841ac835f17221cf439887250e762f9c5da8af300a2004c0a781a71545004e5f38af30026010c34c8fa11f3e1b7c3f189570cc6017c7c2405197da2f9c0a58051008603dc5f18d110be22a8c00b8a57043634ea028c81310321e143cc805114ae005c55182110e4607d40a980c72461014610d8daf105e04541a28b30806b08e41a14029802a216a00fc00d005200544e78ba3028600e400f8ba703c207345d6800304621c440008a90803f00a400f8068805300544e7800d043628fa00fc015139e00e40a18ba3028a02545cd83990349002e2478180800b041c01486db0db2002c00a80ab003e2c1400282890516196c1b8836b03fa12cc5cd8bc124c60384028818b14cd0016608810700521b6c36c800b000a00540558061051a0dc41b58b9b241a2f04425805104224d3200fc10700521b6c36c800b000a00540558751160e00d4030828d06e20dac5ce920d1786212c02882110a12007c01640618212196c1389165220a07f201ac6a705120a2c11b834f06e20dac2598b9d1786038437682ef00da095a014c0050d322d82007c00f0465007e46b8015015603fc04a80cf028202f496180db005208cc0c68215003e4a740bc400b8016001400ec069090205a2005c00501ee01840838015003a149c049837100150076083801d00ca024a00ec107002a007483280050db2037c99f83dd020a4d1c2bd803480cb0c8c034403583c2041c00a80ab01da085436c80df00020a6a00ec10701da0e9c002801501561a6492f86d9006a08540f0806506d609f404b81fd003a0a6a04bc3bb24c60f8201ac371081602ba002c09b020e010c067839901fe001400a80ab00d2024c916828306e2050c10a803523a2025a057c3b907ea0e442da82ad10fe107c36c409b820e0054055804301fe033c002806506e208540a18015015601e470e8e1b01fa386204bc107002a02ac1b8826d0286085414d4043802a011404d4005815e041c0068005002a024423a80430db21b6c0eb82430d961b3c02288d70b26030404b85430776023c0238191160e1c0c5724043802a024400680050cfa02d40218448816b001433e80b5099e057436b40bf801a03049648de0816b033c002867d002a02ac03c8091001a235c0608141046608542ba869b0c9e19546fb4005800a02be0228398800b041c05486cb002a024402c86d11dc600140898749160902a604680150db204ec36b834102060b0c022864f0b7202d4073859323260a3c964809c814b075c14b80b6805300a406d40a382521bb41434027804e263204fc14f02a2068a04dc59300d1016e15f817300b502162408f9b1c5203ec7c9408381ba02b43c54081802a02ac0b280ea80fb13bc321406d8bb21754534405195561d44554403d82264d94018c3b100620c3417f8e7e806339d416290a6802b0054034401b823e21ca00ac031013600f4042801500ba006c422804382fe02f446b401b8136021400a8019030a01740dc80510062006c98992a50201006e0c28085037210c404d802d006200f4057855b0036011c34387110892058c036807d01ca152427285ef0eae1b043678533019a1d94105885d013e2a1a00ac05d00620214040818502920054021408180a200c404280af00b206a4941808101060b14071408381f203cc70040818062014404091991cf50206018808501020c343968e7e81031cb485340518062026c01e8085015e0614028804900ba1a94029c0d1022101460e2802f108a05fc02e80bd01ad012605f81748063070c04980850062017400340318246026c0e18093005a07040dd8085015e017400c81ad0b520124179805319ae1f8c19e8031018a006c0ca403180ba00f40918cd7067a04c41d380b10fc6024c01685750da2020414080510216006c1f680312125014e18f80a30262061c0524049815e01740d6809b0386024c01681bb007a02140f080530242020c87681a10e62012483e4053815e078402e81ad0246070c049809b007a02141a58711026202c40528163074e1b4425e82bf00a601440b083ed006202a2090c5310e621c9486240a5814a1cc40cd402380b2087c01187310aea044a011c059043e1cc439286970226448401140ff80e204aa068c0d106120b147ec402f805e03fc0aa411d876e190a088cfd7023a3f82081c08d09a100d601a8192820306d4388804681ff00bc162813e81c70bfc0798dfc81bf1b3c00440d19c6a0bfc71840a5814a03fa021c043033102fe0b382eb063238c202dc05b02c102d635086be8147019c05140a5814a0bac18b907480a312fc02840a5a0de0bfc83540a3a1da405c36c40738da202c2032c093020d015e038807a8087010c17583191c95010e7248309208900e60fc81028017) (ReplayFast.packedGroup 6 0x8d00ae005400183a50022000c066808d0022000c00280010232003c5f04001811a003c0068019011a001c008800d00060b6c0008015008a005c1b380f1000a000c0088be10ae6004c2e9800d002a2f6c1e381410cce002c7558787001202544058eb5005a1cd48834013811a000c0068011002a03ac1e381411d6500160088003008a04b40468001000e0044006800305b60054022801706ce006c03d806b000a050405380131d55006e0068019800e004400182db002a005c000836700263cf200bc14301a607840868f48800702340038001002a024c916834f06e201ec01b8069024616bc2e2807100d6156c09b80ab0006292400d8b868007023400a807b00d602ac001802d020a01e40008093010e01a42ad80710b8a0dc41a7922d001a001c00b80c30791005e519811d1705000e046801500f601ac05580370b5e048c000809306e201c409b80690ab617141a7922d001a001c294871100060f0c00d8701171100360468007000200340168017012648b4011837100f6010c92f821b00e2021c3538a491466214c5224017811a015c04680f1002a00440c180aa801b01a40468001002a0034916932300ae2632006c08d001a015c06781e1000e00540a181450156086c5248a4507fa005c519400d8022001c00080150032003497c89d30436290a008c7570eb60234008805714f1004604680110752088400e8081017601a404a802d0eae049401881fb043a1bac0a580211575007604680110442074c00a8043019e007403b80eb011602ac0a1831b1e8603247ef401d808608840e983e7002a01740558361003a007c01280670355009602e8043019e007c00a81d306c606dc1f38221002202ac1b0801d0a8a150c0128fc31e7a10b490180c8804b0c8c11e8202803f088400a805d009602aa00ec0cf003a014c3528048803b05a4000801506c606b48cd80c5007601cc141805a8023001c3ab875b17a1001e0468015000e01ec03580ab0002024c043826d006e16bc0388371024604dc034855b0b8a0d3c008821b0036007c00e8207023236e43c1878721ba1dfc0128027151a07747df80e90339009e0468007002a01ec03580ab0022021c000809306e20d3c2e280690ab600dc2d78071024604dc00d801f0ea20362012c08d002a01ec03580ab00d2156c0388093069e4cfc931814b018206bc03a8c52803b23547a4814b029a4cfc18e401b8436045c06580c280230234003807b010e00040498371002a01ac0558071006e16bc091813704da028c00880250071005e08d801180aa3d52005c07900560c841b28fcc800f0c94003800b044a004412d802c8023023402b8007001608941ab801100d2025403c855b019e0c0c3ad81250c8629e2008c757000d002e00a83a4800f00541d2808d000e002c0b5800f810e01ea003c08d064a1c0c0f880cf17c615cc08280790e4201ec038806b03924d845ee80070021002e2b984f306b20c94005802d001e000c87c80170dd63f1c7f58fe7012a474403c8fdb1c720bfc1918fee802f13cc192800b005a003c00190f90ae60d645f683d1001a295408c82cb171e005c550801d0296009c03e8079012a006a013c08d22aa0e4c1c38391206a000400a823f054e270c1208c53007e067a00ec1190ef9005e1e8824e801f086c108800f14aa043c0bd400f8ea2295c00b8aa28017023419285290e22000c10d80570199002634c8001800201a4367808d075601ea000c223001200541ee84c3264601a401480e7010e15ec0f080170286000407a80ab24c60304629848b04be0a6a004c05d006a00240058223077601a401386d1005e003c169800d017e0104019400f804e01a400e80350012088c006800b0da200bc01e8045002a02ac15f80bf02820354016800f04be4a74388809f036a018c77d403d808a005404a82b71dc61a6c0898655086a05046fb815a805f499c32a86e8804f01a40228035003a1b6c35c802700520adc121803d0a86011c0178721055d009e01a86db0d7201a4022800b003a009c02c8083085e037c46b402780d2025411180350776005401392bf02f9009e00584cf00d202540168009006a088c36d808f02be0eec00a80ab003a235c1598191036a1c4404f80848033025404580188017002c36c806908fe02c2005c0690db2002400a80ab006a00740228ee300521a6c35c800b0882150c013800700f23a0438c8e7e804f00d41dd8d630099002e00486d923ea0074054801500de009c0244009803a023430e86cb0012002c01e8445005203bc052403d816e04f401440098d96187400e8d2d087e0024022842e8017023433d867d09a20d0404e85b900120a3c8ce8029001500d602e800d0182314c00ec0151a8e007404840258ea20092011c0150165004e009834f002a00d404c8093004500d61a780930ea2004c00a80350046277a01ac3610eae005404c403183660d0a009c731006200541a7871103be179c1d2801306c20d7c3a8822317ca2e3c01a817b154208c402180f717c100d61788be500fe049c52a821b008602ec8908be113860d0c08c85d3165e203c3c6937680630d3c0498015074a00c43988725069e0d841ac835f05b6004c1118751171e2f945f0826f0bde2da41ea803d024e2dfc52a814b0069))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27550 : (runProg 6 (evenMask 217) (s27550,get4 s27550 0) p27550).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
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
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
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
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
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
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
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
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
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
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h8 h20 h60 h64 h80 h88 h103 h104 h120 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27550 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3689,(R Z7503 u88 88),(R u1 Z3 1)⟩,⟨(R Z772 u80 80),(R Z5057 u20 20),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5782 u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2435,Z6725,Z2435,Z2435⟩⟩,⟨⟨Z181,(R Z4114 u126 126),Z7734,Z181⟩,⟨Z1031,Z5208,Z1031,Z1031⟩,⟨Z1853,Z6064,Z1853,Z1853⟩,⟨(R u113 Z2612 113),(R Z6861 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z377 8),Z4388,(R u8 Z377 8),(R u8 Z377 8)⟩,⟨Z1321,(R Z5383 u20 20),Z1321,Z1321⟩,⟨Z2159,(R Z6294 u80 80),Z2159,Z2159⟩,⟨(R u60 Z3005 60),(R Z7072 u80 80),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z563,(R Z4706 u127 127),Z563,Z563⟩,⟨(R u29 Z1473 29),Z5589,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2272,Z6496,Z2272,Z2272⟩,⟨Z3437,(R Z7312 u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3737,(R Z7543 u104 104),(R u65 Z32 65)⟩,⟨(R u8 Z791 8),Z5091,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1753,(R (R Z5862 u126 126) u127 127),Z1753,Z1753⟩,⟨(R u113 Z2509 113),Z6761,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z247,Z4156,(R Z7769 u104 104),Z247⟩,⟨Z1096,(R Z5266 u126 126),Z1096,Z1096⟩,⟨Z1936,Z6118,Z1936,Z1936⟩,⟨(R u113 Z2713 113),Z6915,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z483,Z4475,Z483,Z483⟩,⟨Z1358,Z5436,Z1358,Z1358⟩,⟨Z2185,(R Z6340 u80 80),Z2185,Z2185⟩,⟨(R u64 (R u60 Z3057 60) 64),Z7125,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z580,(R Z4936 u127 127),Z580,Z580⟩,⟨(R u93 Z1497 93),Z5633,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2306 45),Z6548,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3493,Z7386,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3821,(R Z7640 u88 88),(R u65 Z67 65)⟩,⟨Z921,(R Z5126 u127 127),Z921,Z921⟩,⟨(R u103 Z1798 103),Z5988,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2526 49),Z6801,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z297 u72 72),Z4234,(R Z7809 u104 104),(R Z297 u72 72)⟩,⟨(R Z1145 u88 88),(R Z5318 u20 20),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1974 u104 104),Z6178,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2787,(R Z6951 u104 104),Z2787,Z2787⟩⟩,⟨⟨Z507,Z4534,Z507,Z507⟩,⟨Z1406,Z5489,Z1406,Z1406⟩,⟨Z2220,Z6408,Z2220,Z2220⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7194 u80 80) u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z606,(R Z4978 u127 127),Z606,Z606⟩,⟨(R u93 Z1532 93),(R Z5678 u126 126),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2326 109),Z6596,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3572,(R (R Z7432 u80 80) u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3886,(R Z7671 u88 88),(R u65 Z115 65)⟩,⟨Z967,(R Z5156 u127 127),Z967,Z967⟩,⟨Z1829,Z6020,Z1829,Z1829⟩,⟨(R u113 Z2558 113),(R Z6840 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z359 8),(R (R Z4310 u20 20) u127 127),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R Z1198 u88 88),(R (R Z5351 u20 20) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u8 Z2048 8),(R Z6235 u80 80),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u113 Z2933 113),(R Z7001 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z543,(R Z4615 u126 126),Z543,Z543⟩,⟨(R u60 Z1432 60),Z5532,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2246,(R Z6456 u88 88),Z2246,Z2246⟩,⟨Z3319,(R Z7266 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z716,(R Z5011 u127 127),Z716,Z716⟩,⟨(R u93 Z1591 93),(R Z5736 u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2360 109),Z6654,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3635,(R (R Z7462 u80 80) u104 104),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3708,(R Z7507 u88 88),(R u65 Z20 65)⟩,⟨Z778,Z5068,Z778,Z778⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5805 u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2457,(R Z6733 u80 80),Z2457,Z2457⟩⟩,⟨⟨(R Z188 u72 72),Z4123,Z7739,(R Z188 u72 72)⟩,⟨(R Z1038 u88 88),Z5230,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1860,Z6074,Z1860,Z1860⟩,⟨(R u113 Z2616 113),Z6869,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4422,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1328,(R Z5398 u20 20),Z1328,Z1328⟩,⟨Z2170,(R (R Z6304 u80 80) u88 88),Z2170,Z2170⟩,⟨Z3041,(R Z7079 u80 80),Z3041,Z3041⟩⟩,⟨⟨Z567,(R (R Z4731 u126 126) u127 127),Z567,Z567⟩,⟨(R u93 Z1485 93),(R Z5597 u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2279,Z6508,Z2279,Z2279⟩,⟨Z3455,Z7330,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3759,(R (R Z7570 u88 88) u104 104),(R u1 Z38 1)⟩,⟨(R u8 Z797 8),Z5097,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1760,Z5958,Z1760,Z1760⟩,⟨(R u113 Z2513 113),Z6777,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u8 Z263 8),(R Z4183 u126 126),(R Z7774 u104 104),(R u8 Z263 8)⟩,⟨Z1114,(R Z5283 u126 126),Z1114,Z1114⟩,⟨Z1945,Z6130,Z1945,Z1945⟩,⟨Z2754,(R (R Z6934 u80 80) u88 88),Z2754,Z2754⟩⟩,⟨⟨Z491,(R Z4506 u126 126),Z491,Z491⟩,⟨Z1369,(R Z5453 u127 127),Z1369,Z1369⟩,⟨Z2189,(R Z6356 u88 88),Z2189,Z2189⟩,⟨(R u60 Z3061 60),(R Z7145 u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z585,(R Z4946 u20 20),Z585,Z585⟩,⟨(R u29 Z1503 29),(R Z5645 u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2314 109),Z6556,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3500,(R Z7408 u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R Z7645 u88 88),(R u65 Z71 65)⟩,⟨Z926,(R Z5136 u126 126),Z926,Z926⟩,⟨Z1815,Z5996,Z1815,Z1815⟩,⟨(R u49 Z2530 49),(R Z6819 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z308 8),(R Z4251 u127 127),Z7821,(R u8 Z308 8)⟩,⟨Z1154,(R (R Z5325 u20 20) u126 126),Z1154,Z1154⟩,⟨(R u103 Z2016 103),Z6194,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u120 (R u103 Z2816 103) 120),(R (R Z6974 u88 88) u104 104),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨Z511,(R Z4551 u127 127),Z511,Z511⟩,⟨Z1410,(R Z5501 u126 126),Z1410,Z1410⟩,⟨Z2229,Z6416,Z2229,Z2229⟩,⟨(R u64 Z3169 64),(R Z7199 u80 80),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4982,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1555 29),(R Z5696 u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2331 45),(R Z6608 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3581,(R Z7442 u80 80),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4066,(R Z7685 u88 88),(R u65 Z125 65)⟩,⟨Z984,(R Z5164 u127 127),Z984,Z984⟩,⟨Z1833,Z6034,Z1833,Z1833⟩,⟨(R u49 Z2578 49),Z6845,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u8 Z363 8),Z4318,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u8 Z1215 8),(R Z5358 u20 20),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u109 Z2115 109),(R Z6248 u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2952,(R Z7012 u104 104),Z2952,Z2952⟩⟩,⟨⟨Z547,Z4651,Z547,Z547⟩,⟨Z1442,(R Z5540 u126 126),Z1442,Z1442⟩,⟨(R u60 Z2250 60),(R (R Z6464 u88 88) u104 104),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3352,Z7280,Z3352,Z3352⟩⟩,⟨⟨(R Z720 u80 80),(R Z5020 u127 127),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1623,(R Z5745 u126 126),Z1623,Z1623⟩,⟨(R u45 Z2383 45),Z6668,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3642,(R (R Z7466 u80 80) u104 104),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,(R Z7514 u104 104),(R u65 Z24 65)⟩,⟨(R u8 Z782 8),(R Z5077 u20 20),(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1723,(R (R Z5816 u126 126) u127 127),Z1723,Z1723⟩,⟨(R (R (R Z2485 u80 80) u104 104) u128 128),Z6741,(R (R (R Z2485 u80 80) u104 104) u128 128),(R (R (R Z2485 u80 80) u104 104) u128 128)⟩⟩,⟨⟨(R Z192 u72 72),Z4132,(R Z7745 u104 104),(R Z192 u72 72)⟩,⟨(R u29 Z1044 29),(R Z5245 u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1867 u104 104),Z6086,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u120 Z2660 120),Z6875,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4442,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1347,(R (R Z5407 u20 20) u127 127),Z1347,Z1347⟩,⟨Z2176,(R Z6314 u80 80),Z2176,Z2176⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7095 u88 88),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z571,Z4910,Z571,Z571⟩,⟨(R u93 Z1489 93),(R Z5607 u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2291 u124 124),Z6524,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3462,(R Z7340 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3773,Z7586,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5110,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1765,(R Z5970 u80 80),Z1765,Z1765⟩,⟨(R u113 Z2517 113),(R Z6784 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z283,Z4198,(R Z7797 u104 104),Z283⟩,⟨Z1128,Z5298,Z1128,Z1128⟩,⟨Z1960,(R Z6138 u104 104),Z1960,Z1960⟩,⟨(R u120 Z2763 120),(R (R Z6938 u80 80) u104 104),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z498,Z4515,Z498,Z498⟩,⟨Z1383,(R Z5463 u127 127),Z1383,Z1383⟩,⟨Z2209,(R Z6370 u104 104),Z2209,Z2209⟩,⟨(R u64 (R u60 Z3065 60) 64),Z7158,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨Z591,Z4957,Z591,Z591⟩,⟨(R u29 Z1507 29),Z5658,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2318 109),(R Z6572 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3528,(R Z7421 u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3875,(R Z7657 u88 88),(R u1 Z90 1)⟩,⟨Z932,Z5141,Z932,Z932⟩,⟨Z1821,Z6004,Z1821,Z1821⟩,⟨(R u113 Z2550 113),(R Z6824 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4266 u20 20),Z7840,(R u103 Z345 103)⟩,⟨Z1169,(R Z5334 u20 20),Z1169,Z1169⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6204 u104 104),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u120 Z2867 120),(R Z6979 u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z522,Z4567,Z522,Z522⟩,⟨Z1414,(R Z5520 u127 127),Z1414,Z1414⟩,⟨Z2237,Z6428,Z2237,Z2237⟩,⟨(R u64 (R u60 Z3265 60) 64),(R (R Z7230 u88 88) u104 104),(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4990 u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1566 29),(R (R Z5707 u126 126) u127 127),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2335 45),(R Z6616 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3595,(R Z7448 u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4079,Z7692,(R u65 Z129 65)⟩,⟨Z1017,(R Z5181 u126 126),Z1017,Z1017⟩,⟨Z1837,Z6046,Z1837,Z1837⟩,⟨(R u49 Z2588 49),Z6850,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z367 8),Z4334,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u93 Z1281 93),(R (R Z5371 u20 20) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2133,(R Z6262 u104 104),Z2133,Z2133⟩,⟨Z2965,(R Z7041 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z554,(R Z4671 u127 127),Z554,Z554⟩,⟨Z1450,Z5567,Z1450,Z1450⟩,⟨(R u60 Z2256 60),(R Z6472 u88 88),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3395,(R Z7296 u80 80),Z3395,Z3395⟩⟩,⟨⟨Z729,(R Z5040 u126 126),Z729,Z729⟩,⟨Z1627,(R Z5759 u126 126),Z1627,Z1627⟩,⟨(R u45 Z2395 45),Z6696,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3649,(R Z7477 u80 80),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3724,(R Z7539 u104 104),(R u65 Z28 65)⟩,⟨(R u8 Z786 8),(R Z5083 u20 20),(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1736,(R Z5846 u127 127),Z1736,Z1736⟩,⟨(R u49 Z2495 49),(R Z6749 u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4147,Z7754,(R u65 Z227 65)⟩,⟨(R u93 Z1082 93),(R Z5257 u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1906 109),Z6096,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2673 120),(R Z6893 u104 104),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z472,(R Z4466 u127 127),Z472,Z472⟩,⟨Z1354,Z5425,Z1354,Z1354⟩,⟨Z2180,(R Z6326 u80 80),Z2180,Z2180⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z7112 u88 88),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z576,(R Z4920 u127 127),Z576,Z576⟩,⟨(R u93 Z1493 93),Z5618,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2297 45),(R Z6540 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3467,(R Z7372 u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3811,(R (R Z7635 u88 88) u104 104),(R u65 Z63 65)⟩,⟨(R Z905 u20 20),Z5118,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1789,Z5980,Z1789,Z1789⟩,⟨Z2522,(R Z6790 u80 80),Z2522,Z2522⟩⟩,⟨⟨Z293,Z4211,(R Z7803 u104 104),Z293⟩,⟨Z1140,(R Z5306 u127 127),Z1140,Z1140⟩,⟨Z1970,Z6150,Z1970,Z1970⟩,⟨(R u120 Z2773 120),(R Z6943 u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z502,Z4527,Z502,Z502⟩,⟨Z1395,(R Z5472 u127 127),Z1395,Z1395⟩,⟨Z2213,Z6382,Z2213,Z2213⟩,⟨(R u64 (R u60 Z3069 60) 64),(R Z7188 u80 80),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨Z599,Z4967,Z599,Z599⟩,⟨(R u93 Z1527 93),Z5666,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2322 109),Z6582,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3563,(R (R Z7427 u80 80) u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3880,(R (R Z7664 u88 88) u104 104),(R u1 Z101 1)⟩,⟨(R Z957 u20 20),Z5148,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1825,Z6012,Z1825,Z1825⟩,⟨(R u113 Z2554 113),Z6830,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z355 8),(R Z4292 u20 20),(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1193,(R Z5343 u20 20),Z1193,Z1193⟩,⟨(R (R u103 Z2028 103) u104 104),Z6216,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),Z6987,(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z537,(R Z4587 u127 127),Z537,Z537⟩,⟨(R u60 Z1423 60),Z5526,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2241,Z6444,Z2241,Z2241⟩,⟨(R u64 (R u60 Z3276 60) 64),(R Z7249 u104 104),(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨Z693,Z5003,Z693,Z693⟩,⟨(R u93 Z1580 93),Z5718,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2339 45),Z6632,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3615,(R Z7455 u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4094,(R Z7706 u104 104),(R u8 Z159 8)⟩,⟨Z1024,(R (R Z5192 u126 126) u127 127),Z1024,Z1024⟩,⟨Z1846,(R Z6056 u88 88),Z1846,Z1846⟩,⟨(R u113 Z2602 113),(R Z6856 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z371 8),(R Z4364 u126 126),(R u8 Z371 8),(R u8 Z371 8)⟩,⟨(R u93 Z1299 93),(R Z5376 u20 20),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2152,Z6276,Z2152,Z2152⟩,⟨(R Z2996 u124 124),Z7065,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z559,(R Z4691 u127 127),Z559,Z559⟩,⟨(R Z1462 u124 124),(R Z5579 u126 126),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u60 Z2262 60),(R Z6482 u88 88),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3427,(R Z7301 u80 80),Z3427,Z3427⟩⟩,⟨⟨Z748,(R Z5046 u127 127),Z748,Z748⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z5773 u127 127),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u109 Z2412 109),(R Z6719 u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3671,(R Z7489 u88 88),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3690,(R (R Z7504 u88 88) u104 104),(R u1 Z6 1)⟩,⟨(R Z773 u80 80),Z5062,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5788 u126 126) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u64 Z2452 64),Z6729,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z182,(R Z4115 u126 126),Z7735,Z182⟩,⟨Z1035,Z5211,Z1035,Z1035⟩,⟨Z1854,Z6066,Z1854,Z1854⟩,⟨(R u113 Z2613 113),Z6863,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u8 Z379 8),Z4402,(R u8 Z379 8),(R u8 Z379 8)⟩,⟨Z1322,(R Z5384 u20 20),Z1322,Z1322⟩,⟨Z2164,(R Z6300 u80 80),Z2164,Z2164⟩,⟨(R u60 Z3006 60),(R Z7073 u80 80),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z564,(R Z4707 u127 127),Z564,Z564⟩,⟨(R u29 Z1477 29),Z5591,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2273,Z6500,Z2273,Z2273⟩,⟨Z3451,(R Z7320 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3741,(R Z7544 u104 104),(R u65 Z34 65)⟩,⟨(R u8 Z792 8),Z5092,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1755,(R (R Z5868 u126 126) u127 127),Z1755,Z1755⟩,⟨(R u113 Z2510 113),(R Z6767 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z256,Z4163,(R Z7770 u104 104),Z256⟩,⟨Z1107,(R Z5267 u127 127),Z1107,Z1107⟩,⟨Z1937,Z6120,Z1937,Z1937⟩,⟨(R u113 Z2714 113),(R Z6920 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z486,Z4476,Z486,Z486⟩,⟨Z1359,Z5438,Z1359,Z1359⟩,⟨Z2186,(R Z6342 u80 80),Z2186,Z2186⟩,⟨(R u64 (R u60 Z3058 60) 64),(R Z7129 u104 104),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨Z581,(R Z4939 u20 20),Z581,Z581⟩,⟨(R u93 Z1498 93),(R Z5636 u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2307 45),Z6550,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3495,(R (R Z7399 u80 80) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R Z7641 u88 88),(R u65 Z68 65)⟩,⟨Z922,Z5127,Z922,Z922⟩,⟨Z1799,Z5990,Z1799,Z1799⟩,⟨(R u49 Z2527 49),Z6803,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z298,(R Z4246 u126 126),(R Z7810 u104 104),Z298⟩,⟨Z1146,(R Z5320 u20 20),Z1146,Z1146⟩,⟨Z1975,Z6184,Z1975,Z1975⟩,⟨(R (R Z2808 u39 39) u56 56),Z6956,(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨Z508,(R Z4546 u126 126),Z508,Z508⟩,⟨Z1407,Z5494,Z1407,Z1407⟩,⟨Z2223,Z6410,Z2223,Z2223⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7195 u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z611,Z4979,Z611,Z611⟩,⟨(R u93 Z1534 93),(R Z5679 u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2328 109),(R Z6602 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3574,(R (R Z7436 u80 80) u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4051,(R Z7675 u88 88),(R u65 Z116 65)⟩,⟨Z970,Z5158,Z970,Z970⟩,⟨Z1830,Z6022,Z1830,Z1830⟩,⟨Z2575,Z6841,Z2575,Z2575⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4312 u20 20) u127 127),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R Z1199 u88 88),(R Z5353 u20 20),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2051 u39 39) u56 56),(R Z6236 u80 80),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R u113 Z2934 113),(R Z7009 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z544,(R Z4616 u126 126),Z544,Z544⟩,⟨(R Z1434 u20 20),Z5535,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2247,(R Z6458 u88 88),Z2247,Z2247⟩,⟨Z3328,(R Z7267 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z717,Z5014,Z717,Z717⟩,⟨(R u93 Z1593 93),(R Z5737 u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2362 109),Z6656,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3637,(R (R Z7463 u80 80) u104 104),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3710,(R Z7508 u88 88),(R u65 Z21 65)⟩,⟨(R u8 Z779 8),(R Z5072 u127 127),(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5806 u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z6736 u88 88),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨(R Z189 u72 72),(R Z4126 u20 20),(R Z7741 u104 104),(R Z189 u72 72)⟩,⟨(R Z1040 u88 88),Z5236,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1864,Z6078,Z1864,Z1864⟩,⟨(R u113 Z2617 113),Z6871,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4427,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1329,(R (R Z5401 u20 20) u126 126),Z1329,Z1329⟩,⟨Z2171,(R Z6308 u80 80),Z2171,Z2171⟩,⟨Z3045,(R Z7080 u80 80),Z3045,Z3045⟩⟩,⟨⟨Z568,(R (R Z4732 u126 126) u127 127),Z568,Z568⟩,⟨(R u93 Z1486 93),Z5601,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2281,Z6512,Z2281,Z2281⟩,⟨Z3456,(R Z7332 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R Z7575 u88 88),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5100 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1761,Z5962,Z1761,Z1761⟩,⟨(R u113 Z2514 113),(R (R Z6781 u80 80) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z267,(R Z4187 u127 127),Z7776,Z267⟩,⟨Z1116,(R Z5284 u127 127),Z1116,Z1116⟩,⟨Z1946,Z6132,Z1946,Z1946⟩,⟨(R Z2755 u56 56),(R Z6935 u80 80),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z492,(R Z4510 u127 127),Z492,Z492⟩,⟨Z1370,Z5455,Z1370,Z1370⟩,⟨Z2197,Z6362,Z2197,Z2197⟩,⟨(R u60 Z3062 60),(R Z7146 u104 104),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z587,(R Z4947 u20 20),Z587,Z587⟩,⟨(R u29 Z1504 29),(R Z5646 u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2315 109),Z6560,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3503,(R Z7409 u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z87,Z3861,(R Z7649 u88 88),Z87⟩,⟨Z927,(R Z5137 u127 127),Z927,Z927⟩,⟨Z1818,(R Z5998 u104 104),Z1818,Z1818⟩,⟨(R u49 Z2531 49),(R Z6820 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4254 u20 20),Z7830,(R u103 Z341 103)⟩,⟨Z1155,(R Z5328 u20 20),Z1155,Z1155⟩,⟨(R u103 Z2019 103),Z6196,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u120 (R u103 Z2819 103) 120),(R Z6975 u88 88),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨Z512,(R Z4552 u127 127),Z512,Z512⟩,⟨Z1411,(R Z5502 u127 127),Z1411,Z1411⟩,⟨Z2231,(R Z6418 u104 104),Z2231,Z2231⟩,⟨Z3183,(R Z7200 u80 80),Z3183,Z3183⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4984,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1556 29),(R Z5697 u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2332 45),(R Z6610 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3585,(R Z7444 u80 80),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4070,Z7688,(R u65 Z126 65)⟩,⟨Z985,Z5173,Z985,Z985⟩,⟨Z1834,Z6036,Z1834,Z1834⟩,⟨(R u49 Z2579 49),Z6846,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z364 8),Z4322,(R u8 Z364 8),(R u8 Z364 8)⟩,⟨(R (R Z1223 u20 20) u56 56),(R (R Z5362 u20 20) u127 127),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u109 Z2121 109),Z6252,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z2958 60),(R Z7013 u104 104),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z548,Z4654,Z548,Z548⟩,⟨Z1444,(R Z5541 u127 127),Z1444,Z1444⟩,⟨(R u60 Z2252 60),(R Z6466 u88 88),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3357,Z7281,Z3357,Z3357⟩⟩,⟨⟨(R Z721 u80 80),(R Z5027 u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u64 Z1624 64),(R Z5746 u127 127),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u45 Z2385 45),Z6674,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3644,(R Z7471 u80 80),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3718,Z7517,(R u65 Z25 65)⟩,⟨Z783,(R Z5078 u20 20),Z783,Z783⟩,⟨Z1733,(R Z5841 u126 126),Z1733,Z1733⟩,⟨(R (R (R Z2486 u80 80) u104 104) u128 128),Z6742,(R (R (R Z2486 u80 80) u104 104) u128 128),(R (R (R Z2486 u80 80) u104 104) u128 128)⟩⟩,⟨⟨(R Z193 u72 72),Z4134,(R Z7746 u104 104),(R Z193 u72 72)⟩,⟨(R u93 Z1070 93),Z5248,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1869 u104 104),Z6088,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u120 Z2661 120),Z6881,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z455,Z4447,Z455,Z455⟩,⟨Z1348,(R (R Z5410 u20 20) u126 126),Z1348,Z1348⟩,⟨Z2177,(R Z6316 u80 80),Z2177,Z2177⟩,⟨(R Z3049 u124 124),(R Z7107 u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z573,Z4911,Z573,Z573⟩,⟨(R u93 Z1490 93),Z5610,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2292 u124 124),Z6528,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3463,(R Z7341 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3793,(R Z7607 u104 104),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5115,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1786 u39 39),(R Z5972 u80 80),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2518 113),(R (R Z6785 u80 80) u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z290,Z4202,(R Z7798 u104 104),Z290⟩,⟨Z1131,(R Z5301 u126 126),Z1131,Z1131⟩,⟨Z1967,(R Z6140 u104 104),Z1967,Z1967⟩,⟨(R u120 Z2764 120),(R Z6939 u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z499,Z4516,Z499,Z499⟩,⟨Z1388,Z5464,Z1388,Z1388⟩,⟨Z2210,(R Z6372 u104 104),Z2210,Z2210⟩,⟨(R u60 Z3066 60),Z7170,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z593,Z4959,Z593,Z593⟩,⟨(R u29 Z1508 29),(R Z5661 u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2319 109),Z6576,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3531,(R (R Z7423 u80 80) u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3876,(R (R Z7660 u88 88) u104 104),(R u1 Z91 1)⟩,⟨Z933,Z5143,Z933,Z933⟩,⟨Z1822,Z6006,Z1822,Z1822⟩,⟨(R u113 Z2551 113),(R Z6826 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4276 u20 20),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1186,(R Z5335 u20 20),Z1186,Z1186⟩,⟨(R (R u103 Z2025 103) u104 104),Z6208,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z6980 u88 88),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z531,Z4568,Z531,Z531⟩,⟨Z1416,Z5521,Z1416,Z1416⟩,⟨Z2238,Z6430,Z2238,Z2238⟩,⟨(R u64 Z3267 64),(R Z7231 u88 88),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z671,Z4991,Z671,Z671⟩,⟨(R u29 Z1567 29),Z5712,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2336 45),(R Z6620 u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3596,(R Z7450 u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4080,(R Z7697 u104 104),(R u65 Z130 65)⟩,⟨Z1018,(R Z5182 u127 127),Z1018,Z1018⟩,⟨Z1838,Z6050,Z1838,Z1838⟩,⟨(R u49 Z2589 49),Z6851,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u8 Z368 8),Z4336,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u93 Z1286 93),(R (R Z5372 u20 20) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2136,(R Z6264 u104 104),Z2136,Z2136⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7045 u104 104),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z555,(R Z4686 u126 126),Z555,Z555⟩,⟨Z1451,Z5572,Z1451,Z1451⟩,⟨(R u60 Z2258 60),(R Z6474 u88 88),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3413,(R Z7298 u80 80),Z3413,Z3413⟩⟩,⟨⟨Z745,(R Z5041 u127 127),Z745,Z745⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5760 u127 127),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u45 Z2398 45),Z6704,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3651,(R Z7481 u80 80),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3725,(R Z7540 u104 104),(R u65 Z29 65)⟩,⟨(R u8 Z788 8),(R (R Z5086 u20 20) u126 126),(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1737,(R (R Z5852 u126 126) u127 127),Z1737,Z1737⟩,⟨(R u49 Z2505 49),(R Z6752 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4148,Z7756,(R u65 Z232 65)⟩,⟨(R u93 Z1083 93),Z5259,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6108,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2678 u124 124),(R Z6902 u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z475,(R Z4467 u127 127),Z475,Z475⟩,⟨Z1355,Z5426,Z1355,Z1355⟩,⟨Z2182,(R Z6328 u80 80),Z2182,Z2182⟩,⟨(R u60 Z3054 60),(R Z7115 u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z577,Z4926,Z577,Z577⟩,⟨(R u93 Z1494 93),(R Z5623 u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2300 45),Z6542,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3488,(R Z7375 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3813,(R Z7636 u88 88),(R u65 Z64 65)⟩,⟨(R Z906 u20 20),Z5120,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1791 u39 39),(R Z5982 u88 88),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2523 49),(R Z6791 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z294 u72 72),Z4215,(R Z7805 u104 104),(R Z294 u72 72)⟩,⟨(R Z1142 u88 88),(R (R Z5312 u126 126) u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1971 u104 104),Z6160,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u120 Z2776 120),(R Z6944 u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z503,Z4528,Z503,Z503⟩,⟨Z1396,Z5474,Z1396,Z1396⟩,⟨Z2214,Z6390,Z2214,Z2214⟩,⟨(R u64 (R u60 Z3070 60) 64),(R (R Z7190 u80 80) u88 88),(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨Z600,Z4968,Z600,Z600⟩,⟨(R u93 Z1528 93),Z5667,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2323 109),Z6584,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3564,(R (R Z7428 u80 80) u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3881,(R (R Z7665 u88 88) u104 104),(R u1 Z102 1)⟩,⟨(R Z958 u20 20),Z5150,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1826,Z6014,Z1826,Z1826⟩,⟨(R u113 Z2555 113),(R Z6831 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z356 8),(R Z4294 u20 20),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R Z1195 u88 88),(R Z5345 u20 20),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2029 103),Z6218,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),Z6989,(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z539,(R Z4588 u127 127),Z539,Z539⟩,⟨Z1425,Z5527,Z1425,Z1425⟩,⟨Z2242,(R Z6450 u88 88),Z2242,Z2242⟩,⟨(R u64 (R u60 Z3277 60) 64),Z7251,(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨Z694,Z5005,Z694,Z694⟩,⟨(R u93 Z1581 93),(R Z5723 u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2356 109),Z6636,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3620,(R Z7458 u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4095,(R Z7707 u104 104),(R Z165 u20 20)⟩,⟨Z1025,(R Z5197 u20 20),Z1025,Z1025⟩,⟨Z1847,Z6058,Z1847,Z1847⟩,⟨(R u113 Z2603 113),(R Z6857 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z372 8),(R Z4366 u127 127),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1304,(R Z5377 u20 20),Z1304,Z1304⟩,⟨Z2156,Z6280,Z2156,Z2156⟩,⟨(R Z2997 u126 126),Z7066,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z560,(R Z4702 u126 126),Z560,Z560⟩,⟨(R Z1463 u124 124),(R Z5580 u127 127),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2264,(R Z6484 u88 88),Z2264,Z2264⟩,⟨Z3432,(R Z7302 u80 80),Z3432,Z3432⟩⟩,⟨⟨Z750,(R Z5049 u126 126),Z750,Z750⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z5777 u126 126),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6720,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3672,(R Z7493 u104 104),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3691,(R Z7505 u88 88),(R u1 Z18 1)⟩,⟨(R Z774 u80 80),Z5064,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5797,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2453,Z6731,Z2453,Z2453⟩⟩,⟨⟨Z183,(R Z4118 u127 127),Z7736,Z183⟩,⟨(R Z1036 u88 88),Z5217,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1858,Z6068,Z1858,Z1858⟩,⟨(R u113 Z2614 113),Z6864,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z406,(R Z4414 u126 126),Z406,Z406⟩,⟨Z1323,(R (R Z5388 u20 20) u126 126),Z1323,Z1323⟩,⟨Z2165,(R (R Z6302 u80 80) u88 88),Z2165,Z2165⟩,⟨(R u60 Z3009 60),(R (R Z7074 u80 80) u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z565,(R Z4708 u127 127),Z565,Z565⟩,⟨(R u29 Z1483 29),Z5593,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2275,(R Z6502 u104 104),Z2275,Z2275⟩,⟨Z3452,Z7326,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3756,Z7552,Z35⟩,⟨(R u8 Z794 8),Z5093,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1756,Z5954,Z1756,Z1756⟩,⟨(R u113 Z2511 113),(R Z6771 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u8 Z261 8),Z4170,(R Z7771 u104 104),(R u8 Z261 8)⟩,⟨Z1108,(R Z5275 u126 126),Z1108,Z1108⟩,⟨Z1940,(R Z6122 u88 88),Z1940,Z1940⟩,⟨Z2731,(R Z6924 u104 104),Z2731,Z2731⟩⟩,⟨⟨Z488,Z4491,Z488,Z488⟩,⟨Z1360,Z5448,Z1360,Z1360⟩,⟨Z2187,(R Z6344 u80 80),Z2187,Z2187⟩,⟨(R u64 (R u60 Z3059 60) 64),Z7132,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨Z583,(R Z4941 u20 20),Z583,Z583⟩,⟨(R u93 Z1499 93),(R Z5637 u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2312 45),Z6552,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3496,(R (R Z7403 u80 80) u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3825,(R Z7643 u88 88),(R u65 Z69 65)⟩,⟨Z923,Z5131,Z923,Z923⟩,⟨(R u103 Z1808 103),Z5992,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2528 49),Z6813,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z299 u72 72),(R Z4247 u126 126),(R Z7815 u104 104),(R Z299 u72 72)⟩,⟨(R Z1147 u88 88),(R Z5321 u20 20),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1976 u104 104),(R Z6186 u88 88),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z6963 u104 104),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z509,(R Z4547 u126 126),Z509,Z509⟩,⟨Z1408,(R Z5497 u126 126),Z1408,Z1408⟩,⟨Z2224,Z6412,Z2224,Z2224⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7196 u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z616 u80 80),Z4980,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1553,Z5688,Z1553,Z1553⟩,⟨Z2329,(R Z6604 u104 104),Z2329,Z2329⟩,⟨Z3575,(R Z7437 u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4058 u20 20),(R Z7676 u88 88),(R u65 Z117 65)⟩,⟨Z979,Z5159,Z979,Z979⟩,⟨Z1831,Z6024,Z1831,Z1831⟩,⟨(R u49 Z2576 49),Z6842,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z361 8),Z4314,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u8 Z1204 8),(R Z5354 u20 20),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u45 Z2084 45),Z6244,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2942,(R Z7010 u104 104),Z2942,Z2942⟩⟩,⟨⟨Z545,(R Z4619 u127 127),Z545,Z545⟩,⟨Z1440,Z5536,Z1440,Z1440⟩,⟨(R u60 Z2248 60),(R Z6460 u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3333,(R Z7269 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R Z718 u80 80),Z5016,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1604 u127 127),(R Z5741 u126 126),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 Z2364 109),Z6660,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3639,(R (R Z7464 u80 80) u104 104),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3712,(R Z7509 u88 88),(R u65 Z22 65)⟩,⟨Z780,(R Z5073 u20 20),Z780,Z780⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5809 u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6737,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨(R Z190 u72 72),Z4130,(R Z7742 u104 104),(R Z190 u72 72)⟩,⟨(R Z1041 u88 88),Z5240,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1865 u104 104),Z6080,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2628,Z6872,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z441 65),Z4431,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1330,(R (R Z5402 u20 20) u127 127),Z1330,Z1330⟩,⟨Z2174,(R Z6310 u80 80),Z2174,Z2174⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7083 u88 88),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z569,Z4904,Z569,Z569⟩,⟨(R u93 Z1487 93),Z5603,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2283,Z6516,Z2283,Z2283⟩,⟨Z3458,(R (R Z7335 u88 88) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3765,(R Z7576 u88 88),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5101 u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1762,Z5964,Z1762,Z1762⟩,⟨(R u113 Z2515 113),(R Z6782 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z281,(R Z4190 u20 20),Z7782,Z281⟩,⟨Z1119,(R Z5296 u126 126),Z1119,Z1119⟩,⟨Z1956,Z6134,Z1956,Z1956⟩,⟨(R Z2757 u56 56),(R Z6936 u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z496,(R Z4511 u127 127),Z496,Z496⟩,⟨Z1380,Z5459,Z1380,Z1380⟩,⟨Z2198,Z6366,Z2198,Z2198⟩,⟨(R u64 (R u60 Z3063 60) 64),(R Z7147 u104 104),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨Z588,(R (R Z4950 u20 20) u126 126),Z588,Z588⟩,⟨(R u29 Z1505 29),(R (R Z5652 u126 126) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2316 109),Z6564,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3505,(R (R Z7415 u80 80) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3866,(R (R Z7652 u88 88) u104 104),Z88⟩,⟨Z930,Z5138,Z930,Z930⟩,⟨Z1819,(R Z6000 u104 104),Z1819,Z1819⟩,⟨(R u49 Z2532 49),(R (R Z6821 u88 88) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4258 u20 20),Z7833,(R u103 Z342 103)⟩,⟨Z1158,(R Z5329 u20 20),Z1158,Z1158⟩,⟨(R u103 Z2021 103),Z6200,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u120 Z2820 120),(R Z6976 u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z518,Z4555,Z518,Z518⟩,⟨Z1412,(R (R Z5508 u126 126) u127 127),Z1412,Z1412⟩,⟨Z2235,(R Z6420 u104 104),Z2235,Z2235⟩,⟨(R u64 Z3216 64),(R Z7203 u88 88),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4986,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1564 29),(R Z5700 u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2333 45),(R Z6612 u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3589,(R (R Z7445 u80 80) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4074,(R Z7689 u104 104),(R u65 Z127 65)⟩,⟨Z986,(R Z5176 u126 126),Z986,Z986⟩,⟨Z1835,(R Z6042 u80 80),Z1835,Z1835⟩,⟨(R u49 Z2586 49),(R Z6848 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u8 Z365 8),Z4328,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1254,(R Z5366 u20 20),Z1254,Z1254⟩,⟨(R u109 Z2122 109),Z6256,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2959 60),(R Z7014 u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z550,(R Z4666 u126 126),Z550,Z550⟩,⟨Z1445,Z5546,Z1445,Z1445⟩,⟨(R u60 Z2254 60),(R Z6468 u88 88),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3359,Z7290,Z3359,Z3359⟩⟩,⟨⟨Z722,(R Z5028 u127 127),Z722,Z722⟩,⟨(R u64 Z1625 64),(R (R Z5752 u126 126) u127 127),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u45 Z2386 45),Z6676,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3645,(R Z7472 u80 80),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,(R Z7523 u104 104),(R u65 Z26 65)⟩,⟨Z784,(R Z5081 u20 20),Z784,Z784⟩,⟨Z1734,(R Z5842 u127 127),Z1734,Z1734⟩,⟨(R (R (R Z2487 u80 80) u104 104) u128 128),Z6743,(R (R (R Z2487 u80 80) u104 104) u128 128),(R (R (R Z2487 u80 80) u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z221 65),Z4136,Z7748,(R u65 Z221 65)⟩,⟨(R u93 Z1076 93),Z5253,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1870 u104 104),Z6090,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u120 Z2666 120),(R Z6886 u80 80),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z459,Z4450,Z459,Z459⟩,⟨Z1349,(R (R Z5411 u20 20) u127 127),Z1349,Z1349⟩,⟨Z2178,(R (R Z6318 u80 80) u104 104),Z2178,Z2178⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7110 u88 88) u104 104),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z574,Z4916,Z574,Z574⟩,⟨(R u93 Z1491 93),(R Z5615 u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2293 u124 124),Z6536,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3464,(R Z7345 u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3794,Z7616,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5116,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1787 u39 39),Z5974,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2519 113),(R Z6787 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z291,Z4203,(R Z7800 u104 104),Z291⟩,⟨Z1138,(R Z5302 u127 127),Z1138,Z1138⟩,⟨Z1968,Z6144,Z1968,Z1968⟩,⟨Z2770,(R Z6940 u80 80),Z2770,Z2770⟩⟩,⟨⟨Z500,Z4519,Z500,Z500⟩,⟨Z1391,Z5468,Z1391,Z1391⟩,⟨Z2211,Z6374,Z2211,Z2211⟩,⟨(R u60 Z3067 60),Z7182,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z594,(R Z4964 u126 126),Z594,Z594⟩,⟨(R u29 Z1509 29),(R Z5662 u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2320 109),Z6578,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3536,(R (R Z7424 u80 80) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3877,(R (R Z7661 u88 88) u104 104),(R u1 Z92 1)⟩,⟨Z934,(R Z5146 u126 126),Z934,Z934⟩,⟨Z1823,Z6008,Z1823,Z1823⟩,⟨(R u113 Z2552 113),(R Z6827 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4280 u20 20),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1187,(R Z5341 u20 20),Z1187,Z1187⟩,⟨(R (R u103 Z2026 103) u104 104),Z6212,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),Z6982,(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨Z534,(R Z4583 u126 126),Z534,Z534⟩,⟨(R u60 Z1417 60),Z5522,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2239,Z6432,Z2239,Z2239⟩,⟨(R u64 (R u60 Z3270 60) 64),(R Z7235 u88 88),(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩,⟨⟨Z682,Z4997,Z682,Z682⟩,⟨(R u29 Z1568 29),(R Z5715 u126 126),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2337 45),(R Z6622 u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3613,(R Z7451 u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z141,Z4083,Z7699,Z141⟩,⟨Z1019,(R Z5185 u126 126),Z1019,Z1019⟩,⟨Z1840,Z6052,Z1840,Z1840⟩,⟨(R u49 Z2590 49),Z6853,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z369 8),Z4347,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u93 Z1292 93),(R Z5373 u20 20),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2150,Z6268,Z2150,Z2150⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7056 u88 88),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z556,(R Z4687 u126 126),Z556,Z556⟩,⟨Z1453,(R Z5575 u126 126),Z1453,Z1453⟩,⟨(R u60 Z2259 60),(R Z6476 u88 88),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3417,(R (R Z7299 u80 80) u104 104),Z3417,Z3417⟩⟩,⟨⟨Z746,Z5042,Z746,Z746⟩,⟨(R (R Z1654 u88 88) u128 128),Z5769,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u109 Z2409 109),Z6713,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3653,(R Z7484 u80 80),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3733,(R Z7541 u104 104),(R u65 Z30 65)⟩,⟨Z789,Z5088,Z789,Z789⟩,⟨Z1749,(R Z5855 u126 126),Z1749,Z1749⟩,⟨(R u113 Z2506 113),(R Z6756 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4151,Z7757,(R u65 Z233 65)⟩,⟨Z1091,Z5261,Z1091,Z1091⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6110 u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2682 49),(R Z6905 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z478,Z4471,Z478,Z478⟩,⟨Z1356,(R Z5430 u127 127),Z1356,Z1356⟩,⟨Z2183,(R Z6330 u80 80),Z2183,Z2183⟩,⟨(R u60 Z3055 60),(R Z7116 u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z578,Z4932,Z578,Z578⟩,⟨(R u93 Z1495 93),(R Z5624 u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2302 45),Z6544,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3489,Z7383,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3816,(R Z7637 u88 88),(R u65 Z65 65)⟩,⟨(R Z907 u20 20),Z5122,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u103 Z1796 103),(R Z5984 u88 88),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2524 49),(R Z6794 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z295 u72 72),Z4219,(R Z7806 u104 104),(R Z295 u72 72)⟩,⟨(R Z1143 u88 88),(R Z5313 u20 20),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1972 u104 104),Z6164,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2779,(R Z6947 u88 88),Z2779,Z2779⟩⟩,⟨⟨Z504,Z4531,Z504,Z504⟩,⟨Z1402,Z5475,Z1402,Z1402⟩,⟨Z2215,(R Z6402 u88 88),Z2215,Z2215⟩,⟨(R u64 (R u60 Z3071 60) 64),(R Z7191 u80 80),(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨Z601,Z4974,Z601,Z601⟩,⟨(R u93 Z1529 93),(R Z5670 u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2324 109),Z6588,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3566,(R (R Z7429 u80 80) u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3883,(R Z7667 u88 88),(R u1 Z103 1)⟩,⟨(R Z959 u20 20),Z5152,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1827,Z6016,Z1827,Z1827⟩,⟨(R u113 Z2556 113),Z6836,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z4306 u20 20) u126 126),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R Z1196 u88 88),(R Z5347 u20 20),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u8 Z2043 8),Z6224,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u49 Z2895 49),(R Z6993 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z541,Z4595,Z541,Z541⟩,⟨(R u60 Z1426 60),(R Z5530 u126 126),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2244,(R Z6452 u88 88),Z2244,Z2244⟩,⟨(R u64 (R u60 Z3283 60) 64),(R Z7257 u104 104),(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨Z695,Z5007,Z695,Z695⟩,⟨(R u93 Z1582 93),(R Z5724 u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2357 109),Z6644,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3632,(R Z7459 u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z175,Z4099,(R Z7710 u104 104),Z175⟩,⟨Z1029,(R Z5202 u20 20),Z1029,Z1029⟩,⟨Z1848,Z6060,Z1848,Z1848⟩,⟨(R u113 Z2604 113),(R Z6858 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z373 8),(R Z4368 u127 127),(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1307,(R (R Z5380 u20 20) u126 126),Z1307,Z1307⟩,⟨Z2157,Z6284,Z2157,Z2157⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z7068 u80 80),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z561,(R Z4703 u126 126),Z561,Z561⟩,⟨(R Z1465 u124 124),(R (R Z5586 u126 126) u127 127),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2269,(R Z6486 u88 88),Z2269,Z2269⟩,⟨Z3433,(R Z7305 u80 80),Z3433,Z3433⟩⟩,⟨⟨Z770,(R Z5050 u127 127),Z770,Z770⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z5778 u127 127),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u109 Z2421 109),Z6722,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3674,(R Z7501 u88 88),Z3674,Z3674⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3707,(R Z7506 u88 88),(R u65 Z19 65)⟩,⟨Z776,Z5066,Z776,Z776⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5800 u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u64 Z2455 64),Z6732,(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨Z187,(R Z4119 u127 127),Z7738,Z187⟩,⟨(R Z1037 u88 88),Z5224,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1859,(R Z6070 u104 104),Z1859,Z1859⟩,⟨(R u113 Z2615 113),Z6866,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4418 u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1327,(R (R Z5389 u20 20) u127 127),Z1327,Z1327⟩,⟨Z2166,(R (R Z6303 u80 80) u88 88),Z2166,Z2166⟩,⟨Z3018,(R Z7076 u80 80),Z3018,Z3018⟩⟩,⟨⟨Z566,(R (R Z4730 u126 126) u127 127),Z566,Z566⟩,⟨(R u93 Z1484 93),(R Z5596 u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2277,(R Z6504 u104 104),Z2277,Z2277⟩,⟨Z3454,Z7329,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3758,(R Z7567 u88 88),(R u1 Z37 1)⟩,⟨(R u8 Z795 8),Z5096,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1759,Z5956,Z1759,Z1759⟩,⟨(R u113 Z2512 113),Z6774,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u8 Z262 8),(R Z4182 u126 126),(R Z7773 u104 104),(R u8 Z262 8)⟩,⟨Z1111,(R Z5276 u127 127),Z1111,Z1111⟩,⟨Z1943,Z6128,Z1943,Z1943⟩,⟨Z2734,(R Z6932 u80 80),Z2734,Z2734⟩⟩,⟨⟨Z489,Z4492,Z489,Z489⟩,⟨Z1368,Z5449,Z1368,Z1368⟩,⟨Z2188,(R Z6354 u88 88),Z2188,Z2188⟩,⟨(R u60 Z3060 60),(R Z7137 u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z584,(R Z4942 u20 20),Z584,Z584⟩,⟨(R u29 Z1501 29),(R Z5641 u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2313 109),Z6554,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3498,(R Z7406 u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R (R Z7644 u88 88) u104 104),(R u65 Z70 65)⟩,⟨Z924,Z5132,Z924,Z924⟩,⟨(R u103 Z1809 103),Z5994,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2529 49),(R Z6818 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z300,(R Z4250 u127 127),Z7818,Z300⟩,⟨Z1148,(R Z5322 u20 20),Z1148,Z1148⟩,⟨(R u103 Z2015 103),(R Z6188 u88 88),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R Z2812 u39 39) u56 56),(R Z6971 u88 88),(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨Z510,(R Z4550 u127 127),Z510,Z510⟩,⟨Z1409,(R Z5498 u127 127),Z1409,Z1409⟩,⟨Z2225,Z6414,Z2225,Z2225⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7197 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4981,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1554 29),Z5693,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2330 45),(R Z6606 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3578,(R Z7441 u80 80),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4062,(R Z7680 u88 88),(R u65 Z118 65)⟩,⟨Z983,(R Z5163 u126 126),Z983,Z983⟩,⟨Z1832,Z6030,Z1832,Z1832⟩,⟨(R u49 Z2577 49),Z6843,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u8 Z362 8),Z4316,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u8 Z1209 8),(R Z5357 u20 20),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u109 Z2110 109),(R Z6246 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2946,(R Z7011 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z546,(R Z4620 u127 127),Z546,Z546⟩,⟨Z1441,Z5537,Z1441,Z1441⟩,⟨Z2249,(R (R Z6462 u88 88) u104 104),Z2249,Z2249⟩,⟨Z3351,Z7278,Z3351,Z3351⟩⟩,⟨⟨(R Z719 u80 80),(R Z5019 u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1606,(R Z5742 u127 127),Z1606,Z1606⟩,⟨(R Z2381 u126 126),Z6664,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3641,(R (R Z7465 u80 80) u104 104),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3715,(R Z7510 u88 88),(R u65 Z23 65)⟩,⟨Z781,(R Z5075 u20 20),Z781,Z781⟩,⟨Z1712,(R Z5810 u127 127),Z1712,Z1712⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z6740 u104 104),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z191,Z4131,(R Z7743 u104 104),Z191⟩,⟨Z1042,Z5242,Z1042,Z1042⟩,⟨(R Z1866 u104 104),Z6082,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R Z2651 u20 20) u56 56),Z6874,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4434,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1344,(R (R Z5406 u20 20) u126 126),Z1344,Z1344⟩,⟨Z2175,(R Z6312 u80 80),Z2175,Z2175⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7087 u104 104),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z570,Z4906,Z570,Z570⟩,⟨(R u93 Z1488 93),(R Z5606 u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2286,Z6520,Z2286,Z2286⟩,⟨Z3460,(R Z7336 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3767,Z7581,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5104,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1763,Z5966,Z1763,Z1763⟩,⟨(R u113 Z2516 113),(R Z6783 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z282,Z4196,Z7784,Z282⟩,⟨Z1120,(R Z5297 u127 127),Z1120,Z1120⟩,⟨Z1957,Z6136,Z1957,Z1957⟩,⟨(R Z2760 u56 56),(R Z6937 u80 80),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z497,(R Z4512 u127 127),Z497,Z497⟩,⟨Z1381,(R Z5462 u126 126),Z1381,Z1381⟩,⟨Z2199,Z6368,Z2199,Z2199⟩,⟨(R u64 (R u60 Z3064 60) 64),(R Z7149 u104 104),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨Z590,(R (R Z4951 u20 20) u127 127),Z590,Z590⟩,⟨(R u29 Z1506 29),Z5657,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2317 109),(R Z6570 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3506,(R Z7420 u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3868,(R Z7653 u88 88),(R u1 Z89 1)⟩,⟨Z931,Z5139,Z931,Z931⟩,⟨Z1820,Z6002,Z1820,Z1820⟩,⟨(R u113 Z2549 113),(R Z6822 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4262 u20 20),Z7834,(R u103 Z344 103)⟩,⟨Z1167,(R Z5331 u20 20),Z1167,Z1167⟩,⟨(R u103 Z2022 103),(R Z6202 u104 104),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u120 (R u103 Z2823 103) 120),(R Z6977 u88 88),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨Z519,Z4563,Z519,Z519⟩,⟨Z1413,Z5516,Z1413,Z1413⟩,⟨Z2236,Z6424,Z2236,Z2236⟩,⟨Z3237,(R Z7207 u104 104),Z3237,Z3237⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4989 u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1565 29),(R Z5701 u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2334 45),(R Z6614 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3591,(R Z7447 u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4078,Z7691,(R u65 Z128 65)⟩,⟨Z988,(R Z5177 u127 127),Z988,Z988⟩,⟨Z1836,(R Z6044 u80 80),Z1836,Z1836⟩,⟨(R u49 Z2587 49),Z6849,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u8 Z366 8),Z4331,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u29 Z1255 29),(R Z5368 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2128 109),Z6260,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z2962 60),Z7034,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z551,(R Z4667 u126 126),Z551,Z551⟩,⟨Z1447,(R Z5549 u126 126),Z1447,Z1447⟩,⟨Z2255,(R Z6470 u88 88),Z2255,Z2255⟩,⟨Z3393,(R (R Z7295 u80 80) u88 88),Z3393,Z3393⟩⟩,⟨⟨Z724,Z5037,Z724,Z724⟩,⟨(R u64 Z1626 64),Z5754,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u45 Z2394 45),Z6680,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3647,(R Z7476 u80 80),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3722,(R Z7531 u104 104),(R u65 Z27 65)⟩,⟨(R u8 Z785 8),(R Z5082 u20 20),(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1735,(R Z5845 u126 126),Z1735,Z1735⟩,⟨(R u49 Z2490 49),Z6745,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4142,Z7749,(R u65 Z226 65)⟩,⟨(R u93 Z1077 93),(R Z5256 u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6092,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u120 Z2667 120),(R Z6889 u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z471,(R Z4462 u126 126),Z471,Z471⟩,⟨Z1353,(R (R (R Z5417 u20 20) u126 126) u127 127),Z1353,Z1353⟩,⟨Z2179,(R (R Z6320 u80 80) u104 104),Z2179,Z2179⟩,⟨(R Z3051 u127 127),(R Z7111 u88 88),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z575,(R Z4919 u126 126),Z575,Z575⟩,⟨(R u93 Z1492 93),(R Z5616 u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2294 u124 124),(R Z6538 u104 104),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3465,Z7357,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3799,Z7618,(R u65 Z62 65)⟩,⟨Z883,Z5117,Z883,Z883⟩,⟨(R Z1788 u39 39),Z5978,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2521 113),(R Z6788 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z292,Z4207,(R Z7801 u104 104),Z292⟩,⟨Z1139,(R Z5305 u126 126),Z1139,Z1139⟩,⟨Z1969,Z6148,Z1969,Z1969⟩,⟨(R u120 Z2772 120),(R Z6941 u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z501,Z4520,Z501,Z501⟩,⟨Z1394,(R Z5471 u126 126),Z1394,Z1394⟩,⟨Z2212,Z6378,Z2212,Z2212⟩,⟨(R u60 Z3068 60),Z7183,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z595,(R Z4965 u127 127),Z595,Z595⟩,⟨(R u29 Z1510 29),Z5663,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2321 109),Z6580,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3545,(R (R (R Z7426 u80 80) u88 88) u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3879,(R (R Z7662 u88 88) u104 104),(R u1 Z100 1)⟩,⟨Z936,(R Z5147 u127 127),Z936,Z936⟩,⟨Z1824,Z6010,Z1824,Z1824⟩,⟨(R u113 Z2553 113),Z6829,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4288 u20 20),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1192,(R Z5342 u20 20),Z1192,Z1192⟩,⟨(R (R u103 Z2027 103) u104 104),Z6214,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R Z6984 u104 104),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z536,(R Z4584 u126 126),Z536,Z536⟩,⟨(R u60 Z1420 60),Z5523,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2240,Z6440,Z2240,Z2240⟩,⟨(R u64 (R u60 Z3271 60) 64),Z7248,(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩,⟨⟨Z692,(R Z5000 u126 126),Z692,Z692⟩,⟨(R u29 Z1569 29),(R Z5716 u127 127),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2338 45),(R Z6624 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3614,(R (R Z7453 u80 80) u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z4087,(R Z7705 u104 104),(R u8 Z148 8)⟩,⟨Z1023,(R Z5186 u127 127),Z1023,Z1023⟩,⟨Z1844,(R Z6054 u88 88),Z1844,Z1844⟩,⟨(R u49 Z2591 49),Z6854,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z370 8),(R Z4362 u126 126),(R u8 Z370 8),(R u8 Z370 8)⟩,⟨(R u93 Z1293 93),(R Z5375 u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2151,Z6272,Z2151,Z2151⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z7060 u104 104),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z557,(R Z4690 u127 127),Z557,Z557⟩,⟨Z1456,(R Z5576 u127 127),Z1456,Z1456⟩,⟨(R u60 Z2261 60),(R Z6478 u88 88),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3422,(R Z7300 u80 80),Z3422,Z3422⟩⟩,⟨⟨Z747,(R Z5045 u126 126),Z747,Z747⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5772 u126 126),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6716 u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3656,(R Z7486 u80 80),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3735,(R Z7542 u104 104),(R u65 Z31 65)⟩,⟨Z790,Z5089,Z790,Z790⟩,⟨Z1750,(R Z5856 u127 127),Z1750,Z1750⟩,⟨(R u113 Z2508 113),Z6759,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z244,Z4155,Z7766,Z244⟩,⟨Z1095,Z5263,Z1095,Z1095⟩,⟨Z1924,(R Z6112 u80 80),Z1924,Z1924⟩,⟨(R u113 Z2708 113),(R Z6909 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z481,Z4474,Z481,Z481⟩,⟨Z1357,Z5434,Z1357,Z1357⟩,⟨Z2184,(R Z6332 u80 80),Z2184,Z2184⟩,⟨(R u60 Z3056 60),(R Z7120 u104 104),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z579,(R Z4935 u126 126),Z579,Z579⟩,⟨(R u93 Z1496 93),Z5632,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2304 45),Z6546,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3491,Z7385,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3818,(R Z7638 u88 88),(R u65 Z66 65)⟩,⟨Z920,(R Z5125 u126 126),Z920,Z920⟩,⟨(R u103 Z1797 103),Z5986,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2525 49),(R Z6798 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z296 u72 72),Z4231,(R Z7808 u104 104),(R Z296 u72 72)⟩,⟨(R Z1144 u88 88),(R Z5316 u20 20),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1973 u104 104),Z6172,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2785 u126 126),Z6948,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z506,Z4532,Z506,Z506⟩,⟨Z1405,(R Z5480 u127 127),Z1405,Z1405⟩,⟨Z2217,(R Z6404 u88 88),Z2217,Z2217⟩,⟨(R u60 Z3072 60),(R Z7192 u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z605,(R Z4977 u126 126),Z605,Z605⟩,⟨(R u93 Z1531 93),(R Z5671 u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2325 109),Z6592,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3569,(R (R Z7431 u80 80) u88 88),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3885,(R Z7670 u88 88),(R u1 Z104 1)⟩,⟨(R Z960 u20 20),(R Z5155 u126 126),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1828,Z6018,Z1828,Z1828⟩,⟨(R u113 Z2557 113),Z6839,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z358 8),(R (R Z4308 u20 20) u126 126),(R u8 Z358 8),(R u8 Z358 8)⟩,⟨(R Z1197 u88 88),(R (R Z5350 u20 20) u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u8 Z2045 8),Z6228,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u113 Z2921 113),Z6999,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z542,Z4601,Z542,Z542⟩,⟨(R u60 Z1429 60),(R Z5531 u127 127),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 Z2245 60),(R Z6454 u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3318,Z7259,Z3318,Z3318⟩⟩,⟨⟨Z696,(R Z5010 u126 126),Z696,Z696⟩,⟨(R u93 Z1590 93),Z5733,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2359 109),Z6648,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3633,(R (R Z7461 u80 80) u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z177,Z4102,(R Z7733 u104 104),Z177⟩,⟨Z1030,(R Z5203 u20 20),Z1030,Z1030⟩,⟨Z1852,Z6062,Z1852,Z1852⟩,⟨(R u113 Z2605 113),(R Z6860 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z375 8),Z4384,(R u8 Z375 8),(R u8 Z375 8)⟩,⟨Z1316,(R (R Z5381 u20 20) u127 127),Z1316,Z1316⟩,⟨Z2158,Z6288,Z2158,Z2158⟩,⟨Z2999,(R (R Z7070 u80 80) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z562,(R Z4704 u126 126),Z562,Z562⟩,⟨(R u29 Z1469 29),Z5588,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2270,(R Z6488 u88 88),Z2270,Z2270⟩,⟨Z3434,(R Z7308 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z5056 u126 126) u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5781 u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6723 u104 104),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3675,(R Z7502 u88 88),Z3675,Z3675⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27550 ok27550)
