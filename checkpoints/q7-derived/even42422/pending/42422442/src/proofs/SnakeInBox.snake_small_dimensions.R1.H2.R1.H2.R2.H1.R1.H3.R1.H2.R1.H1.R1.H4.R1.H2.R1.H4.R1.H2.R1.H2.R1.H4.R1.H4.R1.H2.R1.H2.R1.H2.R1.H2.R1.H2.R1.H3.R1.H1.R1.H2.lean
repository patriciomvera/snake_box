import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s23383 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139648916504606) (lf 57349) (lf 57349)) (node (lf 130304007577741) (lf 1130481580922486792) (lf 130304007577741) (lf 130304007577741)) (node (lf 990904631520952460) (lf 8560262102494514708488) (lf 990904631520952460) (lf 990904631520952460)) (lf 62129722695729)) (node (node (lf 900803497552822404) (lf 702645106767003672) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 9002839869819446395028) (lf 1130511268139532302) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798001593970114710) (lf 9076861023945032040484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2072701)) (node (node (lf 86321931657363) (lf 864776894657314844) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362575917) (lf 140754334023716) (lf 4362575917) (lf 4362575917)) (lf 1153045214564942040) (lf 3309863)) (node (node (lf 990895282651873428) (lf 100067235512366) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12027736550504451858498) (lf 1130534361507938372) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 16577781959) (lf 3408249))) (node (node (node (lf 1597587) (lf 16107462768) (lf 1597587) (lf 1597587)) (node (lf 97318524477583) (lf 972862740790706184) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436448841) (lf 6789140487533087719438) (lf 5436448841) (lf 5436448841)) (lf 141303419314353)) (node (node (lf 3020136461) (lf 810731499300306968) (lf 3020136461) (lf 3020136461)) (node (lf 101717107859607) (lf 792718756500865044) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008925627905540248) (lf 9076870037741356564528) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 141304358887615)) (node (node (lf 84023517546404981246148614) (lf 8265042150715703230492) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16980091053) (lf 1130538757541249062) (lf 16980091053) (lf 16980091053)) (lf 1892547) (lf 3408193)) (node (node (lf 4362313753) (lf 123158187999296) (lf 4362313753) (lf 4362313753)) (node (lf 48933166964745) (lf 138003205521488) (lf 48933166964745) (lf 48933166964745)) (lf 7449976939) (lf 3506559))) (node (node (node (lf 10000375941) (lf 819750800632234030) (lf 10000375941) (lf 10000375941)) (node (lf 7583703085) (lf 1130484879725854732) (lf 7583703085) (lf 7583703085)) (node (lf 14564237461) (lf 9076861015148939018260) (lf 14564237461) (lf 14564237461)) (lf 8523800663)) (node (node (lf 11745222791) (lf 123155503644696) (lf 11745222791) (lf 11745222791)) (node (lf 4362543157) (lf 828747553654112278) (lf 4362543157) (lf 4362543157)) (node (lf 2056403) (lf 9076861041537218084932) (lf 2056403) (lf 2056403)) (lf 1157563658807279808)) (node (node (lf 3825410071) (lf 1008900880973791262) (lf 3825410071) (lf 3825410071)) (node (lf 11806208975238779568176) (lf 1130533260654116912) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7852564549) (lf 3391821)) (node (node (lf 1026919682631049378) (lf 7527082324569524437036) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 128107668906183) (lf 1130538760896692312) (lf 128107668906183) (lf 128107668906183)) (lf 132507057823949) (lf 1144003925751349272))) (node (node (node (lf 4765048839) (lf 963875884313002048) (lf 4765048839) (lf 4765048839)) (node (lf 31339638464533) (lf 1044920335097200652) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151174) (lf 7305793448880598712356) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 7986815033)) (node (node (lf 663565) (lf 8855301930079440338968) (lf 663565) (lf 663565)) (node (lf 1564861) (lf 891802896575283236) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 1153056760912593012) (lf 16980353229) (lf 16980353229)) (lf 3195157)) (node (node (lf 101715094446217) (lf 963882476215304222) (lf 101715094446217) (lf 101715094446217)) (node (lf 1614019) (lf 1130534360702631992) (lf 1614019) (lf 1614019)) (lf 7986815079) (lf 3211625)) (node (node (lf 8633859947400709554314) (lf 8855337975369133785142) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1925323) (lf 140754334695542) (lf 1925323) (lf 1925323)) (lf 13503521126143666995246) (lf 1134996726765027356)))) (node (node (node (node (lf 1138821) (lf 11678277678) (lf 1138821) (lf 1138821)) (node (lf 8707655931444491223180) (lf 1130493675550572552) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13624729743) (lf 639588118269378572) (lf 13624729743) (lf 13624729743)) (lf 13577312605488510795824)) (node (node (lf 109961364447364) (lf 6641530511643681980440) (lf 109961364447364) (lf 109961364447364)) (node (lf 31339772698647) (lf 1130522263255973902) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973401625) (lf 9002839861568947552294) (lf 5973401625) (lf 5973401625)) (lf 114852565098911132447113276)) (node (node (lf 12147957909) (lf 1144000075715035164) (lf 12147957909) (lf 12147957909)) (node (lf 8389107765) (lf 882796796832153638) (lf 8389107765) (lf 8389107765)) (lf 140752589668568) (lf 3457325)) (node (node (lf 86441664369572064459407374) (lf 100067638165556) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 14430052551) (lf 140754334285892) (lf 14430052551) (lf 14430052551)) (lf 1908841) (lf 3219847))) (node (node (node (lf 1409359877) (lf 17046986878) (lf 1409359877) (lf 1409359877)) (node (lf 96218744414351) (lf 1062934733338279944) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192777) (lf 7969732108252646506510) (lf 62128917192777) (lf 62128917192777)) (lf 1153054011597586608)) (node (node (lf 95118293049477) (lf 918817891967811608) (lf 95118293049477) (lf 95118293049477)) (node (lf 135801968320663) (lf 1130511268542185492) (lf 135801968320663) (lf 135801968320663)) (node (lf 778315) (lf 1044936275599687736) (lf 778315) (lf 778315)) (lf 141304358904033)) (node (node (lf 819738705199775878) (lf 9371909845535072895004) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4228309023) (lf 1130504673351368752) (lf 4228309023) (lf 4228309023)) (lf 1925283) (lf 3195205)) (node (node (lf 532505) (lf 131954818023496) (lf 532505) (lf 532505)) (node (lf 44535120437257) (lf 138004547862608) (lf 44535120437257) (lf 44535120437257)) (lf 1941613) (lf 107212584501272))) (node (node (node (lf 13221666949) (lf 819754099167117364) (lf 13221666949) (lf 13221666949)) (node (lf 132504104607919) (lf 1130494775330652172) (lf 132504104607919) (lf 132504104607919)) (node (lf 990910679371776148) (lf 738672807629848598) (lf 990910679371776148) (lf 990910679371776148)) (lf 65428660084791)) (node (node (lf 3288457229) (lf 6641602569237720039448) (lf 3288457229) (lf 3288457229)) (node (lf 106115288719541) (lf 1130531059885998102) (lf 106115288719541) (lf 106115288719541)) (node (lf 9224371956932425629850) (lf 8560262136579375169606) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3318163)) (node (node (lf 1677893641) (lf 864790088797028382) (lf 1677893641) (lf 1677893641)) (node (lf 106115557171377) (lf 1130537658700693552) (lf 106115557171377) (lf 106115557171377)) (lf 16443580645) (lf 3178841)) (node (node (lf 10847144912193109418018) (lf 8855355984270085161004) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 119310502109321) (lf 1130534363923857512) (lf 119310502109321) (lf 119310502109321)) (lf 132507057627309) (lf 13087506460))) (node (node (node (lf 13355786375) (lf 918844286085726280) (lf 13355786375) (lf 13355786375)) (node (lf 93091568025198314593337364) (lf 1071941932861472780) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122610110881991) (lf 891802891542118436) (lf 122610110881991) (lf 122610110881991)) (lf 7852466233)) (node (node (lf 5436219401) (lf 7896107267041817853976) (lf 5436219401) (lf 5436219401)) (node (lf 1564851) (lf 90168208523300) (lf 1564851) (lf 1564851)) (lf 8523620447) (lf 3277079)) (node (node (lf 972878684850667668) (lf 1080981565829988382) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1613893) (lf 140754334187576) (lf 1613893) (lf 1613893)) (lf 7449927751) (lf 3244397)) (node (node (lf 59926672416805) (lf 9298167925027583557696) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535388872717) (lf 8559964864919107715080) (lf 44535388872717) (lf 44535388872717)) (lf 17114718443) (lf 94568939094046)))) (node (node (node (node (lf 1138823) (lf 13423108168) (lf 1138823) (lf 1138823)) (node (lf 26941189316623) (lf 1130500272620437512) (lf 26941189316623) (lf 26941189316623)) (node (lf 130856783528134) (lf 1071933684510752780) (lf 130856783528134) (lf 130856783528134)) (lf 141303419363565)) (node (node (lf 9597722763) (lf 7895909108658213191704) (lf 9597722763) (lf 9597722763)) (node (lf 34638307581975) (lf 1130533258372415502) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384969) (lf 8781478938181588418608) (lf 14564384969) (lf 14564384969)) (lf 9335178535360133824700)) (node (node (lf 6641530511650192507012) (lf 117658213859356) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953559221) (lf 137999850012710) (lf 12953559221) (lf 12953559221)) (lf 106994141370981130044981282) (lf 3359031)) (node (node (lf 6509813789) (lf 139650057355316) (lf 6509813789) (lf 6509813789)) (node (lf 44535120453701) (lf 1130531063107223622) (lf 44535120453701) (lf 44535120453701)) (lf 132506789404873) (lf 3441021))) (node (node (node (lf 4630618117) (lf 810742501865848876) (lf 4630618117) (lf 4630618117)) (node (lf 8781505959783715651750) (lf 1098963530357309448) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728659) (lf 9076536752677232869390) (lf 1728659) (lf 1728659)) (lf 16577880275)) (node (node (lf 918820095354028164) (lf 1134990677302820888) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9076626847213796245654) (lf 1044920335634071572) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810635) (lf 9003083065844430651448) (lf 1810635) (lf 1810635)) (lf 141304224686273)) (node (node (lf 963870386017198214) (lf 11677319198) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12953575607) (lf 1130512369932877872) (lf 12953575607) (lf 12953575607)) (lf 1876069) (lf 3342661)) (node (node (lf 319523) (lf 123158993305676) (lf 319523) (lf 319523)) (node (lf 57730333810761) (lf 138005219033168) (lf 57730333810761) (lf 57730333810761)) (lf 68727060930637) (lf 783715955561054232))) (node (node (node (lf 1543577607) (lf 1135006073083625524) (lf 1543577607) (lf 1543577607)) (node (lf 131954281685166) (lf 1130504670935449612) (lf 131954281685166) (lf 131954281685166)) (node (lf 1098999269854576788) (lf 9076545764274534137878) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 1144050111280234678)) (node (node (lf 5435940873) (lf 6715425574329711493144) (lf 5435940873) (lf 5435940873)) (node (lf 864792845495992472) (lf 140754333909014) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 8389369885) (lf 1108015258624950352) (lf 8389369885) (lf 8389369885)) (lf 3514795)) (node (node (lf 3825410057) (lf 900819985864507422) (lf 3825410057) (lf 3825410057)) (node (lf 869299194305118384) (lf 140754334122032) (lf 869299194305118384) (lf 869299194305118384)) (lf 15906676933) (lf 3375457)) (node (node (lf 100617059360903) (lf 8855337970971087274030) (lf 100617059360903) (lf 100617059360903)) (node (lf 972888033719779464) (lf 1071986464089030764) (lf 972888033719779464) (lf 972888033719779464)) (lf 8855504637150434525356) (lf 819744752848519196))) (node (node (node (lf 11208417415) (lf 1080987066810892384) (lf 11208417415) (lf 11208417415)) (node (lf 134702859493557) (lf 1130538755796418572) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804116164807) (lf 1044925280483409956) (lf 135804116164807) (lf 135804116164807)) (lf 1693418338057388088)) (node (node (lf 10134659219) (lf 9371864807339775852568) (lf 10134659219) (lf 10134659219)) (node (lf 1466523) (lf 1044925283906158628) (lf 1466523) (lf 1466523)) (lf 15101321431) (lf 3195173)) (node (node (lf 1269907) (lf 1135030259721961502) (lf 1269907) (lf 1269907)) (node (lf 11953940559313576148996) (lf 138001863278660) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 6912794663) (lf 3342703)) (node (node (lf 90673421184014633310388236) (lf 9298239987019668127816) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 100344827939109294114947084) (lf 8560117987306438590472) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1974385) (lf 105564055535646)))) (node (node (node (node (lf 1204363) (lf 14362632278) (lf 1204363) (lf 1204363)) (node (lf 91277957943850287122169870) (lf 891797947497889800) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130856783495310) (lf 6051207674188580175886) (lf 130856783495310) (lf 130856783495310)) (lf 141303419363505)) (node (node (lf 1946263563) (lf 9371648634557661675544) (lf 1946263563) (lf 1946263563)) (node (lf 101717107957911) (lf 140747891392526) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101272265) (lf 9076770958549554233392) (lf 15101272265) (lf 15101272265)) (lf 14093884496544365527102)) (node (node (lf 47832447000599) (lf 7527082315773431414812) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685058221) (lf 1062940781927301158) (lf 12685058221) (lf 12685058221)) (lf 1876163) (lf 3391803)) (node (node (lf 532511) (lf 117659958689846) (lf 532511) (lf 532511)) (node (lf 48933703852103) (lf 1130538759688732742) (lf 48933703852103) (lf 48933703852103)) (lf 128108541542600) (lf 3383707))) (node (node (node (lf 9463472261) (lf 1080958479508570156) (lf 9463472261) (lf 9463472261)) (node (lf 62125695688749) (lf 140747891343368) (lf 62125695688749) (lf 62125695688749)) (node (lf 14161584277) (lf 9076590795872761413646) (lf 14161584277) (lf 14161584277)) (lf 1135041812513980596)) (node (node (lf 918828892453707908) (lf 105563317338136) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 31339772813337) (lf 1130538756333289492) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827019) (lf 972885277557784644) (lf 1827019) (lf 1827019)) (lf 1157564759124345024)) (node (node (lf 13745439023113) (lf 15033171998) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325175) (lf 1130522265537675312) (lf 17114325175) (lf 17114325175)) (lf 7047258149) (lf 3293511)) (node (node (lf 1466531) (lf 139652339056726) (lf 1466531) (lf 1466531)) (node (lf 99135754527523827993837576) (lf 1062968269717995608) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 110016382146554406048989228) (lf 878307490654584856))) (node (node (node (lf 2617368583) (lf 1080963977066709046) (lf 2617368583) (lf 2617368583)) (node (lf 12282388627) (lf 1130512367516958732) (lf 12282388627) (lf 12282388627)) (node (lf 65426915254343) (lf 747687703466000420) (lf 65426915254343) (lf 65426915254343)) (lf 7986913385)) (node (node (lf 106505) (lf 8855247886883911794712) (lf 106505) (lf 106505)) (node (lf 516157) (lf 1130500274499485732) (lf 516157) (lf 516157)) (node (lf 15101304989) (lf 9076861061328427384936) (lf 15101304989) (lf 15101304989)) (lf 3260681)) (node (node (lf 101715094462613) (lf 1008911876090232862) (lf 101715094462613) (lf 101715094462613)) (node (lf 1153027620231119024) (lf 1130522266074546232) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 15369543845) (lf 3195235)) (node (node (lf 1035927981061849222) (lf 9297978767246163886132) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1044953874296242312) (lf 1130538762373087342) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 1957999) (lf 963877533110681628))) (node (node (node (lf 1122313) (lf 1135039058432458864) (lf 1122313) (lf 1122313)) (node (lf 134702322458773) (lf 747682759824424974) (lf 134702322458773) (lf 134702322458773)) (node (lf 8191327264458147414166) (lf 1107975676206120996) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2072827)) (node (node (lf 83417800140907063963435012) (lf 9371954879332323426328) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 2056347) (lf 1130534359360454692) (lf 2056347) (lf 2056347)) (lf 2089183) (lf 3326245)) (node (node (lf 6241361941) (lf 100067101294636) (lf 6241361941) (lf 6241361941)) (node (lf 13490495621) (lf 1130531062973005892) (lf 13490495621) (lf 13490495621)) (lf 15638257831) (lf 3457393)) (node (node (lf 130303739125901) (lf 9372026965513663807564) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306960629957) (lf 8560172030501967134728) (lf 130306960629957) (lf 130306960629957)) (lf 62129856913489) (lf 131952334995486))))) (node (node (node (node (node (lf 155653) (lf 139651063988254) (lf 155653) (lf 155653)) (node (lf 130303739076749) (lf 698139315229851656) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472097464460) (lf 1153049057083326472) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 62129722499121)) (node (node (lf 109960357789828) (lf 85772107743256) (lf 109960357789828) (lf 109960357789828)) (node (lf 9002857884217955877012) (lf 1130512367651176462) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777753) (lf 1153055656032239652) (lf 1777753) (lf 1777753)) (lf 14020088513050675347516)) (node (node (lf 10537312403) (lf 963856087935860764) (lf 10537312403) (lf 10537312403)) (node (lf 8389140541) (lf 792724804284579878) (lf 8389140541) (lf 8389140541)) (lf 123709958095064) (lf 3326247)) (node (node (lf 990895282651873420) (lf 109962840309806) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12027736542807803314182) (lf 1130537660042870852) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16577781927) (lf 3424633))) (node (node (node (lf 7158066364012550996100) (lf 16107724912) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403519221927) (lf 1130522262853320712) (lf 131403519221927) (lf 131403519221927)) (node (lf 62128917192781) (lf 7231862345302922264590) (lf 62128917192781) (lf 62128917192781)) (lf 1153054011731837160)) (node (node (lf 5167620109) (lf 819738698689265688) (lf 5167620109) (lf 5167620109)) (node (lf 135802102669479) (lf 1130500273425743892) (lf 135802102669479) (lf 135802102669479)) (node (lf 778333) (lf 1153055656837546032) (lf 778333) (lf 778333)) (lf 9445881521099733975230)) (node (node (lf 84023517546408279848181766) (lf 8265060165114212745244) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16980091037) (lf 140754334040102) (lf 16980091037) (lf 16980091037)) (lf 1892515) (lf 3522881)) (node (node (lf 6509797401) (lf 112163608428616) (lf 6509797401) (lf 6509797401)) (node (lf 57729259986953) (lf 127553751547984) (lf 57729259986953) (lf 57729259986953)) (lf 16040960235) (lf 3539327))) (node (node (node (lf 11074117765) (lf 1008901984982138926) (lf 11074117765) (lf 11074117765)) (node (lf 7583834161) (lf 738675560435449868) (lf 7583834161) (lf 7583834161)) (node (lf 16443449493) (lf 1153055654958497812) (lf 16443449493) (lf 16443449493)) (lf 8523800631)) (node (node (lf 95667109314694) (lf 131951596797976) (lf 95667109314694) (lf 95667109314694)) (node (lf 3825639449) (lf 137998776270870) (lf 3825639449) (lf 3825639449)) (node (lf 1728667) (lf 972886377069412422) (lf 1728667) (lf 1728667)) (lf 3162371)) (node (node (lf 5972893719) (lf 963865983540641822) (lf 5972893719) (lf 5972893719)) (node (lf 106115691389105) (lf 1071953478740197424) (lf 106115691389105) (lf 106115691389105)) (lf 7852564517) (lf 3457357)) (node (node (lf 1026915284114751620) (lf 7527091331768779194412) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502125705) (lf 140754334449752) (lf 119310502125705) (lf 119310502125705)) (lf 132507057823917) (lf 89620666892316))) (node (node (node (lf 9597689991) (lf 1008911880586788928) (lf 9597689991) (lf 9597689991)) (node (lf 64325255864357) (lf 1130531059214909452) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215151126) (lf 882795692287361060) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 7986683961)) (node (node (lf 5436219405) (lf 9298023787849274884120) (lf 5436219405) (lf 5436219405)) (node (lf 1548467) (lf 1130512369127571492) (lf 1548467) (lf 1548467)) (lf 14832738461) (lf 3277077)) (node (node (lf 119307280490633) (lf 1008918473160097822) (lf 119307280490633) (lf 119307280490633)) (node (lf 1630403) (lf 1130537659237564472) (lf 1630403) (lf 1630403)) (lf 7047274567) (lf 3309929)) (node (node (lf 1417261) (lf 8855355995265201438784) (lf 1417261) (lf 1417261)) (node (lf 1663115) (lf 630578719991365640) (lf 1663115) (lf 1663115)) (lf 16175194347) (lf 1144003926019784732)))) (node (node (node (node (lf 1204357) (lf 12080930868) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488486540) (lf 747682759421771784) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966907023) (lf 738667310071709708) (lf 14966907023) (lf 14966907023)) (lf 13577312605488242360368)) (node (node (lf 1138699) (lf 6715317487938654404632) (lf 1138699) (lf 1138699)) (node (lf 65424767508519) (lf 1044920335231418382) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973286937) (lf 891803991053746214) (lf 5973286937) (lf 5973286937)) (lf 141304224719085)) (node (node (lf 10537312389) (lf 94568469331996) (lf 10537312389) (lf 10537312389)) (node (lf 4094009373) (lf 1130511269750145062) (lf 4094009373) (lf 4094009373)) (lf 140752589652184) (lf 3457327)) (node (node (lf 2080612377) (lf 105565196386356) (lf 2080612377) (lf 2080612377)) (node (lf 15503794375) (lf 108862053679174) (lf 15503794375) (lf 15503794375)) (lf 7047258185) (lf 3375485))) (node (node (node (lf 2483101701) (lf 17047249022) (lf 2483101701) (lf 2483101701)) (node (lf 131404458746023) (lf 1130533257969762312) (lf 131404458746023) (lf 131404458746023)) (node (lf 7583965257) (lf 8560027918612425900046) (lf 7583965257) (lf 7583965257)) (lf 1990771)) (node (node (lf 112711552835717) (lf 963853888912605208) (lf 112711552835717) (lf 112711552835717)) (node (lf 7010591510958326464662) (lf 891797948303196180) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608356753915930) (lf 140749837041720) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 141304358904001)) (node (node (lf 963853893275631750) (lf 9298167905236374257692) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8523341879) (lf 882802294390292528) (lf 8523341879) (lf 8523341879)) (lf 1990851) (lf 3227973)) (node (node (lf 794649) (lf 138551887888456) (lf 794649) (lf 794649)) (node (lf 57730333745221) (lf 130852286480464) (lf 57730333745221) (lf 57730333745221)) (lf 68727060930667) (lf 10939990040))) (node (node (node (lf 13221798021) (lf 918833290969448500) (lf 13221798021) (lf 13221798021)) (node (lf 132504104607917) (lf 792718755963994124) (lf 132504104607917) (lf 132504104607917)) (node (lf 1098999269854691476) (lf 7969732112650693017622) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 69826975031351)) (node (node (lf 5435940877) (lf 7084324427007554584600) (lf 5435940877) (lf 5435940877)) (node (lf 106115288719513) (lf 1130533258909286422) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510321741) (lf 9076861042636729712710) (lf 6510321741) (lf 6510321741)) (lf 3350935)) (node (node (lf 5972893717) (lf 963869282075574302) (lf 5972893717) (lf 5972893717)) (node (lf 141300197728441) (lf 1107982275759226928) (lf 141300197728441) (lf 141300197728441)) (lf 15638241477) (lf 3277145)) (node (node (lf 10847144907794593103878) (lf 9371864818334892130348) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128106595131529) (lf 1130537662458789992) (lf 128106595131529) (lf 128106595131529)) (lf 139104127393965) (lf 774708756574732316))) (node (node (node (lf 10134610055) (lf 1080976073842098252) (lf 10134610055) (lf 10134610055)) (node (lf 101716973740181) (lf 1130534357749841932) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415303) (lf 7969885242734605287460) (lf 135804250415303) (lf 135804250415303)) (lf 7047159865)) (node (node (lf 663601) (lf 7896125281440327368728) (lf 663601) (lf 663601)) (node (lf 1564843) (lf 137999715794980) (lf 1564843) (lf 1564843)) (lf 6510338079) (lf 3490077)) (node (node (lf 237595) (lf 1135024762163740702) (lf 237595) (lf 237595)) (node (lf 11953940561512800755778) (lf 891820488761327684) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 7449927719) (lf 3309933)) (node (node (lf 59926672416781) (lf 9371954901322555981888) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928820162573) (lf 738665111048454152) (lf 59928820162573) (lf 59928820162573)) (lf 16040911023) (lf 107213926793246)))) (node (node (node (node (lf 1204359) (lf 13423370312) (lf 1204359) (lf 1204359)) (node (lf 61026184060967) (lf 1130504670667014152) (lf 61026184060967) (lf 61026184060967)) (node (lf 122059348295822) (lf 140746884251660) (lf 122059348295822) (lf 122059348295822)) (lf 132507192107185)) (node (node (lf 13624254603) (lf 8264843990133075312664) (lf 13624254603) (lf 13624254603)) (node (lf 65424633159703) (lf 1071941932995690510) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384921) (lf 9002839867066505691184) (lf 14564384921) (lf 14564384921)) (lf 2089087)) (node (node (lf 1237015) (lf 123155772080156) (lf 1237015) (lf 1237015)) (node (lf 12953559213) (lf 1130522264866586662) (lf 12953559213) (lf 12953559213)) (lf 1892581) (lf 3408183)) (node (node (lf 253977) (lf 105565330604086) (lf 253977) (lf 253977)) (node (lf 48933166964805) (lf 1130533262130511942) (lf 48933166964805) (lf 48933166964805)) (lf 1080992019110461640) (lf 3473789))) (node (node (node (lf 2483200005) (lf 864785697394393132) (lf 2483200005) (lf 2483200005)) (node (lf 8781505959783715651726) (lf 1130537656016338952) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14564352197) (lf 1153011674090078222) (lf 14564352197) (lf 14564352197)) (lf 2007157)) (node (node (lf 918828891447050372) (lf 1143997876691779608) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9076653869361651826838) (lf 1130531059751780372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056413) (lf 891820483728162884) (lf 2056413) (lf 2056413)) (lf 141304224555201)) (node (node (lf 963870385950048390) (lf 12885426206) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953575599) (lf 96767425773616) (lf 12953575599) (lf 12953575599)) (lf 7315726437) (lf 3162439)) (node (node (lf 1351843) (lf 131955086458956) (lf 1351843) (lf 1351843)) (node (lf 48933703852041) (lf 17181139024) (lf 48933703852041) (lf 48933703852041)) (lf 68727060930605) (lf 810737553325326360))) (node (node (node (lf 2617319431) (lf 1144013272338382900) (lf 2617319431) (lf 2617319431)) (node (lf 131954281685164) (lf 882790748511567884) (lf 131954281685164) (lf 131954281685164)) (node (lf 1761367) (lf 9076590800270807924758) (lf 1761367) (lf 1761367)) (lf 1112522164304265398)) (node (node (lf 401423) (lf 7084360455804573614104) (lf 401423) (lf 401423)) (node (lf 101717040857240) (lf 747687708499165220) (lf 101717040857240) (lf 101717040857240)) (node (lf 1843421) (lf 140753863868496) (lf 1843421) (lf 1843421)) (lf 3547567)) (node (node (lf 5972893705) (lf 1008906378532012062) (lf 5972893705) (lf 5972893705)) (node (lf 9445602264933595545776) (lf 1130511270958104632) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 15906676901) (lf 3408225)) (node (node (lf 127005875298439) (lf 8855355985369596788782) (lf 127005875298439) (lf 127005875298439)) (node (lf 1044945627757707400) (lf 1130534364192292972) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 9298240007368015970476) (lf 864780749122306076))) (node (node (node (lf 13355901063) (lf 1080987068958376032) (lf 13355901063) (lf 13355901063)) (node (lf 101716973625493) (lf 140747891376140) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653068487) (lf 1062939679261327396) (lf 135804653068487) (lf 135804653068487)) (lf 1693417238545760312)) (node (node (lf 7748434236364146507923) (lf 8265105198911463276568) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2056371) (lf 1130531060825522212) (lf 2056371) (lf 2056371)) (lf 1843423) (lf 3227941)) (node (node (lf 1269899) (lf 1144037459110920222) (lf 1269899) (lf 1269899)) (node (lf 11953940561512599404548) (lf 972885282054144068) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 16040927463) (lf 3375473)) (node (node (lf 90673421238059478307651596) (lf 8855401037858544992332) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939109294114897932) (lf 9076626821371245559816) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 62129856946281) (lf 107215269134366)))) (node (node (node (node (lf 1335435) (lf 14362894422) (lf 1335435) (lf 1335435)) (node (lf 97318524510375) (lf 1130512367248523272) (lf 97318524510375) (lf 97318524510375)) (node (lf 1071978770662473870) (lf 6493929531958414721038) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 141303419347177)) (node (node (lf 3020005387) (lf 10200793112) (lf 3020005387) (lf 3020005387)) (node (lf 135802102669491) (lf 140754333843470) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101272217) (lf 9003074054247129382960) (lf 15101272217) (lf 15101272217)) (lf 115457101795695841518534718)) (node (node (lf 47832447049751) (lf 8264952078723155656732) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058205) (lf 1130533259983028262) (lf 12685058205) (lf 12685058205)) (lf 1876131) (lf 3506491)) (node (node (lf 794655) (lf 131953610063926) (lf 794655) (lf 794655)) (node (lf 57729796874311) (lf 140750777180230) (lf 57729796874311) (lf 57729796874311)) (lf 131957033582792) (lf 3408255))) (node (node (node (lf 10000343173) (lf 1135001675037114412) (lf 10000343173) (lf 10000343173)) (node (lf 7583703087) (lf 140754333794312) (lf 7583703087) (lf 7583703087)) (node (lf 16443482329) (lf 1044913185855504398) (lf 16443482329) (lf 16443482329)) (lf 2023543)) (node (node (lf 1171471) (lf 109961363914776) (lf 1171471) (lf 1171471)) (node (lf 3825655861) (lf 140754333892628) (lf 3825655861) (lf 3825655861)) (node (lf 2056415) (lf 1044942872669454404) (lf 2056415) (lf 2056415)) (lf 1157564759124213952)) (node (node (lf 31337759301653) (lf 16107044894) (lf 31337759301653) (lf 31337759301653)) (node (lf 17114325167) (lf 1044931880975925296) (lf 17114325167) (lf 17114325167)) (lf 7852630117) (lf 3342663)) (node (node (lf 10773348923200854310916) (lf 131956428636256) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 119310502125765) (lf 1130533263338471512) (lf 119310502125765) (lf 119310502125765)) (lf 132507057873101) (lf 918841536568459288))) (node (node (node (lf 4764852231) (lf 1135007172595253302) (lf 4764852231) (lf 4764852231)) (node (lf 8929043885775664726162) (lf 85221547048972) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48934106488855) (lf 792723699739787300) (lf 48934106488855) (lf 48934106488855)) (lf 7986913369)) (node (node (lf 3288440841) (lf 7527136356769936703512) (lf 3288440841) (lf 3288440841)) (node (lf 499755) (lf 1130504672546062372) (lf 499755) (lf 499755)) (node (lf 1810637) (lf 9076870070726705397868) (lf 1810637) (lf 1810637)) (lf 3293449)) (node (node (lf 101715094462601) (lf 1080969471201902622) (lf 101715094462601) (lf 101715094462601)) (node (lf 1153027620096901296) (lf 1044936279022436408) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 9003074085041038983332) (lf 3309923)) (node (node (lf 8486322024707295297670) (lf 9371765743541136310324) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 140754334629998) (lf 1663051) (lf 1663051)) (lf 62129856929839) (lf 1008895937198424092))) (node (node (node (lf 4899151881) (lf 1144046257687216240) (lf 4899151881) (lf 4899151881)) (node (lf 6936804533563976614036) (lf 792718756098211854) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571222) (lf 140748494864420) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2089211)) (node (node (lf 10182728842672787832836) (lf 9298239960631389061144) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9224227824150015983770) (lf 1098968479434702884) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 6510288977) (lf 3162407)) (node (node (lf 85837127663780156267462668) (lf 109962706092076) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13758931077) (lf 1062957274601717828) (lf 13758931077) (lf 13758931077)) (lf 16577847527) (lf 3482023)) (node (node (lf 97318390243469) (lf 698134917183275016) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793800333) (lf 891787498379329544) (lf 121509793800333) (lf 121509793800333)) (lf 62129856913457) (lf 131954482479134))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 11544059948) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6936768500368374268044) (lf 698140414741495816) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854107422429315212) (lf 9076861008551869251592) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 62129454063665)) (node (node (lf 900803497552822404) (lf 6346382606463792283672) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 9002857885867424645268) (lf 85221681266702) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973401673) (lf 6789194543922755797030) (lf 5973401673) (lf 5973401673)) (lf 14020088513050675216444)) (node (node (lf 99516339658901) (lf 1008892084880654364) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094074925) (lf 1130500274633703462) (lf 4094074925) (lf 4094074925)) (lf 1153045214564942040) (lf 3391789)) (node (node (lf 8117414155484147122316) (lf 112161863598126) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217821732469624815622) (lf 1130538759554515012) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15503777959) (lf 3449251))) (node (node (node (lf 1089541) (lf 16912769148) (lf 1089541) (lf 1089541)) (node (lf 105015240155279) (lf 1044920334828765192) (lf 105015240155279) (lf 105015240155279)) (node (lf 6510223437) (lf 7305649321597894688782) (lf 6510223437) (lf 6510223437)) (lf 1085498367919587504)) (node (node (lf 5167751181) (lf 864774695634059288) (lf 5167751181) (lf 5167751181)) (node (lf 135802102669463) (lf 1130504671472320532) (lf 135802102669463) (lf 135802102669463)) (node (lf 761939) (lf 882806687403638840) (lf 761939) (lf 761939)) (lf 9445881521099197104318)) (node (node (lf 118209782161559) (lf 8855355975473992138780) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564735) (lf 828759098861748272) (lf 1564735) (lf 1564735)) (lf 1990891) (lf 3547567)) (node (node (lf 532509) (lf 117661166649416) (lf 532509) (lf 532509)) (node (lf 48933703852101) (lf 138004279394384) (lf 48933703852101) (lf 48933703852101)) (lf 15906726091) (lf 878287699444989976))) (node (node (node (lf 13221601413) (lf 1135002774548742190) (lf 13221601413) (lf 13221601413)) (node (lf 106114751783085) (lf 1130493675819008012) (lf 106114751783085) (lf 106114751783085)) (node (lf 16443285653) (lf 6125057705276382412822) (lf 16443285653) (lf 16443285653)) (lf 7986667575)) (node (node (lf 1006739465) (lf 138548666662936) (lf 1006739465) (lf 1006739465)) (node (lf 4362543129) (lf 1130522263792844822) (lf 4362543129) (lf 4362543129)) (node (lf 2056395) (lf 1044943972181082182) (lf 2056395) (lf 2056395)) (lf 3187075)) (node (node (lf 31337759301641) (lf 1008901980485435422) (lf 31337759301641) (lf 31337759301641)) (node (lf 141300197744825) (lf 1130534360165761072) (lf 141300197744825) (lf 141300197744825)) (lf 6778560549) (lf 3359063)) (node (node (lf 1026919682161262724) (lf 8265006130714777223212) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128106595147913) (lf 1062977065811017832) (lf 128106595147913) (lf 128106595147913)) (lf 139104396091597) (lf 107212852936732))) (node (node (node (lf 10134560903) (lf 1080969474624847936) (lf 10134560903) (lf 10134560903)) (node (lf 64325255864341) (lf 1062934733606715404) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215052822) (lf 7969876235535350530084) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 7852597337)) (node (node (lf 401417) (lf 9371810764144247308312) (lf 401417) (lf 401417)) (node (lf 1548443) (lf 90165322481691) (lf 1548443) (lf 1548443)) (lf 16980353181) (lf 3293461)) (node (node (lf 119309428007061) (lf 1080976068271767582) (lf 119309428007061) (lf 119309428007061)) (node (lf 1663171) (lf 1107986671322202139) (lf 1663171) (lf 1663171)) (lf 7047274535) (lf 3342697)) (node (node (lf 26941055131685) (lf 8265105220901695832128) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 7969633025762309292040) (lf 1679437) (lf 1679437)) (lf 16175194343) (lf 1335326)))) (node (node (node (node (lf 1335429) (lf 12215148598) (lf 1335429) (lf 1335429)) (node (lf 8707709974640019669132) (lf 1130494775062216712) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040648847) (lf 747674509326467084) (lf 16040648847) (lf 16040648847)) (lf 13577312604388730732592)) (node (node (lf 2885804043) (lf 7084252369413516525592) (lf 2885804043) (lf 2885804043)) (node (lf 65424767508503) (lf 1130531059349127182) (lf 65424767508503) (lf 65424767508503)) (node (lf 12691792317210438467608) (lf 140748629082150) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 9445872513900345000124)) (node (node (lf 12147990677) (lf 95667980976156) (lf 12147990677) (lf 12147990677)) (node (lf 8389107757) (lf 1130512369261789222) (lf 8389107757) (lf 8389107757)) (lf 843877) (lf 3391797)) (node (node (lf 253981) (lf 109963242962996) (lf 253981) (lf 253981)) (node (lf 8486466154191170060422) (lf 138001997496390) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7584161865) (lf 3391869))) (node (node (node (lf 4630585349) (lf 783720904101576748) (lf 4630585349) (lf 4630585349)) (node (lf 131403384938639) (lf 1071941932593037320) (lf 131403384938639) (lf 131403384938639)) (node (lf 7584096337) (lf 8707601871202370748430) (lf 7584096337) (lf 7584096337)) (lf 7986913395)) (node (node (lf 112711552966797) (lf 1008889885857398808) (lf 112711552966797) (lf 112711552966797)) (node (lf 9076653869361651925158) (lf 85222083919892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827037) (lf 9003074058645175894072) (lf 1827037) (lf 1827037)) (lf 141304358772929)) (node (node (lf 963870386017198226) (lf 9371954881531346681884) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8523341871) (lf 1130511270421233712) (lf 8523341871) (lf 8523341871)) (lf 1990819) (lf 3260741)) (node (node (lf 794689) (lf 139651399532616) (lf 794689) (lf 794689)) (node (lf 48933166948361) (lf 138004682096720) (lf 48933166948361) (lf 48933166948361)) (lf 62129722712141) (lf 13087473688))) (node (node (node (lf 1105927) (lf 1008905283517022260) (lf 1105927) (lf 1105927)) (node (lf 105564995961004) (lf 1130500272888872972) (lf 105564995961004) (lf 105564995961004)) (node (lf 1098997070428668052) (lf 8560027923010472411158) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 1144050111280365782)) (node (node (lf 122889) (lf 9297933715856727310360) (lf 122889) (lf 122889)) (node (lf 106115288703129) (lf 1130534358420930582) (lf 106115288703129) (lf 106115288703129)) (node (lf 8389402717) (lf 1044953867785797712) (lf 8389402717) (lf 8389402717)) (lf 3449251)) (node (node (lf 31337759285257) (lf 1008905279020367902) (lf 31337759285257) (lf 31337759285257)) (node (lf 141300197728433) (lf 1130538758212337712) (lf 141300197728433) (lf 141300197728433)) (lf 15638241445) (lf 3490139)) (node (node (lf 10847144912192639614982) (lf 8855446056262632734764) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128107668906121) (lf 1130538761970434152) (lf 128107668906121) (lf 128107668906121)) (lf 9298240007368016167116) (lf 783715955829489692))) (node (node (node (lf 11208351879) (lf 1135019269370642508) (lf 11208351879) (lf 11208351879)) (node (lf 134702591025331) (lf 1098963530625744908) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311441649815) (lf 8560181053094384680996) (lf 119311441649815) (lf 119311441649815)) (lf 1693418338862825560)) (node (node (lf 1204243) (lf 8855355973274968883224) (lf 1204243) (lf 1204243)) (node (lf 1564827) (lf 972867689868099620) (lf 1564827) (lf 1564827)) (lf 8523604055) (lf 3490079)) (node (node (lf 253979) (lf 1144031961552699422) (lf 253979) (lf 253979)) (node (lf 11953832472922519257092) (lf 1130512371275055172) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 7986798663) (lf 3285391)) (node (node (lf 59926403915789) (lf 8855355999663247949896) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 7231952413996934955016) (lf 59928551661581) (lf 59928551661581)) (lf 17114718383) (lf 98966985670686)))) (node (node (node (node (lf 1335431) (lf 13690830883) (lf 1335431) (lf 1335431)) (node (lf 61026184060943) (lf 882790748243132424) (lf 61026184060943) (lf 61026184060943)) (node (lf 130855441318030) (lf 9076861010750892507148) (lf 130855441318030) (lf 130855441318030)) (lf 141303419363561)) (node (node (lf 11476787339) (lf 8855139800492854706200) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407855638) (lf 1130534357884059662) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622509769) (lf 9076626843361478115376) (lf 123709622509769) (lf 123709622509769)) (lf 14093884496544902529118)) (node (node (lf 30238650343447) (lf 131951865233436) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953559197) (lf 1044926383417786406) (lf 12953559197) (lf 12953559197)) (lf 1925349) (lf 3178809)) (node (node (lf 4362330137) (lf 109963377180726) (lf 4362330137) (lf 4362330137)) (node (lf 57729259987013) (lf 1130534361642156102) (lf 57729259987013) (lf 57729259987013)) (lf 131957033582820) (lf 3506557))) (node (node (node (lf 4630683653) (lf 918828892922937388) (lf 4630683653) (lf 4630683653)) (node (lf 1450033) (lf 1107970729612066824) (lf 1450033) (lf 1450033)) (node (lf 16443449555) (lf 6494001589552452780046) (lf 16443449555) (lf 16443449555)) (lf 8389566517)) (node (node (lf 918828892453707914) (lf 98966247473176) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 9076653868811560468630) (lf 1130533258775068692) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810587) (lf 7969885260326791331908) (lf 1810587) (lf 1810587)) (lf 141303419248833)) (node (node (lf 1253401) (lf 13422362654) (lf 1253401) (lf 1253401)) (node (lf 17114341567) (lf 138000521101360) (lf 17114341567) (lf 17114341567)) (lf 7852597349) (lf 3211591)) (node (node (lf 1368227) (lf 138552156323916) (lf 1368227) (lf 1368227)) (node (lf 57729796874249) (lf 17181925456) (lf 57729796874249) (lf 57729796874249)) (lf 62129722466349) (lf 819744752580083736))) (node (node (node (lf 4764803079) (lf 900819991971561526) (lf 4764803079) (lf 4764803079)) (node (lf 3691421747) (lf 1130511268005314572) (lf 3691421747) (lf 3691421747)) (node (lf 48934106587159) (lf 140747555340310) (lf 48934106587159) (lf 48934106587159)) (lf 1144050110474928310)) (node (node (lf 663567) (lf 7379508360984463310872) (lf 663567) (lf 663567)) (node (lf 105565532897432) (lf 1130494776941264932) (lf 105565532897432) (lf 105565532897432)) (node (lf 15101305037) (lf 140753998102608) (lf 15101305037) (lf 15101305037)) (lf 3178761)) (node (node (lf 48932092846089) (lf 1144014369366392862) (lf 48932092846089) (lf 48932092846089)) (node (lf 1153027620231151800) (lf 1130512370469748792) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16443547845) (lf 3514795)) (node (node (lf 819750800901554310) (lf 8264961099116549947444) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8560262138234951729288) (lf 1130537662727225452) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 9298226494919463764140) (lf 878307490923020316))) (node (node (node (lf 13356032135) (lf 1135030262339436640) (lf 13356032135) (lf 13356032135)) (node (lf 134702591025317) (lf 140754333827084) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116066455) (lf 1071946878650286116) (lf 135804116066455) (lf 135804116066455)) (lf 1024123)) (node (node (lf 1220629) (lf 9298122867041077215256) (lf 1220629) (lf 1220629)) (node (lf 1400987) (lf 1062939682415673380) (lf 1400987) (lf 1400987)) (lf 17114603743) (lf 3260709)) (node (node (lf 1946329101) (lf 95669054717996) (lf 1946329101) (lf 1946329101)) (node (lf 125907840344261) (lf 1130522266879852612) (lf 125907840344261) (lf 125907840344261)) (lf 16577798375) (lf 3408241)) (node (node (lf 90673421238059478307602444) (lf 8855446073854818779212) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130305886871749) (lf 7305793433487435923464) (lf 130305886871749) (lf 130305886871749)) (lf 62129856946257) (lf 112163272884254)))) (node (node (node (node (lf 1597579) (lf 15033720928) (lf 1597579) (lf 1597579)) (node (lf 97318524510351) (lf 85221278613512) (lf 97318524510351) (lf 97318524510351)) (node (lf 53331750395977) (lf 6125057700878335901710) (lf 53331750395977) (lf 53331750395977)) (lf 132507057856689)) (node (node (lf 42333143932939) (lf 774702701744472088) (lf 42333143932939) (lf 42333143932939)) (node (lf 105015777091735) (lf 738675560972320788) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564270233) (lf 9076861030542101807152) (lf 14564270233) (lf 14564270233)) (lf 141304358953199)) (node (node (lf 84022336846697872777953286) (lf 7896071240443822080028) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16980091061) (lf 1130534359494672422) (lf 16980091061) (lf 16980091061)) (lf 1925351) (lf 3522875)) (node (node (lf 6510092319) (lf 139650191573046) (lf 6510092319) (lf 6510092319)) (node (lf 44535120453641) (lf 140754334302278) (lf 44535120453641) (lf 44535120453641)) (lf 131957033566408) (lf 3441023))) (node (node (node (lf 11074084997) (lf 1144021519279570988) (lf 11074084997) (lf 11074084997)) (node (lf 4362477613) (lf 698136016963354636) (lf 4362477613) (lf 4362477613)) (node (lf 14832836757) (lf 9076861011850404134926) (lf 14832836757) (lf 14832836757)) (lf 8523800691)) (node (node (lf 3154370575) (lf 112160387203096) (lf 3154370575) (lf 3154370575)) (node (lf 4362543159) (lf 1130493676490096662) (lf 4362543159) (lf 4362543159)) (node (lf 1826971) (lf 140750642348100) (lf 1826971) (lf 1826971)) (lf 9482770506746634698944)) (node (node (lf 48929945346069) (lf 16912449566) (lf 48929945346069) (lf 48929945346069)) (node (lf 1581121) (lf 1130531061630828592) (lf 1581121) (lf 1581121)) (lf 7315693637) (lf 3375433)) (node (node (lf 10773348927598900822020) (lf 139654083887216) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 128106595147973) (lf 1130534362850115672) (lf 128106595147973) (lf 128106595147973)) (lf 132507057873069) (lf 1080953530968047640))) (node (node (node (lf 2617434119) (lf 1144014371850010678) (lf 2617434119) (lf 2617434119)) (node (lf 1482805) (lf 137998105182220) (lf 1482805) (lf 1482805)) (node (lf 65426915254295) (lf 828752496758816804) (lf 65426915254295) (lf 65426915254295)) (lf 7986913337)) (node (node (lf 5435924489) (lf 7896071238244798824472) (lf 5435924489) (lf 5435924489)) (node (lf 516139) (lf 882795697320525860) (lf 516139) (lf 516139)) (node (lf 2072797) (lf 1153056760375722092) (lf 2072797) (lf 2072797)) (lf 3326217)) (node (node (lf 119307280507017) (lf 1144019866924613662) (lf 119307280507017) (lf 119307280507017)) (node (lf 565315) (lf 1130531062167699512) (lf 565315) (lf 565315)) (lf 1892455) (lf 3342691)) (node (node (lf 3154485291) (lf 8265042163909842763828) (lf 3154485291) (lf 3154485291)) (node (lf 1679563) (lf 1130538762775740532) (lf 1679563) (lf 1679563)) (lf 69826572574767) (lf 1080953531236483100))) (node (node (node (lf 9740205143286557491204) (lf 1144052854756982908) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 9002857885867424759972) (lf 1130504671069667342) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076770979996205891734) (lf 8560262117887677497380) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2056435)) (node (node (lf 10182836929063844724740) (lf 9372026936926361485336) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1548349) (lf 1130537657895387172) (lf 1548349) (lf 1548349)) (lf 12986944728738600517712) (lf 3211559)) (node (node (lf 103914386137229) (lf 112161729380396) (lf 103914386137229) (lf 103914386137229)) (node (lf 8412634141899923931268) (lf 1130533261996294212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040911047) (lf 3252619)) (node (node (lf 130304007577765) (lf 1130480481410842632) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886822541) (lf 8560181037701221892104) (lf 130305886822541) (lf 130305886822541)) (lf 62129856716849) (lf 138549404860446))))) (node (node (node (node (node (lf 1106053) (lf 13087637548) (lf 1106053) (lf 1106053)) (node (lf 8707709976289488486564) (lf 738675560167014408) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062970472097415308) (lf 6051171644292049518604) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 13577312605488510992464)) (node (node (lf 109961364447366) (lf 6420169582758764707864) (lf 109961364447366) (lf 109961364447366)) (node (lf 1499191) (lf 137998239399950) (lf 1499191) (lf 1499191)) (node (lf 48934106505241) (lf 9076590809066900946982) (lf 48934106505241) (lf 48934106505241)) (lf 14020088513050138345532)) (node (node (lf 10537345173) (lf 1080949679992324124) (lf 10537345173) (lf 10537345173)) (node (lf 4094074909) (lf 1130504672680280102) (lf 4094074909) (lf 4094074909)) (lf 140752589668572) (lf 3440941)) (node (node (lf 2080563215) (lf 131953073193006) (lf 2080563215) (lf 2080563215)) (node (lf 12027736550504384708614) (lf 140750642962500) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 9076870068535266164902) (lf 3187075))) (node (node (node (lf 872488965) (lf 16913031292) (lf 872488965) (lf 872488965)) (node (lf 131403519221903) (lf 1130531058946473992) (lf 131403519221903) (lf 131403519221903)) (node (lf 7583965261) (lf 738668409583337486) (lf 7583965261) (lf 7583965261)) (lf 1153054011731837104)) (node (node (lf 95118293049483) (lf 900803493189894168) (lf 95118293049483) (lf 95118293049483)) (node (lf 135802505322663) (lf 882790749048438804) (lf 135802505322663) (lf 135802505322663)) (node (lf 761931) (lf 8560172056890246201400) (lf 761931) (lf 761931)) (lf 141304359002337)) (node (node (lf 118209782145159) (lf 8265105201110486532124) (lf 118209782145159) (lf 118209782145159)) (node (lf 8523358271) (lf 828759096714264624) (lf 8523358271) (lf 8523358271)) (lf 1925315) (lf 3178821)) (node (node (lf 794653) (lf 123158724870216) (lf 794653) (lf 794653)) (node (lf 57729796874309) (lf 129752774836304) (lf 57729796874309) (lf 57729796874309)) (lf 9224444023324234301610) (lf 89620398456856))) (node (node (node (lf 11074183301) (lf 1144009973803499566) (lf 11074183301) (lf 11074183301)) (node (lf 132503030849709) (lf 747682759690207244) (lf 132503030849709) (lf 132503030849709)) (node (lf 1098999269854691524) (lf 6789140491931134230550) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 69826975260727)) (node (node (lf 122893) (lf 139648178307096) (lf 122893) (lf 122893)) (node (lf 11511056563710617616408) (lf 1044920335768289302) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1663131) (lf 140750776565830) (lf 1663131) (lf 1663131)) (lf 3195139)) (node (node (lf 48929945346057) (lf 819754091852234782) (lf 48929945346057) (lf 48929945346057)) (node (lf 141300197744817) (lf 1098975076504469552) (lf 141300197744817) (lf 141300197744817)) (lf 15906709733) (lf 3424599)) (node (node (lf 1368103) (lf 7527172396562072010796) (lf 1368103) (lf 1368103)) (node (lf 128107668906181) (lf 1130533264412213352) (lf 128107668906181) (lf 128107668906181)) (lf 139104396091565) (lf 10940022812))) (node (node (node (lf 11208302727) (lf 1144019869408149568) (lf 11208302727) (lf 11208302727)) (node (lf 64324987297813) (lf 1130533258238197772) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441748167) (lf 8560172045895129923620) (lf 119311441748167) (lf 119311441748167)) (lf 7852597305)) (node (node (lf 663561) (lf 7527172385566955733016) (lf 663561) (lf 663561)) (node (lf 2056381) (lf 90170356006948) (lf 2056381) (lf 2056381)) (lf 1826911) (lf 3162391)) (node (node (lf 119309428007049) (lf 1008923970718318622) (lf 119309428007049) (lf 119309428007049)) (node (lf 1728707) (lf 1130538758749208632) (lf 1728707) (lf 1728707)) (lf 7986864231) (lf 3195245)) (node (node (lf 26941055082509) (lf 8855446067257749012544) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162629) (lf 8559928836122088685576) (lf 59928820162629) (lf 59928820162629)) (lf 16175194287) (lf 1597470)))) (node (node (node (node (lf 1597573) (lf 13087801408) (lf 1597573) (lf 1597573)) (node (lf 1433647) (lf 792718755695558664) (lf 1433647) (lf 1433647)) (node (lf 16040845455) (lf 1062926485121794060) (lf 16040845455) (lf 16040845455)) (lf 132507192107241)) (node (node (lf 5033287691) (lf 7526974227183351070744) (lf 5033287691) (lf 5033287691)) (node (lf 30239992635415) (lf 1062934733740933134) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101272279) (lf 9076861025044543668262) (lf 15101272279) (lf 15101272279)) (lf 9445872513899808129212)) (node (node (lf 12147925125) (lf 112160655638556) (lf 12147925125) (lf 12147925125)) (node (lf 8389107741) (lf 91269867634726) (lf 8389107741) (lf 8389107741)) (lf 876645) (lf 3424565)) (node (node (lf 4362330141) (lf 117659824472116) (lf 4362330141) (lf 4362330141)) (node (lf 1646665) (lf 1044943975603830854) (lf 1646665) (lf 1646665)) (lf 13282160193960349040712) (lf 3416479))) (node (node (node (lf 2483134469) (lf 878297596391964716) (lf 2483134469) (lf 2483134469)) (node (lf 7010555477762724118670) (lf 1130534357481406472) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1761491) (lf 9002749776382260445198) (lf 1761491) (lf 1761491)) (lf 16577896691)) (node (node (lf 774704907278172292) (lf 1080947480969068568) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9076653869361651925142) (lf 137998642053140) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810643) (lf 9076861034940148318264) (lf 1810643) (lf 1810643)) (lf 141304224686305)) (node (node (lf 7896026202252887867526) (lf 11543085086) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8523341855) (lf 891809493645049904) (lf 8523341855) (lf 8523341855)) (lf 8929278100447367282850) (lf 3293509)) (node (node (lf 303139) (lf 117661435084876) (lf 303139) (lf 303139)) (node (lf 57729259970569) (lf 138005084799056) (lf 57729259970569) (lf 57729259970569)) (lf 68726792478797) (lf 774708756306296856))) (node (node (node (lf 1006706695) (lf 1080962877555081268) (lf 1006706695) (lf 1006706695)) (node (lf 131953275027628) (lf 828747552983023628) (lf 131953275027628) (lf 131953275027628)) (node (lf 1098999269451923604) (lf 9076536757075279380502) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 1144050111280365750)) (node (node (lf 3288457225) (lf 6641611576436974796824) (lf 3288457225) (lf 3288457225)) (node (lf 105565532897460) (lf 1130538756467507222) (lf 105565532897460) (lf 105565532897460)) (node (lf 8389369933) (lf 140753058463824) (lf 8389369933) (lf 8389369933)) (lf 3482023)) (node (node (lf 48929945329673) (lf 1080962874132037662) (lf 48929945329673) (lf 48929945329673)) (node (lf 141300197695665) (lf 140749300785200) (lf 141300197695665) (lf 141300197695665)) (lf 16443613413) (lf 3318163)) (node (node (lf 88859811120685952352403462) (lf 7379562416274619760686) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1044953874296258756) (lf 140754334580840) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 9298240007368016167084) (lf 810737553593761820))) (node (node (node (lf 13355835527) (lf 1144026468625399884) (lf 13355835527) (lf 13355835527)) (node (lf 103916265447573) (lf 1130537656284774412) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415255) (lf 972867685371740196) (lf 135804250415255) (lf 135804250415255)) (lf 1693418338862694456)) (node (node (lf 1543675923) (lf 9298077831044803428376) (lf 1543675923) (lf 1543675923)) (node (lf 2056383) (lf 1130522264732368932) (lf 2056383) (lf 2056383)) (lf 8523603999) (lf 3178789)) (node (node (lf 1286299) (lf 1080987063388209182) (lf 1286299) (lf 1286299)) (node (lf 97926681079912863791333380) (lf 107762542051396) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7986798631) (lf 3309935)) (node (node (lf 90673421238059478307651620) (lf 8265105225299742343240) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827885064449117683724) (lf 828737103596027912) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 9372026984762366017710) (lf 100066497314846)))) (node (node (node (node (lf 1597575) (lf 13691805772) (lf 1597575) (lf 1597575)) (node (lf 61026049777679) (lf 1130511267736879112) (lf 61026049777679) (lf 61026049777679)) (node (lf 130856783528078) (lf 1153051256375050252) (lf 130856783528078) (lf 130856783528078)) (lf 132507192074417)) (node (node (lf 1155085) (lf 9297861658262689251352) (lf 1155085) (lf 1155085)) (node (lf 101717107957927) (lf 1130537656418992142) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441666201) (lf 1153022671488221232) (lf 119311441666201) (lf 119311441666201)) (lf 14093884496544902398014)) (node (node (lf 47830836387863) (lf 6715425576528734748700) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980123837) (lf 1130531060959739942) (lf 16980123837) (lf 16980123837)) (lf 1990885) (lf 3309881)) (node (node (lf 6509813785) (lf 112162400469046) (lf 6509813785) (lf 6509813785)) (node (lf 40136939708425) (lf 1130537660177088582) (lf 40136939708425) (lf 40136939708425)) (lf 1080992019110461640) (lf 3359103))) (node (node (node (lf 4630814725) (lf 918841537910636588) (lf 4630814725) (lf 4630814725)) (node (lf 3288719405) (lf 1130538755527983112) (lf 3288719405) (lf 3288719405)) (node (lf 14564352149) (lf 8781442890692871716878) (lf 14564352149) (lf 14564352149)) (lf 16980549813)) (node (node (lf 7527046286980775231620) (lf 100065759117336) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1515577) (lf 1130537656821645332) (lf 1515577) (lf 1515577)) (node (lf 1827027) (lf 8560181070686570725444) (lf 1827027) (lf 1827027)) (lf 1157564759124345056)) (node (node (lf 1677910037) (lf 14362001438) (lf 1677910037) (lf 1677910037)) (node (lf 12819292335) (lf 972874286937866288) (lf 12819292335) (lf 12819292335)) (lf 7047258181) (lf 3260743)) (node (node (lf 1400995) (lf 139651667968076) (lf 1400995) (lf 1400995)) (node (lf 57730333745161) (lf 1130531064315183192) (lf 57730333745161) (lf 57730333745161)) (lf 68726792233005) (lf 864780748853870616))) (node (node (node (lf 1543626759) (lf 1008906383028650038) (lf 1543626759) (lf 1543626759)) (node (lf 12282405043) (lf 891797947766325260) (lf 12282405043) (lf 12282405043)) (node (lf 52232775720983) (lf 9076861016248450646038) (lf 52232775720983) (lf 52232775720983)) (lf 9372058511608756486326)) (node (node (lf 5436219407) (lf 7527082313574408159256) (lf 5436219407) (lf 5436219407)) (node (lf 105565532881048) (lf 792723704772952100) (lf 105565532881048) (lf 105565532881048)) (node (lf 16980386013) (lf 9076861052532334362712) (lf 16980386013) (lf 16980386013)) (lf 3211529)) (node (node (lf 84122774184073) (lf 963875879145439262) (lf 84122774184073) (lf 84122774184073)) (node (lf 1153027620231151792) (lf 138001057972280) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 16443547813) (lf 3162467)) (node (node (lf 1035923583015338118) (lf 8855256909476329340980) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1044953874296258696) (lf 140754334613612) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 9298240007367613317292) (lf 918841536836894748))) (node (node (node (lf 7305658333200028598407) (lf 1144037461594194016) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134702591025301) (lf 738675560569667598) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571270) (lf 1098968476817162276) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1040507)) (node (node (lf 29139004497941) (lf 9298167903037351002136) (lf 29139004497941) (lf 29139004497941)) (node (lf 2056363) (lf 1130533259848810532) (lf 2056363) (lf 2056363)) (lf 1827031) (lf 3309861)) (node (node (lf 4093878293) (lf 98967589650476) (lf 4093878293) (lf 4093878293)) (node (lf 112713432342661) (lf 1044942876092203076) (lf 112713432342661) (lf 112713432342661)) (lf 15638257863) (lf 3441009)) (node (node (lf 97318390292621) (lf 9298239989218691383372) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 882780299124572168) (lf 112713566560397) (lf 112713566560397)) (lf 62129856946225) (lf 123156241842206)))) (node (node (node (node (lf 1335443) (lf 15033983072) (lf 1335443) (lf 1335443)) (node (lf 105015240155303) (lf 137997836746760) (lf 105015240155303) (lf 105015240155303)) (node (lf 62127843418185) (lf 6493992582353198022670) (lf 62127843418185) (lf 62127843418185)) (lf 141303419347121)) (node (node (lf 42334217674763) (lf 783709901133430808) (lf 42334217674763) (lf 42334217674763)) (node (lf 135802505339063) (lf 1130493676355878932) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709622395033) (lf 1153051258790969392) (lf 123709622395033) (lf 123709622395033)) (lf 141304358953183)) (node (node (lf 84023517438318590189256710) (lf 8265006121918684200988) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12684992669) (lf 1130537658029604902) (lf 12684992669) (lf 12684992669)) (lf 1990887) (lf 3350935)) (node (node (lf 237593) (lf 109964048269376) (lf 237593) (lf 237593)) (node (lf 57730333745223) (lf 118757658394704) (lf 57730333745223) (lf 57730333745223)) (lf 1925227) (lf 3473791))) (node (node (node (lf 13221568645) (lf 810743601377476654) (lf 13221568645) (lf 13221568645)) (node (lf 62126769446957) (lf 698139315498287116) (lf 62126769446957) (lf 62126769446957)) (node (lf 16443449541) (lf 738671708118220820) (lf 16443449541) (lf 16443449541)) (lf 7986896951)) (node (node (lf 11745222795) (lf 117657945423896) (lf 11745222795) (lf 11745222795)) (node (lf 3825655833) (lf 792718756635082774) (lf 3825655833) (lf 3825655833)) (node (lf 1728715) (lf 8560262135479863541828) (lf 1728715) (lf 1728715)) (lf 1157564758318907584)) (node (node (lf 1677910025) (lf 918828887084204062) (lf 1677910025) (lf 1677910025)) (node (lf 4362543153) (lf 1062946279485440048) (lf 4362543153) (lf 4362543153)) (lf 7315693605) (lf 3408201)) (node (node (lf 810742502000967812) (lf 139654889193596) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 110514274869385) (lf 1130537661385048152) (lf 110514274869385) (lf 110514274869385)) (lf 139104127639725) (lf 1134996726496591896))) (node (node (node (lf 4764917767) (lf 918841539252813888) (lf 4764917767) (lf 4764917767)) (node (lf 64324987412517) (lf 972862741059141644) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426780905495) (lf 9076626836764408348708) (lf 65426780905495) (lf 65426780905495)) (lf 7986815065)) (node (node (lf 401421) (lf 8265006119719660945432) (lf 401421) (lf 401421)) (node (lf 94905178124558540946620442) (lf 1130511269615927332) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810589) (lf 1153056760509939822) (lf 1810589) (lf 1810589)) (lf 3178773)) (node (node (lf 119309428007063) (lf 963880277192015902) (lf 119309428007063) (lf 119309428007063)) (node (lf 581699) (lf 1130533261190987832) (lf 581699) (lf 581699)) (lf 7449944167) (lf 3178857)) (node (node (lf 11745468587) (lf 8855446060660679245876) (lf 11745468587) (lf 11745468587)) (node (lf 13758980235) (lf 140754334679156) (lf 13758980235) (lf 13758980235)) (lf 110621361578709332567834670) (lf 1080971123422527516))) (node (node (node (lf 83572078723204) (lf 1144052856904466556) (lf 83572078723204) (lf 83572078723204)) (node (lf 9002857885867424759956) (lf 882790748645785614) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061472918) (lf 9003074047650059616292) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2056427)) (node (node (lf 10182836931263069331460) (lf 10469228572) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 4362575925) (lf 1130538757407031332) (lf 4362575925) (lf 4362575925)) (lf 141302345490649) (lf 3260711)) (node (node (lf 990878240020267148) (lf 131952938975276) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1630279) (lf 1071964473856475204) (lf 1630279) (lf 1630279)) (lf 16040911015) (lf 3375481)) (node (node (lf 103915728511117) (lf 698136016694919176) (lf 103915728511117) (lf 103915728511117)) (node (lf 1062970472097464516) (lf 1044909887320621064) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 62129722695761) (lf 138551552344094))))))
set_option maxRecDepth 524288 in
private def p23383 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31246458c73009a365a6f5c34f18f537a632886530af60fca6f3c74f0e01379609a816702c231bc61f845b01de047a6cbc3951b2e378e0d8839506ba163c2f885f318ea31ec6f086fd0e061e2438f87590e521cec1b783851b6a16b42298c790a2215ec34e862b0c9937860d881cd1b76072c1438c79041e15ec34e88ad1bbf14942f74ddd840202cc1f283fd18c600b41b74ddb800e00442998c730a6e080463183fd016537660328dd797d637560358dd3819a309a6e8cd4f0ebd373e1528c7881e300a461f80f1005a318c1b08db7004a2bac57380e5019a316c6138091004606e40db817d05f60894483417d83fe05f46c94dcd8426072a6e5c1b10aca14426e4c35d0a820dc26e3c71f0e7635c223fc66918ed11f623e84b708fd371631785550a5d370e1ae805f072a117c6e0cdb51b3a04826dfc0510242000c03e4dbd827e01f26ddc2931b4936e6335866518ba09dc63b4db78056009c605411f86be0e1408f8d9d9b3a1cda474c14708b623a26dac56d08be0e126d9c76300fa36c63a786da9b5f0574174c06501090ace2c0806907190ac615882e9056536b601c889280af015c0c3811e9b5715242cc4637835e18da6d2c1b11b4936a6236838c9b4f001c0954da58aca01740e64da3836203bc09d8289039a36860908d9f8dfe36763b686e8850b0f340444281850a0b8c1404d9b89a613c42814d0b80ea342a68bc4f30a0d0cee19d8d16826300e403f8011016504b60988013025936661ee84128baf134c2e9c4990a0514562eb85150ba51c263bd87089b2f1d7c3c387331ae5365626f817e9b2702440574d918c5e18e26c7c62f0aaa18e24adc4d30a0523864ad88e1033222ba6c6cd8d0f6e06643d34d8d832606a43f8495b832606a44ad4337866e0aaa6c5c5130a2a17ba6c4c4bb0825060e0b781829b0f15443bc4c8b8ac6159464541bb835e00bc0f681ba8307137c0c14d85821a09fa483c0910185225627b84c89127024405947a38cf619e435d46518ca2147c32a4103820636120edc58303b51c96483819f112a0634457468f89a6247a285c68f1125142628584ad0a111c763d182df0e4a1c72456c57b0d3a193a449cd87112606344564d878326067c4824d8589be338a46fc95911be06b40cd88a491bf2564456819911bd25660c981ab035225626c1c64f0c9a0aa423c4d8182de060a350c6a1111b0ccc2f745a78b4e06b40d581a71119240648081a9033206944404901920222340c688a49203064c0cf89009aff02440584d7d82e605bc0584d7b851607326bcc6d50d8b1b146bbc7331ae135d600a852e9ae715c46b8c35f070535be1af806107092f9e06a8be69adb06d42bf852e8d931c043648739070d35ae39186d49ad30f2c2c94d6789e6104a6b2c6d50d8a1ccc1c14d638b1e072c6b0c7230ebd357e5d78659176135761da839b1435356e0ef822e956f2d8c1308ab69ab3018c20945ed8bda030c2094d578a5e19f431884c89aab0d7c0d886fb0e66073432283848f2315cc2ca46c189321b023c1c7910cde1b3636687829aa70d741b7438186be0e026a8c6ef1a9f1e1c3994d4d896a131c2004d4b851626526a4c1af0375351e21a84c89a8b018c03484129a8701ac2094d418ae6164a69fc35d0a6e0e9c1b7491f89e6140a31bc2610a7200cc0de40b98c6e1a3205ac0b5001202e234ac6770c821a52253c30d0b6e1a1a1f9c4f5123d0fbe1f784a707e5247e33d86ad066a1a92483c8950326241a347c1ab034e066c44045a78b4e17a644981a511bd169e0cf81a9123d0f86270868e85d70f8433f84f90bd21a9417585a69a7b19e4346868f0c5e153c297435b836600f42ab827503890d661ad82e106b102260448007010d34ee032808699f3091467c4d398a7206ea69bc1b50542076269ac6f701f21b9636486e49a6711ac1c64d31836a15e40eb4d2f8b0218bc15286529a5b136c2014d2b84ae0ab2694c72906e1349e078812e9a4b0d840d9804b0045348e26d84c89a431e243704d1f8ab2012c1be46f98e9e1cba378c7890de11b2e3178652843f1b2c37c421b843e086c17d4d139a260dc23a5c76d0e95347626a83dd0801346e2c181d89a330c7c0c0c4df0301345e33d84f90bda1a9268ac1b50b0a076a683c16f1a0d344e07e8d118e5a1df63b686e28ed31df43b44d0f8cf21a3a686c7890e51342e2c281d89a131da43be872a8e8b1e643a247058f1e1c123a3c6cd0e8d34060b78d009a0f0c540c14d058e5e1d3c37b46eb89c61baa673cce70e4d34062728d009a071ca43c487609a030c8c0c147978c6a0c2434247798b46173a3b9c7210c1116760ef82308b37166c289859c8e431e5c3cc87728d9f1b3c3bc430b86161c8267fcceb0f1533e61898350860f0c1c67c4cfd859a33a267dc1b703720bea1efc3df099133e633a84d10c6a1a12386c78f0e190d9e1b28367099133b6676860c99ef16cc0f9472189a216cc343468384ae0c660ef831905f50d0633a82c10c6a0d04341878d0e4133d618d810519c533ce12a829499e31bbc391c7870df51b4e3d183410da61c8a3abc6c50eae1442385c77b0e1533be078802299db1dd43c6c78f0f191e863d086ed8eaa1bb2675c7990f2d33a6188835099cf1e1c3ab46eb82de02b418f81828da31b443754ce5864613940c0c16f020e0602671c16f0301) (q (ReplayFast.packedGroup 6 0x17c22d8e69036215c41c287350f121ca436386e10e9201fc012803b007230fc60580ef000a03ec04e836c8e93116c1af805f070a1ccc3c387490e6a1e2437081611bca30fc077803501f606442464e6998d231bc624845b00be31c40018beb06be316473481b50af207640b08287054630fc63c80ef1b8139b630a87909cd700c4077817501f539a66348c6f1892116c6388c59036a15e40ec82a308fa22fa733c1871bc939966f383849c9b14f4639866318f631e430d8e4c9cc7316c730c6690cc631ec63b8c791cb318842a48e4d8aea16523b7c1b50af21dbc0ec4e498cba31da710ce21070938ae2ba8e2a9c83166c71d8c5d18b60cfc4ca82e3133d38ce394878900c238ca3b7c2a91c5515a622d805f06be19a463b8c7b0a9216542f8861b0c2a31cc63a85690b421dbc1c24e238cba31e2092c1250c990b8e19882ab05c60d426fccdf918e9386e2bc81538796386a001cc710006054c2bb8e4518c614f47118c729c1f0a240e6447386c201142394003800639040a98149187e365e22084431c92318a2b7c46f054a04b2286c21d05f5000e634805502a614c42868e4d1b2e000c6db8dfd1c1e31bc62c80cd01e2309c624856f08b631e408f85751cb109be137826b05f5365e02a807d1cc21b7462c871f0e76365a6d9cdb31bce35ea730c0551be337c403e4e5f87ba105a6bdc1b11af538fe2d085b88d071a0c1294dbd9a220dc2360c29b053e07da2b7c57106be06c41498db50e721d3c3808471839e083c48344398b2a166c2a583d087f709741378c3f01de03f20a9c15300a6013c62c8c271a6239320a9c15301b2302a1dece3b0b35054e71f8c69077a11c463c86c118b20fec62483f702a631ba1fdc56f03620a4c0e686fb0f0e1b546de43f78aee0d8c72f43bd8aee0d8c5758ae7004a00b40148c63187e152c1de837d07f60fdc1c684391129397e1e08da89a6308846984e5d8a42148c0114e3f80aa11c463c86c118b2394c62480f100aa1b0462c80e518b637c403e815118ba35cc39c874f0e0238341438e3e9ca70d7c1498db51c4338346f3cde70e711b067268d310442374a238c57508e2151c3608e4c9c3b0d8c2a38045077a11ce1fe837c88e3394c62c80531c4231a46998c6f08e2054e0a98e1d00f911c61b1857515d62b9c012802d1b6e318c2a583bd071a0df423884731cb70fec1fb84c89c53152c7144e219ca6316402985750ae2388463780e518b637c406680d902a6309c605807d000600b40788c631892152c22d811f1cb316540cc819b0c42241c2848249134138c603e8029187d38867298c5900a637f46f8807d026a05440a4813f18ba30fc6248e311c41395e2b8835f050e0a947068c490e06116c38f873b0709394e2ba81b51ca631a46998c6f03b2391415182a918c63174624835d005a05540288e5580fa1b5c3c487291c2534ce1b18575078234ca729c1b518e615d41af805503ae076414382a30552317462481451ca601f40018dfd18de116c09086e90eda1cdc6cb838518b615a40678c75045a309a729c20f00aa1b7438f873b0ee2365c62d80cf184e08b463a85a10bee15a42f04d979b2e394663a8e4f8ad235c2726c0e518b5387e70f8c729c9739146314e498a8231da723c0551b651b0630e8594858f1a2c31c86c104ba0cf416346c18d161b02722c577077a386a707ce0f18f5390e71d8c5a8edf1ce42f0874f0edd39060a98c6e9c7f04d46f54e3d887e31da71dc62118f537ae6f582d49c731ca43c48e329c6f09dc71ac149187d38ce39a8d729c630a9409f8c489be7145c31585950a22185c6f94e2f8a8e1652711c5471c4538b60d880531af715bc6bd4e2b8cc631e2714c3bd0b25389e15181d89a4f05646934e258c361652711ce1f0b2938862378d269c3f186c63d4e1d8dae1e243948e1d077a38646314e1d8aee38646318e1b8a96166270cc35d1c25385e1c4864c9c2b00b46e44e13805a0dc2708c33f058d381621f8e049c1f15e431085949c1b06c42b881cc9a6f15e469b4e039c063162705cc751c131a7463d4e07888238161b88c629c0715e4700c1b503b137fe2bc81b5055207626fec02d005230fc6fdc44118c537e630a8c7a9bef08440e54df58e72379c0e54df38b4231d26f8c6dd1bc71c7c39d8d729b670d7c2b684590709365e1118d309917365c645838f1b662fac0348c69073e31bc21f8df09b6703341d18c2700de31a2645cd97009a378c5f5806900ca019c0318c69189231646458c271b6631bc21f83c91be331dc3338c5d1bdf059c0444de398e601340668c2700da01bc0358c59191631a46248d770f0e1d7c2c785f10be631d463d8de19b8e37826d9c1b106be116c1c287390e9e1c043b181cb0b1e085c2f88c751bc231ea6cbcc73009a318c6cb8beb005a0ebc0668c2700da01bc0358c59191631a46248de3027e36ca0ffc565028e01f463d86dd0db61c7c3a787650e02163c2f885f31bc231d20fbc1ff03ee0bea6f6c6cb18ed367e68687349b2f318c2c4804d15d62b9c034806500ce018c6348c8b1892316461383950362365c0018035006230fc60580d3030e316c6cf8c5d02c202241e7844318ee196463c8c7b069e0b5c16a826f04d60a1c14f82fb03ee093410781cf1b8f371c3814d9f83620504144811d1b3e07326cbcc6300d231a40338c5900ca) (ReplayFast.packedGroup 6 0x4ec2a48c770a96022c0fb8beb18ba000c1c78e2302ba11bc25084d3089e101e218812a8693020401c8c0a827707dc5f58003071e027403b81f717d6022c0ae8c5918ba0184001838f18e204ec1a48c791af61c0c38f873b0102002c2b8806106be04ac2298386869305742ba846f0b26128426983490c5e18c422743498c9a0d0e354825989ea141a09dc03f0101022e03b8c5900c2317462480870e061c7c39d857106be022c04ccc7908be0e1a045c003071e01dc62c806118ba316c62480870df61e1c38a828903ee2fac04e8c3f0276022c631843f18ee0994708408b9892317403b81f717d6000c1c78c5900c2021c04e8c3f027603bc37e87890dc21b1c0d8835f011600d401c80051816026407d408b98e215d403b8c5900c2317462480870dfa1e2437086c70ae206c41af8c3f1b4600d40778453000a022c62480ef18ba04ec5758ae701fa099463b862f0876194c3268339055606e412c802309f20d9a0fbc003071e31c41cb8c630a9616642ba81f718f101de135807718dd09ae0018c7107420e4c5f58e1b18c501de6388003071e0ef462e8c7104d631c42bc8c5d00060e3c10e8c4900ee31c42bc8c5d00060e3c1a18beb1c3616642cd8dab18c6151c63b8c730692021401d8039187e0a04605826507da04ec09188d6869331dc28b8c49184e316c62e8163187e0a040c3833f04ca25241ac86ab092619321a1cc27019e316a135c26b18f20d0c2a48e48868731c42bc800305d70e3c2cc41f783ee3172135cdff18e1087663c8dab1c910826374876d0db107de21f8e4880ef316c6388579036a3174001838f01f2386c2cc81d71b56318c2a3822918ee31cc03b803b007230fc1408c0b041209941f681eb1382048e26d840680ef000c1c780828007000c03b806f184e01a42574077800601346388c6906be114403b806500ce018c6248c59184e15c473381f7050a31bc22d83850e6e1db437481870286048c1438dea83ef018c61380d318b501de63880770005078603580cf184d01de6eb807682fb06c46fb407797d6312409f8749189231a462c8571036211441af804d00ee31bc22d83850e721d3c380843901f303945f540778e9231246348c590ae206c45f5845106be01340728c5b00ee31e46da82930e721d3c3808dd880ef2fac0728c5b01b2302c6fe874900ee31246738c6918b215c4228835f009a05f422983850e6a1e2439480f91ad630fa07cc35f070a1cdc3b686e90e6a1e2437080ef023e04840c6828701f20974169417d8aea2fac6fe8ce718d21d2462c8571036211441af8015000e00445758ae7069205f40fb829f05361b0417d80c1049a093c0f0834f0c3a1494175864c83ef005400882d305aa194c13583430a4a07dc17d821d03c10d265758ae70ede1b046c9889309c6338c1a4831b05ad3756317864c99cf2fac6ea8c690e9231642b881b117d611441af804d1892339c637845b070a1ce43a7870101ca10e662d843918f20a4c6ecc1cf18f6083c1a7862104a110e62ba8e3b0871339e09a8dfd1be11dbe2ba86cb0ca631dc28b85990b2a0f1c30e8c6318e615046f98ce706e11d263a48bea895f03345f5445198d212bc0338c590ae231740328c4906be0134228806700ca0f3462c8c5d1c823122228cc6f08b61142257cc5d18d201345f5876f18de381c62c84af1bb23122257c45b095d381e6348beb0ede31bc0368c2718ba033c731476f98ba01343b7807118b237f4701c1511be11dbe6fe8c5d009a31243b7874918b11dbe0a2876e9b83151c2d1860f0ba135ae6cb8e06895f0d7c2574d1188be0a346e0476f80fa35ac043474980da374a257c57108a33994043c2891c19000e638800317d6021c2bb83c5095e36ac044808318ee04d40ad8161007e00e46248c3f18c6302c22885699a2239aa04ec163013700ec040408780062fac6388c6906be026c3b78285010e01fc63783cb0016009401c8c631816027469b874918b201842b88569070a316c39a87890e5211441b6837118ee0f941f6853118e618742ca851d0b9a1a2c63d409d80062fac638809b0ede01fc01d8c3f010e0f2c631828518de312409e809c8edf31c40018beb013604d40ad81671c06020c1e5876e9c07000c5f58c710136056c0b38135007e1dbe04e8c628137317404d808700fe0f347398c6e8ad300e406f8c0a813731a404d83cd079615a40ab8c5d18de318c61f876f18b215c403080351c421164701857518f138861af83850e6a1e243948e4d06e1380e62e8c6f0ede316422c8c7908a619a463b862f0ca60a1c6f1456998ba31a404d8c491c060f34637845b00be0d7c2b48c590ae238822b4cc5d189231a46378579036a075c10785689c070a1c1448e029c9b14c4726409b98ba026c624815d18de020c739c0391816037c7314de380c2378c706409b810600ec61f80ef0072302c01f8c63004a017c1af859b0be2037c0638c5b184e187430b8d3118e631d462c83ed0a7a16840d8836f0e5e1c9c3a787870ed61b0c2dc809b000939c60da8d0a9cdf055c0424e4185123902257cc5d0aee0f142cc854918ee12bc3348c6e895f31dc62e8d331c451146012803f1b92318a226c44d095e11426d9c0611b65378e6f187029cd3061c6134de580c238326e7c137187d1d2622984591b9e04ba04ecc6f00062fac634835f1892))) (q (ReplayFast.packedGroup 6 0x16040fb86cb077631dc63185350adf0d741b841db97d6076c09f843083b703c41b180030dae1b7436d87890e3e1d3c3ac87650e02059462c81b10aca36ec0e58da518f20a1c2c086cb0ca2194c63b862b0a6a163c7048c75042e176c6138dcb00de0d742b7838c82cb1b5c3c4872901e20d8c5f5800300ea16141c683bb18c60d740a8c5371c25013e0018c5d08fe03e462d8beb02a2014c028804f18b23124613822103b505460b28beb02a210c66738bea82cb03e462d8beb000605940298051009e31646248c270442076c23f416581e2000c36d874f0e02059423f858100061dbc6c98287055231d462c855f05d706c40e6416581e22fac624814502c90b1e0d885651c1d059636d874f0e2e1c0436e871f0eca0d8c00186670cc231dc63c8c7b0b0218bc3b78d93050e31d46d2855f18b201d41c683bb18c614dc2c785f10be631cc2a782c681e32fac634805505d6000c2b1835f0862114c1c287330f0e1b540b287390e9e1c0439a87890e5203e462d874908de03c463c865918ee31ec1a78da318b206c40e682871c6e0b420b2c13502ca38c2218cc6905d63684624815f086231e45f580550006158c07c8c5b0cb231ec63b834f1b4631646aa87870daa1c9c0788149088630fa6d1c2a105a936862188c7918d20bac5f5805506be36d422f87330f0e1b5409f807d117e00a40b28c3e886331a43a4843105d525266938e348ecf06c472782171be91d266348c4917d604fc6d042eb97d601543a48c5d17d6054462e82eb18b21d9c6248beb00aa38e4078cbeb00aa0d7c078807d000e25246db4d798ac635e23b3cbeb00aa000c2b1835f010e1c0c38f87669b432fac02a87150e3e1b746734d938006199c63b8c7b0c5e35ae34e864c99cf37f403e42eb98ba2fac02a82eb00e21c5438f86dd02a203c602a80f08d271a4c32847678e760e0a0edc071036a0aa40ed42eb98ba2fac02a8c49028a1d9c03e802905d630fa638c2231ca1252607c8c5b17d6000c0088ddb1bba322a3b7c0030cce37b23b3cbeb00aa1d2636e871f0e2b1cec00186d98ac635c2363c6c7000518c63188002841301440a7820900ed12be0da84ae8d93000c0da8d0b05461b1a0a7c029029e01f2363c65f18f102fe05f802281e303c403e469f88b60e12318c66b18b917860d88dcc887331bc21c8c5c8a4b014c29281b518b116961ae853706e104ee09d8c788adf0eec631452580a6014462c8c49095f0a84685417d8aca05f223fc66118f1114629b855f0bf6163a226c43118f110e600184358cce38f220cc5831c4d10560da8235000616245758ae71026199c3308c7718f231ec31785830c9a1a7c34e8c750bf626a4312854f0a5e10d421d85a50991102e61f8029029201f21fbc54f0b460ef634585cc870f10fc32c8c76869318042c742eb80060e8c1af84411b2e318c0168e548277196404cc44318ed01de077813d0241000e6388003071e166c7218003071e02641758beb00ee01a4638809b187e3914631835d0aee0e1c0b3813b06910e1e6388003071e01dc2bb809905d62fac034809b1b563914226409b82c2026a175c00318e20e3c2cd80e51c850a1603983f684d710dc264421d881613220fbc36300e611d41c641e189b6112a04cc09918de31740f0847e813331c403b81f700d202620fbcbeb00ee07dc0378dd283ef31745f58c7100ee000c0f08c770cba31e46998c6f075a392a0f0c07700060e3c63885771b55026662e857700060e3c699821c8117185c2cb407780ee0134634835f18e2022c5f5806500ce018c6248c59184e06c42b880990ae615d463a8c79042e117c149826a8133000c638808b17d60264634815318c60e4c637816705090266634807701162fac0338c590ae20194624804d06be31c462e80870e061c7c39d81e10aea02620f0c077009a31a40458beb00ca31240338c5918ba0a240fb8c5b010e1c0c38f877100c6309c108857103c107de634807701162fac0338c590ae206c40318c27009a000c1c78c710b3617c430b861d18ea31cc10b85a105d6073a0f0c003071e31c42cd85990a8e31cc6fc85a10bee1782045c07718d2000c63883a1072e31bc6318441187e07dc2bc857518b231e41de8c5b01160784624426b8d92073a09bc4150972106203bcc6906be000c1c78c7100ee04dc63783a1072609ac5f58c6318b200fc0a980610ae202142ba813502b6058463c8c49187e1164077829302421ba43b68737070d04de09b83bd98e2000c1c783bc826f0d7c001838f18e2316c21c81670b36027404285f1187e002c01f803918c6302c09d855d0af215cc2ba8c5918ea31e40d88213026e01846248451039e1bf43c487671c3e12860f5853d07da38fa228c287025104de0d8805f01de0a4c22f81cf0dfe1db43748137024104ee001838f18e2166c2f885990a62151c63981eb07da04ec397874f0ed616e42d08df8887303e462d408b80aa04e4077808a8863057c2b7408b8526117c6d08e0c80ef31a46388c5d011631bc7308c5d18de31c47158003071e31c4637839318c6152c2c985f100ee316462d80df181611cc6398df90ae201840d882130861022e6348003071e31c41de808a886316840e582eb8bc21c0c38f877083ef31a46388003072e318c2a582ea8277152c6318531006a0dca045c1f717d6000c1c7809d18e2) (q (ReplayFast.packedGroup 6 0x3b600185350a6e167c63b407798d20314001807701da31bc1cf866b0cbe199462e8c7918ee31ec0b081510c5e316472b838281db01dc634800301da09361ca8dfa82a3019c07840ed80ee365c0628163000631a42b180ed18b2026462e811f1892394c63c8c7b02a21e1c3af822518b60d3c16a82d7053e000c5758ae70b1e17c43418250844b000c2b181210b1e31d42f88de082771c7c3814139869e0b5a08fc0c5000601942218c770cb231e4152846f1a4d03b606280770006019c0768c5d01e204ea076c0770133000c3338098812b198463c858308de0aa43b74077800631a42b180c515d62b9c61f8139023e3164076839f0cbe199463c8c7718f618bc03b88ad070631d40ad82a71892316c733834f184e0b3c031827104da0254112850c812b030c126890704a2025430f820c80ef000c1cf856306be0a1c1528c4908b601dc6ce83848707000c4568c75054e316c1a782d4854f06c42b1835f0bf6084c09081cb0a1e1c0c38f873b0ee20e1415385de81db04e40628c6f01da0e3c6f742a788a61a4a14dc3dd080503b6062813918de059c08f8c59187e000c634856306be03b462482a718ee14d432c8c7918f60a6c62d812111760e0c63a82870af61a742488654853731dc0628167187e0d3c16a82d705360a0c1c38c63079202221c3c0030a6a00d46de83fa8707000c29a80c5117636941e486fd18c60dc63c480351a510a9e001843f18c600d429b856306be35c439a87890e5238120e6c57b1ad504860d882a681db30fc0628c6f0436318c01a80030ac60d7c07683850e6a1e24062821b18c6000c29b835f1a5103b60628c6f0436318c01a80030a6e01940b3835f08a6048414382d3025e09740768d12824306c4001856302420732153c2130bf6358a114cd610b1d086e01f83c91b5d048600185631b8d047e09c8003018a019c0788c790242031409c806718d2000c0b3811f071e0e54042803f18c5047e062813902ce019c0788c79036a30fc0018c690ac62bac573865918ee10fc631821b189203bc22f811f1b860a1c0ea82d305aa0c44136833305f608a4734421b8006031403380f118f2196463b8167036a2bac57382a103aa076416982d50afe0c44136833302cb0bec1148136827304e40b242098cd631ba0a8c0030ac635da09ccc5d000631a409c8395086a318a09ccc5d000631a42b181391892054462c81b10cc231e46e381cd050e11bc06281db82ba04b20a8c0c502723124001806518ba11fc0da82a91a3504e662e8c3f18d20314077820918f2076c62c8067027231a42c1815084130d7c6884151836a07640eb8287044231c46138737030e1db4374811c827330fc0778c5d018a000c62d81db18b206d410488bb0792318c0a88c790b0604e40ec876d050e0a9c374811d067e22e41a883151106064424c88c0841330fc62e81db18b2127462e8c5b092610520ffcdd10b1d076e001835f058e199c37e8c770f1210fc3948c630a6e00d41b84151851a370a09cc0030ac60d7c39b83828243197c63740f987ba1042078c1b5083103165f58003009e0e3c1d783a3076e318c6348c6f06c20314026805300a2316462485851b5103165f58003009e0ebc63183b718de11045f58003009e0ebc6318361076e31bc1d18c69071e03142368073071a16040ff40c597d630fc0a88003009e0ebc6318361076e31bc1d18c6901f2316c5738c4901de04e40ed845308d211ac2338c7901e20484374876d0dfe369462c81b500ea161468581d7052e088411180f3184e105c06283e31816011401141db97d6013c00183af18c60edc63783a318d20e3c2c581db03ff0e1c63c41db86c2000c2c0838d00de309c64580c50aa211cc6054151809e2fac00183af18c60edc21c404f97d6076c62c805303b631640a8821b009e31bc5f584530006197c3328c7918ee31ec23a862f1892082461f8db9088a318c29b802d03fe31cc2a7868b0c71076e0a881db009e1b246374209828e18bc0018029029e082407786d70dba0a1c3c4871f115a1ca4370876518ea157c2d28c6301fa31cc29985f30b1d03f63458d8f04ba03f20a8c21b08a6013c6378beb000631a41af856300aa0e1439a87330f121e1c39486d50cca31dc0a78c3f000611140a88c628437076c0278c6f17d6000c32f866518f231dc63d862f043631642b280530816312415286cb115a160463a8c690ece0d7c613806b1a4e30fc6b2814e8817000c32f8c790cca31dc10d8c5900a6051c205814f00fa30fc0168431888a318a205c003043631642b286dd0db61c7c3a7873b0e02369414386cb0b0231a41dec35f0d3d086e2c182a30d95076e02781658c6231ba078c287052639c462c404f80062fac027845301e211ac63c846d1892198462e80f918b62bac573865918f631dc0b28c591b760a4c37d86ff0f0e1db436a86e9027e36fa0b2c34f036a01d42c28d0b03ae0a5c10d827109260b5a027c0f117d6013c292816517d6000c0ed8c790cb231dc221840a83b7059407881db189201cc0278beb054a2524218416581e2076c6248073009e2fac00186d70dba1b6c0b287890e3e1d3c62c87590e521d9438081b10aca07341438d27187e00a42ed8c79000618fc32c8c7b18ee0ef42cfc43f18c50ef6001835d0a6e0dbc288858f07ca167c2f885ad18e6153c1de45db8006) (ReplayFast.packedGroup 6 0x1b8e32980028dc318842cd46dd80d214320a9c1370ae6054a36dc03f01051a1e615868702ce10fc6108667185d1b565708ae309911b266188c2b0cc23082363c18718891b0e0c38c468d4b0a241458c4e8d47000c31f80390ca51a7e68186908d37358434846758cea31b41d38c608d330ec41d28c668d2f1a4429b80350ec21a56686856e82fb01640be46938aca072a348c5370b1d1a36615839b18491a2661583a718451a1e61483b118551a166f38de48d070fa469f467587360e44633462b8c560a4225bc4b7097e104a32ac6b506b105fe26c817e8ca703540708c068c7f0194041463180b60a442b882110c571cec09d81ca8bbf18542cd40fb923e13cc07d45db844616b62bf81d68b4b1694635839118c916961d2839918c1167e2798d988b170a1c0994569831a2482292c5470b2514462c281f68a1f03540758c1e8a1b15dc0fb43fb923e13cc1fd44ab8b06360a090c56502410d2629983488297052c73544a7874223a2250c30d19ed11fe01c807e88e7018c03f408b8ae6022a238c5f7094111a61b08dc488cf0184729445786be36d2043c061010d11560d78d38889b19d425340b98cf202e221cc4ed0d2906f633a868882f706bc0de416b82d605ea1b5c35d06d50db61ae836c86e70d741b9418982da06220e7c1b1039d0e161af8384839706c40e541c98362072221ac6770d3510c633b8696861719d418544198cea1e5a20ac6750d090fde33a868687c319dc34c411f8756047a1c6c71f0db90e0e3a7873886fb1dec3a143718f0a1c3a159c78f05650dbe3c7874085bf1e6438840058f0e001216ac75d0a210b3e3ad8510857f1c6c16f42b38e320b7a002c6c300090a9e0b78d948543123c6cd429f86c60aca14ec3a11c8d06ee29f81ba852301846b9428f8cf20f8212dc33319f103ce0b880f2849b19ec35142258cf61a920ebc1b503ad05fe0b7817e830b05bc0c241c5836607120e0c1b30381070e0d981c283ab06d40ea42098cf21a320fbc363071907660dc825a837f06cc0df41798cf21a420bbc36106f905962c081f6818b01c469b409580da34c2047c0751a2902361b08d1e80ef016c0308c1c80af008c29081d680070254062805700ca01fc0018165011a01dc0628589007e12441e74077812a0234634807700c2316402b812d0542023a0b2c24d012b0234634807700c2316402b80c502b6023e04a8c5c811b031402b8003011e0234637809908da31e43308c5d00ca056c042800b025504e60ad8d3a811f03141e18c6f011b015c001866b0cbe199462e8c7918ee11d4697405780ae31740628c490006023c02f808d18d1047603381b50442075a07dc4b1082d023e03b80c500ae3174001808d811a0594637408d8c62015e04780c500ae31bc0b38c4900be0234634408f818a015c1048c6e811b0f0c0444057818a015c0a886c680af312462c81d9044a31bc0a18c4918b207641128c6f00ba01dc0018565018a0a7c1c783bf18c614dc02b8c5b024231d42be865f0cca31e463b8c7b0c5e1a7470b4057989231640ec808d187e015c112813918dd023602e8077018a0894637805700d2031414e807e80af000c02e8077018a0a7c1df8c6306ba0e3c1128c6f00d215940d88ae915ca058461f80ef023e00d439787270e5a1d3c3c3876d0e021b0c37386e3000a39ac07d8c0b02f205dc02b8c270712023402e81b108e102361128c6f00ba01dc143829318f2160400186cb0cca31da02bc05d030e015c047808d023a115c22a828f052212ac16f82a70e990a7e1128c6f018a09340b08c3f053a017403b806901050a76062803f00720a74631856918150a760628003004a00fc63183ab0b49093604480c4844b0174062820980ee0f0c6f741d9800631741048c4918b23174001805d00ee03140b2c09908fd047e01a85a481db0064057409987860d8c23582b280ef000c634809900ee0e7c1ca8c6f18c610fc63b86670cb2113462e4077813201dc09a8c69018a000c1128c5d01da31bc32f866518f231dc63d8151054a18bc1c18c5881db089462e8077026a02640b28c5b018a31ec1a782d705aa0a6414e811f187e086c63180ed18d20d7c5758ae7059e186463a8e4f06e21cd20b2c099044a317408f8c3f01da000c634856306be093463c865918f631dc21f8c63006a059462c81211aaa31d43c387270ebe0dbc1a4858f07ca31cc2f883f682cb02641128c5d018a000c32c8c7718f6019403b813515d62b9c0da82a105aa0b4c0ea81d9068a0d2c136857f02c90936076822518ba02640018c690ac603140a8846f054a316432881211c15089604c8077000631a42b182bf012a31646e38e0c812b000c335809518dd026603b8c491b9e01dc09a8c690006089462d813918de093404c4139800619ac6dc8c5d027231ea04cc22518b6031401d8c4900ee04d4634841518b2026462e8e5318f231ec1a782d505ae095c14f80c515d62b9c03f82cf00c6186409b4415818a00ec03b813500ce01fa112cc69000608941cf83951bf631ba112cc490006105462c82250a6a14dc2188c76844b31a400180770ac60d7c38a871f0e06383408c83850e721d3c3b1822518f510560628003082a31740a88c790cb2197c63b844318dd1056001866b013231ba205c4ad07f712c420943878aa211ca167c2510632094a153c7550e35)))) (q (q (ReplayFast.packedGroup 6 0xfc430484a906de1dd22dfc4e90eb50ce626b832109ea1a9c19c8d0f049a08942df88b6915b0c8445649218bba0f82474c4f50d4e1412456c4d7115922de2bd8d3c915b1abc3b948a78c8210c22b4c19b0ad1225668084e50402343a3aec313048a1d723ccc18d03360604490479789a61e3e24d891e8f1317741f8478789e614123c2c19311751df627984d30a0d1dee26c87708ee7171c68742958c860a521f8c77307c10dbe1b783f08ee31ad468b476f833206a4453476d866a1ab41ab4767821a338a3b2c64319bd1d8e67f84148ebb0ccc1ab448d89b212323adc32b0c8610c2278c4f1091e14123acc79306fa0fc23aac331059233a23a7c047037d07062a681c08e9b1364683469b8a8a1a6a3a5c54d007a070a36ec3c50db91d260358cee8e8715c40e547418aca14e4302858e8e6f109c39b426b80da09aa39cc5590096070a39bce331aa51c6e023871a8e6715142d64279808e155c13c81c48e5f14e434d472d8a72157c2fd84730d351ca613a81c48e3f085c34941ff8abe07fa204c5451aa635241f281e311250876204821c8bc315ac2f0471b8a9a1c6613981c48e2b098c38a47178a8a354a38ac54302f5165e2bb85968deb152c1e38598800b334400280e718091ba62bb83c10b31075e2c281d68dcb18141cd858e8dc70fa4091897c8dbf0a2445b46cb87ca35c46cf8d528d93354c681858e8d3700bc0f38d488d1b00d4130817a8d130f3401e8dae8bd3017414482ea88fb15340e144738de21d842c74375885e2252163c731043e05ea128c6870b1d00160028c9d01d633420a5c45b07320e1209cc5730d1104762ac81c481ff07ec0e1409f87d2268a002c00519a1025603483c50105001600280d51879002603f8009018500160318005012a330401f83c90105025600282c7004a00f401d80391902310460a8545012a0e3c1e183cd19963364668856304a102560448def026a05746578c5704c205d40778d3502f500160318cd706ea310408e8cd9012a323c2398cc1006a0b1c01e8039190230542a2847d011204d40028caf04c205ec37a877d02ea03fa002c545006a0d740d8813918ae03bc02e814b0dbe1b943be80050dee1cb46a4809f06e511f61c783c50ade38cc66542c780c6020c1c782c688e700fc1e5808286eb018c01d808300fe0e3c0b082c7195e33041e5866b19b10b1e0318473023a336404a8c8f01060f141e68ccb19ae0b1c341872706ea31040ab8c5708fa116c34d82b1856e0ac4144899886eb00d41b6856f07ca15146d681fb1901047608e82c78bd2334208eccd10d1a024401c806301060e3c1ba8c810a72047466083bf1996158c2c7875f0d06323c11080c2823b0dd464080630072020c1c78cd10d1a0b1c3618c8f0aba04721bac0630072020c1c78cd1012207ec05981c30a260dd408e8cc1058e323a363c1050636138c67146c3806e14e42c787611a1a1bc46a98d4907ca078c6d6469b82c232ba346c605193a018c34642c78aca09442f4808300fe0b1c34886050d1a3272163c7610ebe3434391868319960f0c66b811f188205840ab8caf058e315a346c5f919b6089c48345e981c23052128c03d007600e46408c41182a19d40a987310bf2181410f8cdb19ba327431b822704a232ba2d6c0370add143e2b2869a896f014c0a7443d8ae20184109862a84d708b42d641538d3e19d207dc43d04d501de0018153096e01dc61283c3185203ec287407780ee000c1bf81370df6143a1dec05f077912fe165835088ff160c0eb440b888a09f2079c0f300450a7e25e84c7082501de00180770a1d09c63438690828715cc2a3860f0b2901de25b8c1d02a60e3c001807718520f341e183c91856309461181430d1a09c429b86c3052109c61f283e702620804616414382ba059c14f8c1880ef12dc60e81530006120c27d80fb184a01dc1388c21081611fc60c845b028623cc284834f1156066446e447f80ca11fa205c571071e04d40ad8c1908b6102a138c66b0cd2198c6158c2f1862396461940fb800613ec2418153078a0efc615866b0cbe19946108c31185e30cc1a785810c5e1694365864d01f60a9427c8c19082e050c25f84b10d8e0b5c2f4827704e2338a363c48302c21122361c7351a1a0daa329c3e71a7d11fe23f86528d1b1a346034251869e186412842c780ba0b1a352c277088d1a8e27985d68d3705f4302869a83ff35c42fc81fe8d1b38cc33a46878ebe1a0e6a782908ceb00c434145a58c5e073208cc119022e2542286cd0306d512e625c850687f7019c04241878aea16620a9c08907f612dc0c386a302a61b8c01c8711183230746128167053f0a7c610448d862a338a1fdc187096e30943518c191852116c0a983fa88170e1439b874b09190a7e1448de2830f054c3518069053e1434288818702ce1b2449a82b10d861b1c3528994830f1a8c0a9840b00d2143414f8935030e312c626865f189d102e3748c2882a7000c0a985a502c61a1c20586748d1318542c9468780d2143406a868882a7000c25b868702a61a32343c0690a1a1a1a388c06701051c3e2ba8dd48e0706d401144b781aa000a205c137081612dc2b986ff9b56113a374c0690a1a1ba461546fb80ce176a34cc289132916962d280690a1a1a6463283a718f90fee00184fb07f627ba374c29f0cbe30c2373c5510535) (q (ReplayFast.packedGroup 6 0x2cec024815101df197c5a5404986ee2cbc2c28b3b157e120c25e84c3141e0124078847b07b21442024c14700a20edc4178025001a12f4176804b00922b5c55080ef029e1b5c69086f102f6099c5a3865f169618bc15180fd08d2193c2d1822486ef2afc2418b3b02de12f4261837f0ac60e7c22d83bd08f21cd4686811f141e051c253889107aa0ddc05188ea823f00fc01d8b2b023e2a8231bc17108da04aa017c283167600bc4178025166e292c263816f096a270401f803d00762cac56b8aa11666100433a83e90e62087c0bd8637164a059c45e80f7121d27062e08a4a905f14dc29c8b2b00962b5a017cb3705062cec525805705ea05c41728173166620bc01181b3036a146c294820515ae2c0c01785390aca27045538b7f0b1e1d84378817b088210fc5508267168d2dfe1da839b141e2cbc21f8099168e19645a54aa780ae0a0c59d817302e220bc011851b0a520b9417a81b3040a06d45818565138216345998a4b154e03745074aa7879206724e0cb331496131c25a8b2b08020e9c0a985f10ba120be5998a4b098e12d41b08b2b08021c0e1f488168dc701540aa807c8a7f0a1c6f2440582e205cc72e428380ae0de42a382830b290de626384bd0ae615dc208415f85162622099c17105da0bc4095813302be0ab2141c61b169d015e17282f50416015c29f8b3f149610145958379009601245258b3f15ae07b455082e505ea082c26384b505e2100c59983eb087e2d1c141826713810de601f8a0f166e0de41d98b3286f3012c56b81ed06f225ea202c53f14962cfc02b840503da1b8c56b46f38aae113a371c03d0b8303645074405896a131c1b484050a7e292c59f82e505ea082c381453f8a7e015c4178a29007a0b9417a820b0de62dec53285c10dc62e9a417c53f01b62992379ca65007e036c514453f85ca0bd410580570a7e30643798c210de607ac0b7803f007620bc553883782ea242a417c4b5098e00fc2028c148de700944fd803f007a00ec52985c1148620bc53085730de620dc1e68daa906f12d42618448905f115437b86f90ca6296a379c4b50986113a2fbc76b0df2354a29fc057004a30644178c1f03d214fc6a486f30ed217dc516803f16fd17de60f853f03d216842fb85b9184600fc60e482f905e20dc611c9fb1843038c50e4837807a037c521482f8a7a00940f48d490de61bdc3b486f9106e20bc53448378a7a0da42d085f7106d307e60f804b007e281a60fca15007a2b7260cc0e901b6296a60ac1eb0e0520de60e85b8905f0fb41b9470387da25f218ec46b055d06ee37c837280af0b9417a820b0d8a06ec17282f5041605c41768173063a307c2e0883700ae08c40da802306c230745328c1915e9015e2e0883702e205cc4178c150e062f441098b19036a015a381c82f106e131c0b884bd02e60fac5d5841104260d8c3818b0e982b20bc0b8817314ca29a41098a47036a008c1b08c1c8b8330542e08a64983f131c25a8402982b079c0f58af4863b0b9417a820b098e12d459f8a4b080630520ddc2e505ea082c2638171096a05cc0dd8b3f14960c7456b81ed182a308c2024c1595ae07b40b88173106e0fb46118b2a863b0b9417a820b0d8906ee17282f504161b1417682e505ea082c60a81bb045e0c742638171096a05cc61081eb183e20bc0118361080a20dc1f68b09042229fa610ca47147a290c10881e9105d307e18e81eb05ca0bd410588048d8b05c40b98c1e83770c7417282f50416305426384b5080610340b88173184207ac41b8c1d07d60d846928b0f1716008c001857100c2146c0dd81770dde0e3c3624c2182e205cc6108a4303d220dc60e8c2386c220140114c2182e205cc0d98d250046307440b4c1f838606cc28c8022906f05c40b98835106e008a60ecc1d07d60f9c5294c1d94b60fb45b7431d85ca0bd4105817102e6299418e802303662bd40f38804863b0b9417a820b14ca131c25a8361080a2dec18e8af503ce20dc1f48ba6982b05c40b981b50046146460a8a651832070c57a4c1983ce201a60ac4b5098e0d842028363182a07a429f88371832294c52b8037183a29843008563072a11ce2398454983b12d42638361080a07a441b8c190a3239b45394c1986c20fb41f58b6e982b14641b08c1503d620dc1f681c315b930560e18a42905f05c40b9882f105a008a2e0c1e914850c7628c81c28173137418e80b88b7716ec2e0852e981706dc0da822e885f34040208c0485b710bc248844883eb0d841b283fe83e307d416d81f08f0b32ec5ff8397198906760ce87848ad30c8c104419d8ad224d43cb819c894313942504c0589ca30120cec99f033a269a603c4d919e930161918ce28b87135c2e1478f89b21e3a5f5c64319c12b9e26b8ae695d70c5c68747a1862a06023ccc4ef065e192c3d045698f0a24d43cb856887c30cbc27783e08ad31e6418a856895d3154c0e147858f0a24d2573c6b31a1d147e28f8dde95cb133c1fb44318cee190c12a871d08612b860e882d293df136412c495188861e1a3d0c11b086b10d43d0818884b31ab412c494989b2345a278c4d309e122de199824906ad1c1e26e820889430c8c687444d899e11321b8c3dd07fd0c060f9826906e21c1a11fc301047e128416e83408b871abc68b45bd8b8616f429748a789da229a25fc327086112a619884be86df) (ReplayFast.packedGroup 6 0x149630e85790a4923ae2a9820303851f6e0b787db031a1fda343c687171d165e30e85470b2d22f60b7850a90bf018c14f480f898e12f46a24807898e12f46a2802e848f07f4574405780ae2e9a0bbc3af033903be17a82e502de05cc05880b50086081a045ce330e2d015e26384bd02ee104c403805714ca091c022836102ee2a3c17a817105da05cc3dd80691632008c0458b3f045e03ba045c80f048e015c5328045100e0efc0b9817106c201a4011851b02ee12f42638405082e07dc0458081178a124c1d88bb8901f091c40383bf03391f662bb86f48f7705c40b981b500ea008a123c4b5098e0ffc0bb8a8f00ae29946be803901a228a20bbc17715ea015c53284c7096a05cc3ec8b3f0f76078c407806f048e030c5bd83ff041e089c11080370a8a35f45e88b19007215ac5148053044b08946a4480f8fb22cfc3f38063100f039c51447e7898e12f40b980c3044e1042123c05714ca01141b087d9167e1eec0b8817300de030c0118405044e091c5e88e29178a17e441047d982ee015c53282f505ca08d43ebc2070f77131c0b784b502e602d4057804507fd05de02b8a65098e05c425a8173008605dc69287ba82ef05dc26384bd0826015c532804302de05cc3eb8b3f03f602ba3ebc06301d228a23ddc3ff1af905de034806f1452034454740cb897a09ac208405780ae0374514405781962a3c26384b5012e100c17a82e502de12f403187bb00ae089c208836302ee2dec1f487d9041a1f5a0a9c3a702a51f660b881730fb105de034803f0fce0efc28d81768e531ca40e2827308951f5e4be80a1121d1eee0b9806301851eb6299858e8e8305bc381c9a11226063c49c430f89a20c3c1fb41d780ea075a34dc4bd096a141a1bcc4c7097a105a06fc21112e903661448980818f00bc06f8a4b01b2031c507806314f5037e07280df01a627ec0318a3c84e300dc2a287030d3503be1088808805f09c41bc8a5b01de00bc13580c915091c0e6828d52878b0e6c1d38b6a86f300bc071802f04e203bc135870281df0f1426384b501de09c40da87e7080200bc17a817105ca05bc0b983790e82296c07e8363004600f4102890b014625f23a0c02f01de09c41e281b50fce1d0401d80e314c2294c1d387ac8e83131c0b884bd02e6008c362c36308210de60f186c506f21d02362c03d0d890de60da87e706f21eec1d38a6103ce2bc23ddc1b50fce0de40b881730d4a203c1b180230076038c3d6ca6114d228fc302855f0d2d0f1626380ef04e2015c25e85470af20f14208474194b6079c00143798fae294a138c2f505da05cc3a082710462030a138c74100ae00bc07787ad0f760b9417a820504e20de440348378f56062c3e3480f898e12f425a84c314ae079c36a43c5878a1662403c4c7097a12d4261840d14ae1b545c781e70e5e181437b86f90cea2dac5cd87e70c2220e23a0c7ad005e038c3a047e782e205cc1b0803f00451d063d6802f0e07035c51e42718e060b9417a87bb040a1eb4077802f00ae038c138468787222dda2e8c7ab0f8e062c3f2437980ae0b9417a87bb040a03bc2a383791b82183c6b48d4c84e30dfc26384bd148e290c1388d4d0ba229841e585c1082117461cd86870e8109c60b8817304e2294c2a8803f02ee008c1c78529087a1744534861114e509c62b88391087a29a46e08a610c0a09c2381c2e505ea1eec10287ad005e015c26384b506c2146429384010ba217c43818a53148e0e442b8843d14d237041388a608e070b9417a87bb040a015c26384b506c2100438187ac8faf079c56e47038a4e14642e8836106fe131c25e84110c221c0c5c347bb81de131c0b884bd02e606cc01e802306c6104c3d6817302e2349426384b5080206cc077803d00461eec01780e314a6291c1c8857100c205cc061820f0c551eee1b180ef05ca05bc1768a5716d60fa43eb87f502ea062c0c78aab0f76217c0b083508fb306cc01e80228f930bd417681730186103411847ad81de015c0b8816f05da05cc3ec81b30aa600f401181c50f921f9c0c5818f0f5a33f440747d994b603bc01782f505ca081400181e70fb205c40b98805100e008a3ecc16f007620dc55646a586fe03f2345c26312ed17062a3860f1a81129e2538b7307522e7a253c3ad07662dba22dc2050a290f560a6826111a90dde013802d14a50a0e2bc8594844b33c40e5414f8056009c521413d94320e5450a411f823e0ebc1da8b6e823f28741d38a1481df00bc60c80ee821f08b456940fd898e12f420840f180c20482077c9fb184200ba024c611147100be1418b3b005e01243358b24809300bc525817102de05cc02480ef023e2afc07889c102c22a840ba80fd00460d8c3ec845b165d03f60b787c681e3292c1418b3b009200bc087811f090612f4261847907120672077c02f05062cec02b80fd160603c4077411f82b61702024c02f05062cec0b8804902520a940774049805e012408f8483096a130c224811182e205bc25a84c30d4a044208fcabf05062cec017804902e205cc1b080230f5604f455084450cca2d1a087c3b11665012601782831676292c02b8049160603f607e83b70756283c01f8b2a81fb1594417848314960bd417284b50986197c5a580fd0b1e17c43328b47169e153c317868b0c72043c13a8449040a0dec28a40fd8ec2343408f85c08093))) (q (ReplayFast.packedGroup 6 0x672012c02906c6009c02b816f018e283c027838f07820eec50e8a25142a181429b80b10f76009402080431406281c0248a310a9e047c3b084510b1e28b42b085a31ada18bc51a411f9a1a1bc469f80e507ca078c05a40b1877628541e08a250a6e283c50e8605071e282c2b2850f0d2227fc3af8723081a01bc5058565071e283c0b88a2d0242084c02e81c90712162c502408f855e023a027c19d004e031c02b83870052013c08f8a24809f151c3744029804e015c014804f0162031c1c3813d033902c6027802900ae217c0178387033a0f145c5839516dd013e0278027144a00a402b84c7097a356401783870c3a0672014c04f098e12f41c7802907920b6c0588b3b171e0ddc58a84130197131c065437786ee05cc0308631151627ec061437780ce018c58a863115150b6e0038039005d02c616d80b0840705bc0b9820285b7015c0b78173100e080e10180ae8163201c1c784c7097a022c6ac80b0821f2dac584863114fd02c60b7817301620f9405781e3098e12f425a84c305b614dc05b86d50006158c372875f0222241c341810f08210b6e26384bd16d62dbc56e85630c0a14e42c7875f02861a0c4838b09045a104210fcb6b02662c220a7c4c7097a12d426186d515a604ce030862a816f00dc24b408b95ae2cac01b8132805300a4027802702de283c5128a1d0c0a127439240499b92099c16340298116009c0148a0b1432283c1c78057087a01245164029818e00a402b408b80ae022c033802f005300e4014408b809e009c0638a251432158c0da838f00ae05c40b7817307a60d8402283fd004602dc026844103c6080c5018a070066290a027c057098e12f4027860f0821013e013808b079a0f1c507814f009e15cc717805682b312440e6414f80ae151c141408b8116166a0a1cb6f01ae29fa088c00301ae29da072c0370a8a3522045c0570c1e03f2027ca19143a28b450a8a0b072210f2014c16f02e602bc2e480b0804f015c0728027071e170401480fc804f0444013802901d22e2a014c4a706c61eec01487c9043e0442014c0e500de015c0a18378804f0394045804f004e00a451f83770882297c0a7871b149e11143348a6c8117013c0158111011603a4001408b91d6015a027c6a5018e0dfc088805701ca151c25e85a30c1e05642e685cf07ca080c0278d9905b603a4587808b14510b6e0b9822d00da030a10fc0e90d0d013e03c80e9009d056625380c700ae05bc0b980b10b9602ba0a3c0171ae9044608881588267015c0b78173016202bc1f281e304062b5c2a2849682232ccc2538111165e051c07281330aea1b2c2024133818e039410f83c7165600b40888b2f028e131c25e8133070a104400a801700ae151c17284b50b46183c16d852f1a7a18bc2e685cf168e0f940f182030a822b5c24bcd531a0a35221c2c0c702222cbc0a38b33165e015426384bd01a229ec4838411041e08b43158b028267044426384bd082204445978055028e087c59986cb0266031c0688a7b045a241a099cb4b0ada05c45818467157e04cc2298497070a04a439d828702763792365cb4b01a229ec036806b1606119c55f421f822201e41e8821f018d0b6e26384bd0d3a0304209421f80ae129c10f415982222cbc0ce8147873a2cca088c11100de29ec0688b3282230d8c25387bb1606014c072805702e205bc0b9802f00461b2c70e81b316562b5c2a28a5310aa2cdc52b8111157e051c03e86d71a1a1bc438b8d4907ca28f2088cb3716660b9425e82ed096a04441a8850309f61d02088c4b5098604440ac8448822305c425a812b02220b6a52bc0e500ae00bc70e8b2b14a6067242acb0305da0bc4699828507822d2c15a8abf05262152529c3a9166527ee107862a894f129c4fd80fc948f27041ab49fb80ae050c072462b8ae218aa253c0e5094e27ec523468d8a8a1a32523c4c3096a001c0178045008211224fdc3c10339129e0728007005e011402b85470dd2129a072c07900ae031c072838f070e047c07280c700ae0e3c1c38b7707522e8a417c1b30086008a072c0e5167603a45d1421f87fa35f2072c21f01ca27ec06380e5043e291c1b1882f0f7601145b7482f81ca087c523882f02e205cc5298d2500062eac5998b0f0a72292a529c7c91656033c53f4a47843e0394523882f80de20ba523c21f01ca27ec5238537043e039459987c9019e29e45d58a4b80a60482523c21f01ca0d8c06387bb00822ccc55689fb1756157c2fd869693f71034417cb330d0f033c542421f81ca031c10f8687008a015c0b780e901a22cac53d840d1686157c2fc86910ec2343437889fb105e02d2343c21f018e1a1c02b816f02e603a4057882f1a0a27ea343cd7d018d087e07280c700ae05bc0b98025005a00ac014821f07fa0e1c05b83bb04062bb43438a9c843f23ac56e40e5818e039410f8b2e93f70f941fe8b331a7e2caa417c05703c6080c22a8ad68d9705bc0b989fa843f015402b816f02e627ec02b816f02e61b2c05880af07ca0ff459981e304062cac69f8ad70e62087c22a46cb8ac605bc0218ad7148e0114595882f0ac61b2a523c0b503c6290e22a8d511ae128f60f180b694530ff45b749fb804a00b40158b2b15ae0ff410180b68d3b168c34e86110bdd23ae02188ea9383151c712490f8096091a343c4450cca2bea30ec6871745) (q (ReplayFast.packedGroup 6 0x23a633088e8940f0eac1d88b70940b2ec4501c66116ad27fe3308b5293f72da43308be093d723e444a49e793ce0e6c1d38b6c93cf2e341ca8b70912b22545ac49cd8966130449649c5878606724d0cb1100c22e324b9c5030f4525be330865f16b1076e23681da926719fc33e81b306c21564297453b8a760f9c1b5492d8aae111a493c927160e2d4c2b286910c0a2d5a493c3630cfe131433e82f9097612cc0d9892704be14bc2be892d0cc22e12496c4510cc22f62493c5530aae249c2b28667163d249e1a4866717a924862b18565161923e6335865f16cd23a632c8b62912b19845e0487397222de41cb8a268f070c5c3c1487180b20844013c565004d217e26a8d1690ab0f74691429789ba0a5a417c065007639ba407c26104c6310a403c1fb0e7117de2b88d6e88e30fb401885f708e11e0e3598208882b1e0c20a471d862e1ac41474465865e229a218c67703ba1c7420243a18c821192058c02b074100ce01980b088130bd401285a905ca082a195c03708110ac619584308227044c15847ff8a321662008c46d002116ee1b181b50b75102e205827a8feb10fc13f41f78976131420b401180e607da003c011000e02ba3e4c5850a5d1eb60d987ac87af12741eb4281850235fa18dc4bb098a10420c2c31b03091eee1da872c8f5b06dc10347678aa617522ddc5850b751d0e2a4854d04f91d0636686708e6f06ac0cd889a8e3f138c1ff470387ba15b472284108877146c29485d482c3152c223415b8876351a079c16102b603ca369c0690d8f00f4041460d8abe163a26ec1ad033624ca231c7f50fd611343ff433b883e1832193c3270da6229a16dc4630831060e0c182979342066449c41838e3e0ddc0c1424f85f60a5c117418383061c7c26e87a105a5060e16d871f062a0cd41ab82db09f219ec38f8315066a05bc126833b049e060c26e46c18b1a0672287c5570c710c0e181850083071b040c144dd85b61c7c18a84dc87ef1ba41fb852e8033259c0c689268027006400980c287ef051c00e80c285b70b6c1fb89eb033225ca1fbc3f70f420b6c47c819312e50fde16d892d031a25ca16dc2db0e3e0c8c0c083f685b71cdc16d89e9033225c216dc73705b60fdc68c870285b71cdc3a083f70e06143c4d08199064e25042d9874312821b1c16d894c8e8714541298c9e8e831cdc4f3819912dd1cde1fb87a10e3f244c0c6893887ef23040c9893885b716cc16d42b386060fda12fc5811aad07be38282b304be07ba38bc7790b461b92388c5530b991ba600d80150185130e18484c28dcf16c41b746e58a2617ba371c5770a5d1b562a681c48d9733fc453411d80960472362c5490c711a9629c817a8d3b09fc023827c8d2b007400780ae8d2700e43884463894a118a287c50f138a09044f346878a9e173a28ec51d0b9d0a06020804305010f8e1f180b283e302942db81f08d0701ac09442198bba0862306c58d0c1904de0eb81368cd31604327463f8b06193a31bc4c1096611221b7c42704760cb42ee836e8c6315fc2f740b98d6202e2315c39517f5187612b82aa87130e242e2c4f708210026031800889bf15d4327412f80ca04ba26ec33506a9125e2a28037092d061626f8184882b0c0c20a417989ba05e2147c5c5051d183e0318082857b0af464b45e38c7e05a205fc0c1017d172e68485b88b830c6c6c2458b90e221cc297456d89b60ffa2b4c2310ad208ca2a1cce30a8636022b4c06d1c01150e02080b28a230d94362450f848608f44e64185821a061207fc04301fd0dde18d83768a0316c42138ced098716c457244b78e72070c01e83d8894f178c2f2852e892f10ac39b423f8b6608fa065c5710195022e1cd808a88cf15943d643a187421b8a0ffc39b03fd115e2b186e4885f0e9c2874405865a24820e4c3dd039102c62a180b087f30c8444a43f5876e12da1e8c0530e3d0f1e2798e5e829f13cc0a743c589aa0a6a1e0c0370e2d0ef62bd869c875b01843a1438580e618da1bcc3ad1c290dde26f876686eb135c474434180be115a16dc303068108a618b8ae6843f13942b4420380ea14420e5cd81085e02ca0e4c6e70801053e26a85008297105c483806f0821050e3d18bb4827b0fd41fc84c8823f01d41dd846b0a2104460298692821f0f741ba40cb877a379c2f440b782e205cc41740b184ce05ea045c06103fd013e01b8694804f08a40e54025804e013c50e8a0f004a035c4ff40778a6e0eac0904025804e013c03b806f14320094510806b140a01b45058571009a283c02b8a1d073210f40a58467145a1cec51a813b0af61d0c107869d147101de0128027009e288406384bd096a287428184fb00ee28541d2819d07a20f642bb805705ca0bb4523874080ef05c40b98361008a2074011404f85b6015c0b8816f02e6013c1c78077005e35f4057820307ca0ff40f1808b016e06d40118363019602c205bc2db02e605bc03b802f015e078c02b8d7d07fa0f94101804f071e02dc48387c9041e053c014821e816f01dc01782db00ae080c027838f1afa0ff4045817302de02bc0f183e50163050c014811080ef013c1c782db004a015c25e84c300d2019c031806508f2031c6be820307fa01dc0b9816f015e078c6be83e500ae080c0458029021d013e16d880f010500a62a280b6804b00a401282db00d20f0c0414049874e) (ReplayFast.packedGroup 6 0x407a8abf072e12cc260844f0aae0fd401881b3097619f4262867f072e0dfc2ab80e30922123c40989a3134e14bc21189a90bca1042071c3f50aae0dfc33f84c50cfa12ec177867b05e6038c31d81cd103626e43218999055a35b420841cd8c7619fc33e82ef0cf60bcc32086451056267415681439ada0c6a08cc9b70c8226ba071c557072e19fc33c80cf11d617540fe811914e2038c5a641198cfa19ec3878a650c9a2cf458b857b148d033e33d8bc70e1e0012018c67f0cf219ec2b186970be217e42e68bd716be2f4c35b8661054216940024001957e0e5c259867b09820d2413c8447019e000401883e91346205c4db836d092212643938d0d135e26c439187610c82050c0e681190ac610b40a941cd8cfe19f433c81b30a9a14bc2ba85910b9a00120a1c39708ae050c08cc67b179a2994328853f162d0006067834904f213042598447157e0dfc1cb867d0cf219ec08c8281000216a41f389a3136e0dac1e984910932127468689af0ec2190422b8a63179e2f3409886b7039a189222bc5630bfe1a42000c27902320a041cb85410e3209cc2a9874f14ce2f1c0fd8b410002115a2a0c2790a8204642e088eb154629422e0cb5f0cce2f1a2a0cbd511d629ba140c5370a822f2a08cc04706fe1b54084814305021c6c2a6839709760bbc33d82f309820f3434489ad1176061c24082af134a265408c864b159d0a062a68aaf11d603fc51580e91681050e2a683970cfe19f433c867b03660f9c4d18817136e124424c852f135e15d42c886410d6e2f82067c34904f213042598447008e2afc1cb82f30366050c5d2854d0e361b5457d85c117522c0c1f68a5d01fe2cd45788a1f019e0a045434b038cfe19f433c867b1346205c24c852f176a2ae62c886b682870d2413c8baf098212cc2238abf072e2ae45d48b03166a050c52e8af502c604c20a1c3ed134612640a18bb50cce0d3c5ab413183f604c2581cab91752158c13c8baf0a820e5c300858f00031d843af8d0d1a9e000257dc54d0cfe19e455a85cc95eb2afc1bf83970cf203fc0fd854d07a626ac4d185b712f504160df8131020a02d2578c04702c601fc03180d3150d28a60188a28957309e45d7867f0cf2154c2e6871916ae2ad43338ba4956b186c5da4aaf93fa299c12380e914992a8e3338a628a1b0dfc18d4349955e2a8c55f83970966130422786370aae14341a48ab295470f9c1f48ab511d62902286c67b134626dc24889af0e1e190455c43498cfe19e42b183491482054c2f885ff0b9a2ad21a4c537072e23ac07f8ab515460f9c286834895db15d451e4ae78cca2b9a574c4b30982111a573c66b16c51a6656482ab0d3105360a6807c8523353c33f867d102614bc2c18291161500062b780010db12b9633e867b0b060a8c3274add896613042274ad788be0a344cc4ad3855a352a555c67f0cf6088c3184719808e1c624b7c6590d8e2efa381c65917bd1b1e13c8636872f0e3c3638703011a25bc555839d072e2dc2555ca1f0722285a4b7c6c7071e1c0c046896f14362db41d48b8c8e072aac1c784bb157e1ce449985730b3617243814abf898a12cc20088eb07fd2aae55586c712de2ab65138b91073a2e92555c96f0d8e2a9a50eca1d14360e5450b4aa79aba287c1d18b8c8d8f1b1c03184bb12de13142094aa19542023220dc4bb098a106a547cb9116f20e445d2499385120cfc4c946c7871e1b1a542c3b107322e424b7c38f12de1b4c54741c585ee0b9c0df81c50aa6082a4c3c213130d25be5428a7f071e25bc5bc808d154229fc5214aa1898a12cc4878807080525be54283b5076e295c55086610cb225bc1fa8bae954312ec1b181b3096619fc26282f90ab2097c5d84a578cfa19ec5ba8a9d14ae2e1254ec6610cb22d4c1fa8b828b7316842f985b8951f2a1450b84bb06c606cc259867f098a0be42ac825f146e29fc5138a1f0762288c21f8a8b8cb228ca542ca85074e0ebc1c786d3143d29e65178a0d05ee0bbc1188a7914210b560d8862d05260b5409d81ce950b29fc53d8a27071e1b4a53fc1b30a9a1b8a53dc3a9174929e61098980944319f433d858114410c76738831d040528c65188b630cca2d6253bcb5d16a62a942ff869694e700b432947c98cfe19f41b187c894db2d4c5bc866717051fd622087f494d3198c5db4a658cfa19ec2c1864c94bf297c58983f5163e298432c8b2094c319f433d8a5694bf0d8c33f84c505f212ec25981b30cbe2c8412f85570cca2c7a334c67d0cf619a252dca1f0762288a52bc58108d61932529cb830cca2dd2287c5370a1d17861d78b708a1f0ebc70c417d966a05f42f08bad171a103454343f58cfa19e428741ff9266014c59881ff169235e41fa41ff8a6a19645a6857b168a07fc59a43f5888a10fc55183f51671143e13a850e949f15f45c84a47887a2f22521cb3d01d22e9251fc0db167928f633e867b0c9a193c22982870d0928e63208be08d0b1a142fb489388de1932371c67f0cfa0d8c3714043808607ec4494a358cfe131417c84bb09662e145b6836304bd28c63358667177d28b6330800492df19644b7843f16c528a61f68d52944311ac32b4a1d87460ebc5b64a1997120e5c51d4a1585ce0bbc33c867b141f0d4435c44df8cfa19ec26f4a07940e2dd41d38ba094172d641cf8b5491d323a45b3866717b9))))) (q (q (q (ReplayFast.packedGroup 6 0x108c4fe85f10abe054a211c36304e62afc33f867d036623ac2a9814d0a5e17c42ae857d02a629aa1fac3630cfe19f40d98b7d1702154c2be852e846708cc1b18abf0cfa06cc36383f50cca197c5ea8bdd029a091c2c085bc87eb0d8c33f84c505f212ec25981b317762efc2a9865904be2f02119c397138907ee01a836304e62afc33f82f70cfa0bbc0d98bc716f223ac2a9803114c61f242978b3d07d22c5c2be8bc9046206fe1098984806b0d8c1cb867f0cfa12cc26081b3006a07ec0df8bc90afa14bc2ab89c5088d06fe1cb81bf170227140d9867d0cfe0d8c2be852f0aae294a0dfc03d05de0bcc0df8e7106be08ca1e6c5db071b08840fb435f80d20f0c04c80851b5e059c1574233836606fc4e687c8837f09cc1f385ff0b520d8c55f83970cfe19f40d98233037e15f4297855706be2c7c1c6866516250e3603484b309820f0c1c5c09d089d0db60b3808486bf15942ff85330b1e1d84686840d0a762d2406b8a96846708cc1398abf01aa038454a804314d508ce0d9867d0cfe0d8c2be836d0a5d07ee01a83630cfe19f40d98a27145e15f4297855703d728cc0e1c6590cca28dc5308a22806b09cc2fa8035144e285c2af81c3142207ac0a989fc83d7176455f804303ed070e1398035142e0f9c2fa85d90b522afc11a81bf8c4a26ca01ac2730bea17642d48abf072e06cc01e81bf006a08d431281c307ce26ca0e1c2350a6601a42fa85d906c60bdc17382ef0966070c08082331502075c4388b0a820302446bf807f0046040467141c3846a16a417b82e7041629541f581eb139100d636980350aae130425983c3088d00d60df803d04e617d42ec85a906c62afc1cb867f0cfa06cc29781c3006a07ec596862507ce0e2c4f64035800206cc13c803d0386078c25d8363036612cc33f84c505f2097c299806904e60f9c2dc876b0df219d43298a71006a197c4b78a41078602720dfc03d04e617d42d085a9072e2de429e83e706be2cf41b681c301fe078c0df8a6286db155c57483c30da50d7e2ec8abf072e12cc26082350c4a27b41e1892d072e2afc4f682350bb20bbc0d987c9096e2c5c2ce821313a50d262ae85730aea15e45ca8b99161a168431681b10ead0a46029802685032f5432c8a61000909e654e8a3484e700045c68a7f174a07f40008b8d14fe2e941b1867f098a0be425d84b30366155c12f83f51409091e33f86790ecd07f65d781c58cb219945d88a61174106fe2e58a2882b3131425d8340826307ec09881bf19ea02d20a6c67f0cf21c42082c5730bde089c209405b898a3622018c67f0cf2154c0fe85d4800300045b8803101d62cb2023c05b0db100c6000803114aa23ac5be81591552011c55f81fb020a2bd2018c00100622de40ac8aa9008e2dc455f837f029a2cb41238b7d07d617fc4d98b890c320c6a0a6c097006200040ac8aa904f2011c11a81c504e629b2018c001157e19fc33c854d00622df40a685cc82b3000455f837f0cfe19e40ac8b7d0aa6173418d86111711056607a800116e22afc1cb867f0cfa19e433d81b30b5200c45bc85630a6617fc2c7875f02b2204c4d589a3135216dc1f5897b14aa07ec3128349052235b45c2828116150d2625984c10de50566000803116f2158c1cb8b7106fe0f4c0ac85130aae0d245c2835f147a2c2a1afcb8316f203d40a8866714ed0d26000803116f214cc2b1839716e217fc2c7875f157e0dfc26284bb0cf219ec140850d16160d06135841282b300c40008b7902b20a0e54e8b848503353c391835f036237942fb86490c961d5c4df85af136d0566000803116f214cc5b8867f0cfa06cc0ac852f0b0615ec585808b170105661bf8031079e00045bc8b710bfe16a455f867d102e208c1f58a5501fe18a40ac86248063000455f83970cfe19f433c81b30a9a0a040a68031170a15d42978827102e16c4411428186fe19fc33e88130a5e07362b9831a806306cc1cb80010a9a05345b88abf06fe19ec01883eb14aa03fc5968603137a0a0c32186410d0a2c2a0a6c37f1712046630a831a806318ec33f867d097619e433d84c1102e04642978477092a2ae45c44001957e0d7c1cb867f0cfa19e433d81b3000200d4018853d039a15340a683e7134626d440b8815136e354c29787270aba15cc2ba8591136617d42d58bd90c7a1d5a0a6c1cd0a9a00c429e8001006a03d41cb82810c6e15bc1fa87270e622d5c6a7838d029a287c01e83cd1b5e061c56183411761053602a814c850303d456e41cd800203d425984c10de600c429e8001006a2afc1af83970cfe19f433c867b036607341408ba507ce26d440b8815136e354c4d985ab0a5e1c9c2fa855d0e462f243ab8d6d0af62c5c5e686471bc90a060e68031157e0a041f385ff13650a062b180310a7a000401a8abf06be0e5c33f867d0cf219ec0d9834901fe0a0452e85f307da28a45d689b5102e20544db87270b5614bc3ab857b0c7a2ec21a4c563006200041cb8b350c021a5a0e6c001072e17c40e685f1006214f40008035157e0dfc1cb867d03662e941f389a3102e354c1e9872b007a1da40e181e31c7e129c5e442818a7a158c2c787611a1a194c5148a5c8063000455f83970cfe19e40188ba90aa617342f88ab5174a07362b186968063000407a80310c6d038e33f867d0cf206cc475855314c614bc2c885cc8063) (q (ReplayFast.packedGroup 6 0x2cd45c68baf16222e945d6853501e100c6000811d05ce0bcc01a8031079210fc2208def04fd00c60008933006216040824043977619ac5af4031808600c447c8043112a00c601a80010ab212cc2608030808700d400085590966130402583c9008600c61ad8030808700d4000804b0796010c5e3890f167a0f245db80ff172224cc2ac8361072e19fc33e8b5d029a050c58b404b806a03fc02180011266047439c804b072e0bbc179808d1542048404f8b9317222cc45aa85c90ae615d42bc8b9517320ab458685fd0516278204fc4c50976033c084809e819f0b9c25d82f3098209fc21f81590aea166c23b85c9019e2d7c3318bba82b32d7459e8bb7029a2c5c2c18663179905366d9843d179a15ec5e441218002023401a80ff0ab2012c26284bb09820d6c38c81e102ce027e6ac8084806b0564000809f008600d45c9890f024100d60a68001030a2a841dd8034830b04840acc001023a053413a809f143628cc53f81c3144d053604f8001126615641b0867f098a0be425d82ef09660bcc0d9814d02b2286c50987c904be15f450682ad146e0a2c53c41598242053604f8043000215641b0867f098a0be425d84b30366243c5c98b5f14fe097c0ac409f8086000404f890f029a28aa0acca2d178d05360218001100e243c06e8a66813f0dfc33f800106c219f42ac8143000224cc04f812106fe0734513409f872e027c0908a11141a10f45174121808603a406e8b4111d6293204fc09f024203a4582412180020dfc1cb80e903fd027e00089330af6047451b8661142609d45454043800224cc2ae8559072e131425d81b30b52039c021809f0242289c2ff8533029a286c208857f04a228320a6ca1105ee0bbc3e4857d141a18945178231130d048600087390b520bdc17380430416048407f80011266131425d84130bd604c6031890682430c6c07fc001077e1b4a04fc001007a24ca021c001126600f40008aa1097612cc2e9800101ce2a8402180ff006a027c49986790cf61adc18d857b01c503fe33c867b07921adc51d404380020474403818515421ce41258043093212742d3404380021ce4125809f0b52131425d84b301fe0d0402140ff8002027c49980ff020b15ec18d4101897612cc4b940ff8002027c499855906c219f40d984a70b0d038e4fd8bce813f000455080e70ab20d8433f84c505f212ec25981b304be0eec1df8a23006a23e4513404392e6188a01eca7f039900d60008559009612cc260872880631c64225402d85ee0b9c10581850496169a000c03d005a075c03a83cd007a29fc01a8273006206cc01e802d0f92155c0008a7f006a01e41398abf072e010c1f380e91692268c32c83d914c22d32021c1b3007a00b43e4855714fe29b401e802d1ce20a8c141402d800200f453f803504e60e5c01680310bfe14cc0218b2d161621c40298a81024210345c0404384e600041cb8035007a29fc01680310bfe29cc686876108ce2c1452f8926806303a459e402d805a00f453f803504e62afc06880dd151a010c531402d800200d41398abf072e19fc33d85ff0a6600b4585846705221d7c107872300620fac52a80ff0086144c54083d1170217bc30c8b88806300f453f803500f22afc1cb89a307b2120c52b402d872e00d400082730bfe29cc686876108ce0f9c55f89b30d22157c59186191639000601a8273157e00b40008b7d07d2299c0748b41008603445484001805a00f453f8363006a09cc55f83970cfa06cc47585530062053412385bd0f9215f400083e914c629ac5268a490a6e292a000c1b3007a154c53f800104f22de2016c03d157e0bdc17781b3005a2df41fa8553006217643e48b2d046206fc585402d813e00f453f8363006a2afc0168bc7006228fc071402d806a00b403c803d14fe09cc04f83d9157e0e5c33d85371a7e1c9c68687230ec226dc080814d084617c43064101807a00d40808b1b0aca014c17582870c8628840024101807a06cc3e485570501027e55f8397134500f601a807904e62afc000839716da00f41e98101172623ac04f8a58820300045b6803d04e600d403c83d3157e0e5c070c3e7134500f601a800116da00b41398abf072e06cc2a680e1172614f41f38d530e561da401e81e3020a2e5408085f10f2104162fa8e3e807b00045b6827301c22e4c1f38035005a0e5c29e8d530e4e1c8c2a6835d0cfe19f40d981c108fa003c29785750af20d245cc8b0d172e38b413a8b54806b09cc55f8001036600d42a68a7f16da00f40708b9307ce0c6c080c67f0cfa15cc297886b0c2a2e72070c00114fe2afc0a6861b173900f6000803514fe00f45988273157e17c4301814d172500f601a800114fe286c3a581e316da15341398abf072e19fc26284bb0cf606cc01880ff1726296429e83e714521cac3b4803d0be217d40828b94807b19fc33e8e3f172a15cc30b886b0a5d00d61398001006a286c01e80e114b1032626284bb1ab100f6064803d157e12cc09840c984e600045b68b9104662e4c1f3803d157e0e5c17384b303662cc40648a5902b22c3421788171506018c080415982b20c6a064c5ff0a6e11c406481fb172a09ac541423380022db41398abf072e23ac018814d14b22cc42f886751a1a1d840648a8303f609ac2288b9483f724840a9403584e62afc01a81fb046628ac50b88eb029a) (ReplayFast.packedGroup 6 0x7ea0e3cbcf16d2199c5ef411396d22f0c0e68113164606d40e387c90116073c2a3847f0b36179c31341cf807a2f0a0e3cbc3173a06740e0c00f036a19fc33e839f07262f3c5c485790a9614ba089cbc316d207045688113173a054c065411385de0bcc0e382ab0cd22b440e38bc316d212ec2608be108f6117408941c197862da40e08165039907065b4808b16a22f0c0e382e705de0d4c17b8b9d039e07045ed82310426054c19f89ce839f2f0c5b481cd8cc62f820e0c57b147a054e1cc8bb4812b144c326408b96d202540e68bcf13f6003c5da867f0cfa022c59181b50d261bec2c1852f14ea07045ed85510abe17e40a98b888117022c3358bc281170004580853901322e740458bdb0af628f20e6c00f012a2da433f867d096613040e78b23102207640e68be10aea14bc2a48160839b2c8c5b481cd173a07645768be083b30bbc179863b15a5073e3498525038107365b482ef05e60a1404c8ad1055e2f841468994812b2ed45b484c505de12cc17981cd012a2e241d2839117862e7414280990b2e2b441578be117ae0ffc14683e7132d02565da81cd007e073c5e18399012a2e720e7c54b16d2000458082e705de0bcc220843f0436061c13d880f15a20abc5f0828d131107365e7839b07622e745e1809913f5070e1d4819c83832f5c5da800116020bdc26282e70966100c53a820d07d607b44e341bf8cf219ec35c4105820a22e416088b4820b0b0c162898a816f003c05b802e81ff002c6d3400f801e03fc082881e834308ec1968788831f321c10b8ca082b70cb42184143862a12a209dc3210339048e000800303d22cd2010c2f7004100761cd83b517e9003e00780ff103e007426c8771024504ce67f844c824707840e680ff0f2e207a00ec00f01fe207c00e81218d6a1df200ec0ff103e1a3c24d801c81ff06b413c82810f4209fa056c44304f5027e29b80370d9101fe34f836a80bf087c2218c04803b063c0d087c4801f09d4007401786261db2007c36506c60074007841309e6207c00b819b0ff5003e00785270a320d941b0840f02461c7c11985ce803b005c00780ad037d005e00785210a4e17bc107851906c60d9400b84f309aa048420985a9045a089c01283670cf2173c0f1801d01d600041b1836116622b64596849716090076000836306c22c444d08b71171a000c2b880370a8a089200bc00f0bb2207c00b819b1005005e21684e90502066c1b0836509c6100404b871f0b5202b400b87eb0eea090438283f105ba0b640f9401786ca0d8438f80ad0b521fac1208608801f027c1b18017001e0d8400e805f01fe127c03f83d281ff067400b800f010609c4210842b10d5017e28c85210932164a010c001040d0076151881f0506008400e881f0a4e14842f7820f013e17641b186b7198e333c2b1805f19aa03fc11581331919017e1b18cc7041e14841b2852b0c9a193c22984f708de0a1c1c0841318aa1cec116805f0276073c64640ff97662ed413584830a320d9429586590cc2334c655863902b609b42738319038213f2010c01d103e008407f86b706c60d8465e8cc7072a333a010c429083a21aa00ec5210a4e17bc0a184ad09e6207c20784bd0cf20084295801d05020c8c602854303be070c35f8333048a096c12782fb04de07620e1c75d05f1050e33c85210a4e17bc1b18365082608cc11381c306ce135c0a14321943a21ca0e0c7510ea633ac3c6846307c2070443f40ad86ca0d8427180ad08010be60d682788547148428c859482b309140ac41438502207a091c5270a320d941b086950802048c27085ce813f027c0a14283885a10944354281834e066c3e2427f833606ac3d4427983361fca13ac4f906c6005c1b2801d0bda1042138c36306c209c43c2839504e70e8c5fb427186c60d8465980f1198909ae26684cb10d9097e19882d284af0c843b942518d62091e2e38aea82d7079c0b542338cf205bc27283668417095c16481ff86620aaa0d0c18f0fe606843d441fb858e16b20c7c18f0f72062c3ea418f832a063c3d241f589aa247a0f0c19303521fca0e6c7a903321ee20e1c017001e35f401741c190de113441e41bf8ff606343ef4143828606720acc3331ab505161f28372828705140df814302b106fe0a283a507560e4c1c785210a320d8c2cc8cc4830b1364282415986c60d840ac8cb7076232ca0acc39f073232ea0a6c1e901c905161c785210a320d8c0a2814d0b3233220a6c363028a0d8465a83a7198505161c785210a3216641b0814519720e54666414587360e4465f4143871e14843ff409f8a3214841b18361013d048626a81f4820b13cc28840ff871e148428c859281e30ebc315409f8b2a0f3a028c051013d033e29c858e813f00ac0a2807c811b0fa4138404b8b461b942e6403189ae1e0a016c58108d10006016803117420004499811d011a2d5c13a8baf0cca196c025408d8cc619ac025cbb10aea2e9201ecb690cd62f3a01ac66715ce2efa016c02d0002047417382f30fe900b601880011266047413a802d0b06357c0008933005a15e401a402d80620004499802d007a2e92016c02d006200045d8811d04ea19645d7403580622e92016c001023a09d401a89330aea1604000890f100e00c408e87390cf219ec55083c907ae126401686b7176900d600089330af615d42c08031072e))) (q (ReplayFast.packedGroup 6 0xf9c4e381e915fe2b9456a408b97622b94588407f874e279c5038a61176101c6319800105ee08d41738207007a0adc33d8af3174a07a41f38603138e27244e583a50c4a19cc2ec877f19d60f8449f406f896613141ff800105ee08d4173820700de0e9c4f38a07075e287c034816700e20fb403aca5d00720212038c235024625f2037c6010a7a0004036800307ce01fa036c6010a7a00dc0f48472809f00045d48af7178e18142a283a7009e15842b2800515ca2c6a027c691009b013c3b0403d801e00cc33f867d007a06d42bc8ae50a5e166c4e08dab0a62152c30a8621009a01bc036807500e22dc40748a1680eb003c33e867f036a14bc2988ae501d62ea45d78bb10c5a2eb40008003035e0d742d085670eae1bbc0a640718966130404d844e80df000459a8ad9168a2d045968b49169a06bc01b85a107ce0d742b38074809b00cc2cd861503ed00f601980710bbe15dc25984c100de298417982ef050a0ad42bb800105ee0b9c72286e1138236ac2cc8569040e14c4045803d15f22b5457b8aff157a2b7c57e82130ad6168402e835d05a900f625984c507fe0bcc17782b50cf600f45888b2116362c2c0f483e71396190c4e1403d809a00f414980eb176100f6566803d159501364c0897904260132045c001160a2cd45a08ad9168a2d345968b49036215ac2d083e7006e0d7403ac62d03760b3a038c03300c704642cd404d80022be40f48bd2807b084c0f48974806701c40318b9d006602b40268bcf00c62e74038809d0a9612ec33d84c1030e2f8403a8ad10902117c4dc403380e201345e78063173a00f425d84c1006615d426f808b054a031423c403380e2018c5ce84bb098200cc23b8481013a01d610d8a3b073a2ed2019c063173a01345e7807100ea2f8401980b117860bbc179864313320ad42bc80c58dea0272058cad117c20bbc17981c116460ad41498998806701c40268bcf00c62e7401e80c51646190c6f286fd0de200cc056c153178500ce0388063173a00cc04ecb8907222ed2019c00100662c0203ac04d179e114c045807517c100ce21f844117be00cc55d408b8cfa19ec2ba864c80eb01345e78063173a01c422c8bc3176a0c6c1c885730dea2e22038c67b00e2114c03a8b2314ca28e44d64075801e01345e7807517b615cc038845300c62e740008b010cfe19f433d8811135a14bc298854b1712013c37e8de5050e192c32b8be080eb018c2ec831a80e3018c18d800f134a01345e78063173a00f40008b010cfe19f425d84c10ae6204429785310a962e2402787350bee2c8c0628ae5090101360268071147637bc01e407180c62e741d1819c80c701c45e1807500c61f645e7406380e22f0c03a806317c210fc3814075833a2e2403a8bcf074e2ed203acb8900ea28ec1d48bb480eb15dc0388bc309661304034809d0dfd01c60388b8900ea0e945da4075801e018c5f0865f179e15dc33f867d00ea204429740758a92196c5ef407180c62f84722865f179d018e0318bcf14c2160425984c100df39146d5844680c72984026cbc3033a0ec45da403d809a2da401e84df17c219743318bdf015a2f0a01ecb69000219f417386790cf60bcc5e7803d0cce27ec5e18bdf0c9e144c0e6404d80de01c45ce8203009a2f3c01e89fb08d62f0a026c06f036a01c45ce87c90b0a01345b480011602018c51d802b05de0bcc2a4854b17be2e2438a86f70df20de45e18d3300220aba038c00f00de06d433f867d00ea2f3c2bc80710a5d01d61bf806f16d200045808063147600ac33e84bb05de19ec17984c1074614e403a8ad1055e014436b86f10956071c0bd407580de0aa44fd406f850e2da40008b0100c628ec01582ef0cf60bcc59182ad055605945ce8de50dfa1c043788db10e2a02c45ef8bc3038e11bc0bd870f0a722f3a026cb6900022c040318a3b00560bbc33d82f3009a0a1c037807516460aac0938073173a379437e87010de236c438a80b117be2f0c38781c70d4a2f3a03ac04d00c628ec33f867d00da01d40e981d115362e740a38071179e0e8c4c180bd126901c65b480011602018c17382f30a92152c3a18bdf1432098c4c6406f85de0bcc1568071055d01365b484bb0982013403a8071173a2b440378be109022b5a037c67d0cf618fa026c04d17c201bc3348b9c80df2c8c5b484c509760dfc2b8806f0e0217a46a18ad080df2c8c2b8804d17c22da40008b0100c628ec015867d0cf636c437c80b1178601bc5ef87150dde1c8c1d685e915a201ac2378a9b0cae085c2bd8bda80df10fc26f8b890a1e2f3a026cb23009a2da40008b0100c628ec015828b1af61bf438086f107061c545ef806f00e62e740458de280df2da40008b0100c628ec0158b23009a35ec37e86f10e2a2f7c38083831b622b44028808b00de2e72045ca3b053a286421f8bc280df01bc54d80d11769018e5b482f705de0bcc0458b5101c6018c0338065153608bc5918ad10556084406c40e38226038c0e784b3098202b40ef8e1b0715077e33e82ef0cf60bcc15682ab0aea224a056c0010cfa0b9c33c82f30159073e071811300020b9c33e867905e6073c056c0ad0d89073e26f8be116d219745ef40e396d2044c0e380e2839b02b46c841c780022c04131826117be110c55d40e3979e044c0718099173a00045808539038e10fc5c48037072a) (q (ReplayFast.packedGroup 6 0xe458b861d1325012e33e82ef0cf60bcc0108b790072013c58b8b5d05de0bcc5e6803d855a057a01cc2ef05e6080c5d283a5176e11b418e4021967a0004579802112ee07a40f3803c8057290c513400b80022bcc0148b5d0016289c0158039162e014c025804d00aa2f346bd86fd0de21c545e58ba507660ea45db843f16f1015633e82ef0cf60bcc027c1650b020aac327404b8052002c01c8b1716ba0bbc17981d9179a012c0b28698809700a45ae800b00722c5c0008af3144e014c0158e03172100e60ce8a27007201340258a7b16f1012e17782f3174a0ecc0688bb7151a047c110808e80732d7401c8165040611b45348bcc807300045798a2700562d745c88055009a00e409a807d0dae343437887151796012c5bc85451c31012e000867d05ce19e417984450aaa09ec31c4039809a289c09d800115e62d7417382f30072111413e8bcb04c623540aa8441176d00e60008af316ba0b9c179827b07aa2aca005c0290072013c00586fb07f6012c01f805b0339002e0008af316ba2c5c174800b007600fc5598b790d1a1bbc3918d4f00ba04bc0408bcd1af601843318b9103b62eda040c45302ca11bc5c88bb7072617da02ecb1705de0bcc14382ad1bca05945c8404f80720004579802916ba0b9c17782f31592013c12e827d04f6111401d8b7907f6151401b82ab162e01740bd86ef0e4635ec0438bcd0cd22e42027cac900720004579802916ba013c131826117962acc222803b16f20fec58b808100d22e442218bb70726032a027c0390052022c37d804e81172b245ae82ef05e60aac58b82890282234203cc6fb009500e60148ba500022bcc5ae82e709760bbc25982f30072055c0ae827b1566338c5db850304c213ec4ee891b150a05d40b28a63179a1a4c58b82ad0516275201cc03300522e940008af316ba131417384b305e601e430f8619178e07dc307803b007e00e413d8ab319c62de41ff8a6304c205d41f3891880f312ec0ce8029174a00045798b5d05ce12cc179808b16f201e45db850302d213ec222827d1796098c21589de80f300a425d819d01162de401f8ba500022bcc5ae84c505ce12cc179816304f62acc671826100f2183c209407989062b2403c8b5d05de19e433d82f306fe02641dc8bcd055e1cf439f828d19d61e344a389db13ae276448b83e10bea0c3a045cac9174a00045798b5d05ce0bbc1798369074a016c5db809902c62f34157827b15660a34130842b13ad00f65318387178d009e10b8059004d00a60ce803d00522e940458def01ce289a045cba5176e0e941d98a8516f2289c03486da805300a4019808b013a2cd41d88b38813b0d3c080408b9bde022c21f809b81360ed41d38a168137178450f408b954e07ac1da81fc80eb296c1da83b71741016e4f38a8e809f012c18d404d954e2ab2025c38d03ad00a602584c50976351401486db009708d40148021007a0134027804b154e25ea027c00100b60e1c027800314120374522404f83ce013c52e405b846a01bc074807e809b00a401e80330002013402d807f00ea2bcc0f48bc680ff000450481e9145501d611a8033007a00a4026805b00e201be0918ba880b70dfc11a8001009601bc0018a1f0056016c22a406f809608d4010804d0c0a01bc206862512fd01be0258235004203a40378a01046a0bdc177822f01be2832037c00f03ee19fc33e8d6d0aaa07aa02dc6ef0e46016c58881b50f92155403f405b80a605f2026c235004219fc33e86790aa20e1c2e785d50c2216ec025804d143e036c52e404d846a0bdc1778231009a00045068ad5163a1eec524404d8002013402d8a0901b6291202dc1e7009f03a44fe404d92f625d41da8213145d012e0258ba48043000417b82e7040a0e1c010404b81d2289a014c03d00522de45d2819d07520e945138def176d00a6027823500660004075800316e215140148bad009a08d4000800300522eb40258b7113ce281c1d78a1f00d2059c02d872f00e9016e00080030a8a00dc33f86790dee1be40e28baf0a9e05142ea404b8002000c5b88037046a0bdc17381e3040a1154378876108a2279c50383af143e00e4034836c80532dc400080030cfe19e433d861100b6287c1d7802903c6145438b868707ca083c5d783c10e4e1c8c088806e80530ebc3088001000600dc33f86790cf600a422a83e50dde012c2e68723041e153c088807f975e01be32c808a80b701fc33f82ef0cf201bc02d851b18161de42e6840d03c60f944f3802880ff000417b84c505ce12cc33c840108b5016e03f82f709760bbc17984c1007201bc04d805b045e16141018151095e38041af847a8137003c01c82f309820244079808080ff01a4064404d809a1142038c3b5033901be33f84bb0cf219ec2f7804b0afa04c46cc404f809e03ac5b8404f896613141ff803d0002013c037855b00e201fc04d8003175e01b40e289e68137003c03f8601046a000433f867d07ce0e9c4f6806d10d2189457e852f0af6196457f407f801e000417b823505ce081c33f867d15e62e940f483e70c06271c4e4883507221894527852e80e3003c25984c507fe000417b823505ce081c33f867d0aba14bc0388af3174a07a41f3883480e306d42b0856500fe2c441f3886880df00f402784b3098a0ffc00082f7046a0b9c103807100de15842b2807f0116) (ReplayFast.packedGroup 6 0x320a034c357009f00cc0db81b9009e0bec0b787e50f8e209440281910b66207435a8820809f0d2c18a87c7104a20142d988210caa00e640e81910fc900ce0128cfb05fa0c4418a80330696013c0344033862a0c4417e806f10161f1c01c83590596209440684d1037a1e2c16f87e5032200cc40e84f1103101be18a85d080db068c3e3406986b214a428d81b5036e14b440588250c7218d46448c93195a173c30882311962084c404404f8a52148c28d81b50a5a06e43e3880b104a201418787950da201a416182bb0b9e1eac40686ab009e04941564069904a1344405851b0a5a06cc31a8639193631fc130816a80cf1ad442f4063909e18d443c4061909a18d443a405d83261fe202ac31f0165012e02580550fe1016e294851b0dd60c7c2e687ac80b308f4121883880ab06943e1405380a606343fe85b30fd1014e3f085b30f9501463fc818d0fb9013e0da81b903fd0136006801b115a0a3c059404b833206343e94047822a2b02021c16f0cf20c8c67d403f906218d441d403d8f6618d43df403b901600e631a8824806b201405087c68067046c15d8645065233ca016c4f50d5a0cd4126402b8c6a0b0420a40298fce0a7a007c0910082003a013c5a30afa002a007c00f0e91008e00780be8023003c19c400b801e14ba001c00f004500060148003004e00440ce800105ce0bbc33d82f3005a00cc0b2846d055a076c04d844104f610fc0158989001626444c783b50c962ec2019c02d05de0bcc1558a21006610fc01a8bb1074e2e1201ac035074e280a01ac43f13fd00ce01682ef05e60aac51088e8805b0bcc553858900b610fc01f82ef1b5e0aac474867b0ca2124c0444011833a00b40148003004e00cc2c4801100b600fc03382ef05e60214033815d007100ce0148003004e0044553402d8052000c0138011006a2a9c0148027005a00a4019802705ce0bbc1a887a3133e126c3b74035806600a40138003033a1624008805b007e019c01682e705de0d443d1849b010900b600882230442106a008c2f305de1614008831c804f000c014867f004e06d401a89eb146200b4021403988fe0abc0ea4035806a009c0da80030052000401d8aef16b22dd402187c900721b5c3b089eb02ca2b140288a2300f22ce42288bbd081a2e8406b8a888073000457780370a723434378817b0072153c01e403b804e000c014803b008719f425d867b098212ac4f5403b800600a4000803b0cd62b6a01dc027006a000c0148033007606d43e4866b0a622d4c01b8043008e187c30c8b5f16ae2d841f3855f0d91011e01b80430a6219e44f88aab16c2157c33286910d922d8c3b0854f0de22d7c2db80e4808717c45558b610be619945af854f16c500ee0138035000600a4019867f0cf600ec5a98b290086012c02385f10bf618c45b0404796522d4c026804f16c2011c3968a50809f2ca45a9800105ee131417384b30c222d5c5af820707fe07a41f389c6809b19fc33d863113a22d8410a855f0e5a29f43618a5080972ca417382ef096619e433d8b570c0a023452880470bce0132023cb6103ee157c36140439652284c0748b56807719ac00140358052000c01380350c6628c201ac1b5006a2d645058b6307561f242aa8b52806b19ac5df8a07001e06d433f867d0aaa14bc2c189ea804f000c01d8075004e000c0148001007619ec33c803305ce0bbc17989eb1462010c01a8a0e8087111413d8d8e806b17c401a866b14462ce40748ba0806b27ac0008b5915b62ca45098b0716a614e4148856500a601dc036820f16c20ef40214027800600a4000803b0066011c02585f10c3e1864021803516b22b6c5098b0716ae2b9c013846701ba111453e876114a22d4c68686f100820caa01ac043098a12cc01a866b088a2e845ba83ff01c1012e01986790cf61adc25d84b30a05011e01480010095009e2b280cf0ebe353c391853900b2009c1758b6105160a240238bd9159a05945ca403b8052000c0ce8a07007e013c222808300d200ea027c03f0bc60222025c2e705e609ec4c6804b005501361a8891f0d79012e33e84b30cf2130431c8555089100f65dd8653174100ee01a8a0a80732d641318bbe801728dc50982ef05e600f45064003801600cc370800b005200cc00082f7098a19f417384b30cf200ec02686c50096285430d82070072013c02a802b08820ffc02e800316ae098c5d7405d80ba01841d48b5304c62e0a030c679135625ec31a81e917a901760008adf15ee0ea4070405580020bdc1738207131a25dc03783a9073a01540f48adf1c8a2b8a02acb7d1c8a2e4a01cc03914222cd44c683a9073a2cb47228b30809f00045098a0900fe1a2c519404b806600a426086790cfa013436284b302c2012a026c2e705e61d0c025c04b0dc6018a025c5230b3100ee005803300520bbc1738351037e19e433d86bb02320a8436e403980022ca456c8263169100ae000802b15b62bf41328a9e80572adc1318267154900862a3861b0b9d002e014800b00422de4015819c804300045ae82e705e600e4205802080730004579826304c22f2c2228ab2805700ac1b4805a805700ac0008af316ba2cf417382ef05e600ec025826304c22f2c559882f088a2b245bc803906a22c5c1558992807701a40008b5d167a0b9c17782f304fa09ec01d882f088a02145648b7919fa)))) (q (q (ReplayFast.packedGroup 6 0x252c00a83090a02034c0448be4809f27bc3a68097032625b44b489611286133c373404d8326255a025cae102b1010e01c803b91e6064c4b34039833606ac455403789ca0942019c05f09e600ca01ac58d0cd900ce26b86b30a0900c624c891e804f009c3a3879d08c9009e25284a30c821182011c60b0e420f82006c0370019003e27980f8800b00140074017800a009a00ac005004500460028010801700140054003800a000a006c7330a8a0b1a002c00d006600c4002801710520054291851b0a5a1f940c9818d0f561f1c0a18c0700b6193c31c803b101a1ad45f54033903a066c3f24031806200343f2819b031a20743bd87c6801b00cc6c6849b0019006e3b18464801b012c0fa810709b2003400d8ce300aa05fa018c031006a21940cc87f8806b00c402880310f42013a018c031009600c402c82530063005428d852900620c4c2e7800d00360c54057834d00a600d460b40318fca00c40cd881c806300c401c80150a3614a412285cf008601a467d404382de014c02b4031807214a4291851b0a5a0fdc02180bd033601dc01886ad15320132018c5290a4617bc05e818d032601e467d816f00622a4a03cc4b300022a542ee87c1093e247a03bc0bd0a5a146c294852307ee1f6c0268cfb0bde21dc2ee8a948087010c0cd88428087010c29485230d5a17bc0c687cd02de07dc67d4043831a066c0c987cd03061ec4083848c807314b42918333066a0cc40218347007101d6279885480df13b41d0405b802a016a036c3a701e1018e269806e809b06dc0dc867b066a0bea021c5290a460cd4446403f893e142201cc829101220342ee864f0ec9005601c8015006500e600a801b007e00e4358871d062e13941238542807f005401f8043009a0c5c0cd81ab03021e9a026c3330dd214a429183350bde146c29688430fee060c2c58877017a0d1c11d85dd186d00fe01c8015802a00fc19e8d8c807f33940264015809a0c8c0c080150d66363200ac04d0646060400a803f1b19018613b82d0807f0134191804309ae14a4291801b0e9a0ccc19a83f9007e1ba42f783c703950056026821f09ae005402ec9510919013e02e87bc802b0134191804f007e005419181810f6e148c296805f09e20dd4430864d10ce12243208c98802b005402ccd191b19013e680804d809a1acc025404d89e6135c282849b0ba100fe357804c807b301426b821f08861412019c0330fe206b43fb40338336066443140318f9a1f742ee87e28043126c4ad401f8d4e087a00ac05910ca0904419400580420cd4414852d00420cd419885230c9e00c40028333064a06d400a801f00660b34094803d0fca13bc40487ab0c8604546288211042610d201ec7e50f56190c08a8c52806706cc01082e1000a06e413d87e5021a042441b403180420cc4406400580420cc44068021066a20a40028021066620243f28805101605b4277830d006500163f28021066a20a40028021066600c401f882d007a211201fc031003e0084198801502520ccc00d80c3066a148c296864f007e064c3da403f836a02f401f823703261eba01fcc3518720a4c60d403180420cc401f818d006100fe2968021066a0cc4291864f007e0ccc00a801b018602f402782371009013e3218c38807f00841998808807b0cc41998841107e095419287b1022a0ae401e8713052900f6198833310820ae412a83050e1a09a407a80f7180a1f32018c7a10fa100164028633000a00841708179000a14b401083350662148c32785a90c660b84383833506620ccc3198031007a0c942948523036a1ac41a286a1007e214c42e887b1002211c1828255057608e40b684eb03ba32546428c91164e0afc10b82930dda062201fc67709d200fc42c88490fde210411c8405060a05b40ee81ef0f3500fe27481b30c8616fc3cf870b009e0aec5b2803e809f06d441f884f03ba08e40c78218807f190c18282bb056232540f28c5e807b21dc3fb88571086013c426400580420ccc1988335007e01b400285a9066a0cc403e80830c6a214c277875b0f361e3418787cf0f42064c01e40058a5a0cd419885230c9e0ccc030806300ea16cc002407590fa21443fe885b108a13bc182825502da056a030c33506620ccc03a82ef05da01dc036807d010201e403040838c6a2122040c6b5029e0f141b884f300ff10cc72d407d8c6a1fb203cc635032e064401e87a10f9d01d626d84d300c201d443e88510ffa216c42284e9060a05b401940758a5a148c327807480ef14b4291864f00da01d603a85b7000b001431a88530c86212203ac635109501be24c878680db21f442887fd10b62114027c30502da13bc019c1dd05610086019804f0a3614b433c8639100a0b9c1ab867b00da1adc2f880210cf200ea010c001071e19e429481b503662bf458f8b4903ce07a45378bd5087600841f283fd17962e0c2b2809e80db00cc034c001097612cc2e9404f80660b9c1a8804f0a46146c2ca8033059201a2027c033009e1d5433d882905ce148c29681b90366193c406864300d22f3413e827b088627aa034c80d0a5a19ec291864f1052190c16687ab17c21ad41bb806d1039013e01982e706ae000425d86790cf6175c35b4033806606dc0dc831705f600942d48229008600e601c87c6806700cc0278069062200ec28d852d036618e44028ca303d2) (q (ReplayFast.packedGroup 6 0x217c030404b809e003200ec3d3003a0672010c021001900de042803700fa012c006871d11bd012e025807680fb020c03e8037012e06343d080a6810702640cc807c806f25640c98085006e1ac403e4037832601f40428193017204d401b8317116e1c740cf80930142026c04e809f0152077411b80a5060a128410f8c0504aa0ae42d4863301ea0c0201bc0370a1501b628b80948077028c052890a803b020c01d806d0039020e01d808307520e445fe408397f20e7465b4035896212e2016c965005a02bc006818b06ee2492016c0af001a00b40418965022e02fa016c0b113f202b44f18035016e020c35989f7015e0034161802d017f0a844f940b7816e345c04140b789a6020a058c083015a278c4f78925015e00340c58964815b02bc056800c815f1e5c04140ad832a24ea055c34f17e100b62768641091200b2045c073011901fe039808d0f4201da039c19300e5016e04f818d0115005e1ee84f30b3e005c20b405189e6175c0fa83dd1a5a15b4000807e808f144c28e4003800605c4023805b00a21022023c003005e000c0b78007018d000e12480af018202ac1108249008e0ccc05880ad02e20b941788173000604ac34e8337117a18bc6f440ad9a5605c434188bd015a12f42eb40b1808e092411382210156131c0b88333016234ac3418389015b05bc0568724816302ac058846b044e03f2058c4bd096a140c45e40478492089c11080ab098e05c41788333008e02bc15582ad00d604ac23a85c4815f0d3c34d8038808f02ac45e82d30156092411081710d06011c25e85d7015b166c044819d0b1a28945ad8b15158e04fc36f4047918600d44cd893b0572011a017c02f016e01e2055c4bd004205bc03bc073031a01da03cc2f505ca00942d487d6806b01e44a7400d806a0032054c0351289029e01a892a814300d4482409f806a258a04ec03512a5026e01a894c813300d44f44097806a23da049c0351281023601a88c0811700d44914085806a26ea041c03513e901f601a897080f3064c46c80350f2e277a005c67d0cfe002a03bc035122501ce01a8938807b00d401e404b8f1e1e8414b403d84ae060a01cc183006b1cdc0cd84dd0f42069c47f403186ee220a016c6350cde1dfc3c087450f1a0b6a008c07302550036460800d0542004200fc5dd0476008a008c121002100561978076802300f4020801111da23bc00a888f031a22a200ac9ef06ee22a447888d709a618d401a803111cd004601e8041002223ec00a88fd0e4a133c1bb88af0036236200ac9ef0e490046046803d0022231444d874d012e16c4020837700f21234085831502060cbc01688cf003e005401c804b04b500b602084c301161e2a00dc6350612006a008c01109a6021404783f3066a13d401686ad0b621764282863b0906126403e819d0626163404183550eee0adc3a040919102046c445407d8a2a02d403e8c16811f22c40c68896807b00f4046c883031a226a042c899031a22ca030c74d0d66135c18b86790a86024c042405f89ae1acc283401f8d96007a015c4d9006100464f788c6801b230400680110542236c02f88e50056015c45688e3099e2404452832f114e1e6c3c6841906ee234a015c05700be239446d88cb0b86238c452832f0055017e3548949120100ae09988a680230034460801100bd007e267844d08322322008c90109b2170c48f8343011a120c267808f05420ddc02b864100560664450400d9182003445c805f0332238400888b3048624041bb88a105fe0b0419382a100ad004612189010d4606742c68011060622c2008c4d9063e338c00886a7003e228c03083f9057900d62328641090a1e7436680348107107c2c6860680f3109c041400d91820244470800d11b6017e0cc88a8801b00344658241061a240426c85010b1a00c40ce400d899e017c3c986cf06fa1c24121868100f2066444e81f1084e029419d83ef047e0032048c8c1011a24040b784d90cf234041918543012613cc60280fb123d023e0cc88b2811b238c0cc88b0811733ac23240878c82224201ec6b309e600f2042c48d02de13cc07d818481070684251836e8103163445d407d814a028c44240798b6216d44664077865a227a00bc51f002d00e618f803880bf16c415940179b16005a02dc025081216a407740598df604da01cc1030071010e18f8ce280771e140368273196500e6053805a8033010402b86b30066016400c403380ae1e8402084e500ae00cc35880391a2e00ea019c04100ae010c01980390305010e359804280af01dc02b805e80ef010403c8199035201da03cc04112ae064c67288dc80ef3394455405b8152000a02cc1a700b10106020818d126d010648880410f1e016a02fc91d031a255a02bc1a500ad016e02d805f00ee06644b34077835a017a02dc07700b6006203bc19b034e016c481405f93ca066c4ab405b8f42010202cc19b1205010602088f5032625aa020c0590082066445540598352010202bc1991205010645f804100990156076812a80a710cc42a405181560052026c19f0326240a020c043009a1dec0218041009f12340b786a3000213cc1ee80fb03e901060c9804309e6175c021874d012e25a44b084f30b62109c267804f091a010418a816f000201441bb80fb12960f6c3ac841880a3257c4b4858d091601ec4b083770206) (ReplayFast.packedGroup 5 0x1234003816f0112166c04a80011802110421b800f00f5001600c807f0f42012c0048007000a02242cd801b012a2fa460181410155006e0c9804a800b006403f848d105e1d3400287a10096064c004859b012a01ea00cc07f09b2247c24c807e800f001c00c87a1009500660158060802f005c00d80090032013c01c401b980a139418a801704121a041ab833112a200e42f880368033005c27283150412017401e40178f42139433c816f002e000c087800c802f1acc039401580120d5a009c0090ca9002e16b800a8023020c049802c801f087400e400b801e002c0e1804917e1003e6528bef02ee32a2005cbed00e2329a003c7a10115000e046800d10be1ab446386b500061acc0258019011e001c025888109da003c3bf878119d61e343ad83070016228c16488a0801f1ad401d84f3001a175c360864103ea120c276866d0ce218d415b88a10622002c3c58ceb114e1d6c21c8325002a228c2ec8351041608841e3400b8d6a00ec279800d0bae1b04041804b110213541ee830b061e22742d4825b00a20f141b88ba3012e052a003c18d001a07d424186b30d6a000c025808f003200ec279808708ca1e7436680070b3e003c05d85d90f32222c2eb85d901061b0400f80230ce2221c11a82b7045a0b8a003c4650f3a1d1c35a800300960dfc03780270122006c44485d70406082a001c08d0096003426a84f3123e017c0128011000e0f1468e81c9008e361c219800b1cbe000c09e4011804a003426a825909e6017c02584d5000e0f140108017001e004c008402589e6003426a891f00d200940178385005201ac6cc402f89aa247c279805300a2080468e4025825a0034279802f0096175c26a891f07ba13cc01f8d2d1a3a16a40128052807f1d54198800706260d442cd8299007e014c08e8078807f0dc400e81f9070a0bea017c00d00ca00bc203807480772384042804b0e4900d604a86c1031a2452010c7170535001e07f800700a9002603f8067013201dc004824b00b6026401d80b509e600d40498be300c2008201ac6b500c5002604c824900ee1ad404d8035007e002201ac24b0132016c01d8077016a092402c8035013a02f406a824b125e303410b8c110c26303c11485b71279027604c8249121a0634498409b8496026402d803b00ee1ad405a8093182500d6125809900b600ec03b80b51812024c35a8509006a0f0c6b3409981321e8400640998ef601ca02dc12100b600340c9809e80b704843d0805a812f152c09c40958d8224ea036c06d030d024e210819c810710ac0ce407d890e0672014c029005d01ee03d8c3b019a2ffa03dc0e717cd018603d819c809f))) (q (ReplayFast.packedGroup 4 0x14001819f032623fa002c017002201840028001003e0224007800d003e2402008c00f00ae0014000801f002e022424180150022006408240158b1222e40d280310015004646384ed0ce21dfc6758465097e2292006c37705ae04145f9806d0015002612f8014800b007c007800500ae00cc0268002800b190400f800f118e067c00280331251001600b800f003e231c0d4819f03261914484895512ba0cc40028315000e006c1ab4001802e00a400084330022007c006801b004211041bd8009005e2402008c433088200a401080170002004400f802d0019004600e816f054e010c264804507c5003600b801f0112166c015800d002201845ff8193012900ae00f8017006a00ac0308081007500ae01a8029004210cc2208017000200241bd802f0b36007c007802b156224040a48002806b10cc00b80010b36007c0448035144a00aa01ac029004210cc2208017000200241bd8035005f00740b78043054e396c059400b820a002a016c01b1201008e00e802280330ddc4804009803205cc1ef4007800e0022009c013001100ae03a800880531df4004402784b20022012c3430011008e48f8008804313fc004401f8936002200ec4d30011006e35a800880331354004401789320022007c48f001301fc14b40078096005c020807d09b2) (q (ReplayFast.packedGroup 1 0x1c000801f0112001448040078006005c00e80250b3500161bb800a8007007c0078017000a000c0c9800d06ee0c54003801300360022006c01f001e) (ReplayFast.packedGroup 0 0x46000c00e8027002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23383 : (runProg 6 (evenMask 217) (s23383,get4 s23383 0) p23383).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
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
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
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
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h60 h64 h79 h80 h84 h103 h104 h106 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s23383 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4250 u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1137,Z5960,Z1137,Z1137⟩,⟨(R Z1972 u104 104),Z6863,(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2853⟩,⟨⟨(R Z189 u72 72),(R Z4904 u79 79),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1357,Z6132,Z1357,Z1357⟩,⟨Z2241,Z7559,Z2241,Z2241⟩,Z3158⟩,⟨⟨Z486,(R Z5062 u79 79),Z486,Z486⟩,⟨(R u29 Z1502 29),(R Z6400 u64 64),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R Z2482 u104 104),Z3505⟩,⟨⟨(R Z720 u80 80),(R (R Z5328 u20 20) u84 84),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1786 u39 39),Z6556,(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u113 Z2615 113),Z3859⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4298 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1180,Z6002,Z1180,Z1180⟩,⟨(R u8 Z2043 8),Z7084,(R u8 Z2043 8),(R u8 Z2043 8)⟩,Z2884⟩,⟨⟨(R u8 Z261 8),(R Z4924 u79 79),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1394,Z6186,Z1394,Z1394⟩,⟨(R Z2293 u124 124),Z7683,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3246⟩,⟨⟨Z536,Z5152,Z536,Z536⟩,⟨(R u93 Z1535 93),Z6444,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2513 113),Z3615⟩,⟨⟨(R u16 Z789 16),(R (R Z5368 u20 20) u84 84),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1827,(R Z6604 u104 104),Z1827,Z1827⟩,(R u49 Z2682 49),Z3885⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4374,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u8 Z1217 8),Z6036,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u106 Z2177 106),Z7285,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u60 Z3005 60)⟩,⟨⟨(R u103 Z345 103),(R (R Z4947 u20 20) u84 84),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u60 Z1426 60),Z6250,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2323 109),Z7761,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3316 u124 124)⟩,⟨⟨(R u16 Z571 16),(R Z5217 u79 79),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R Z1628 u64 64),Z6476,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u49 Z2530 49),Z3672⟩,⟨⟨(R Z931 u84 84),Z5434,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1852,Z6648,Z1852,Z1852⟩,Z2772,Z4118⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4530,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1321,Z6078,Z1321,Z1321⟩,⟨Z2210,Z7522,Z2210,Z2210⟩,(R u60 Z3061 60)⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z5008,(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨(R u93 Z1484 93),Z6366,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2363 109),(R Z7852 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3413⟩,⟨⟨Z605,(R Z5279 u79 79),Z605,Z605⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6520,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2577 49),Z3794⟩,⟨⟨Z1091,Z5668,Z1091,Z1091⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6712 u64 64),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R Z2810 u39 39),Z4182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4258 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1144,Z5976,Z1144,Z1144⟩,⟨(R u103 Z2016 103),(R Z6893 u104 104),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R Z2864 u64 64)⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z4908,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1368,Z6144,Z1368,Z1368⟩,⟨(R u60 Z2252 60),Z7585,(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3183⟩,⟨⟨(R u106 Z501 106),(R Z5072 u79 79),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u29 Z1507 29),Z6410,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R (R Z2486 u80 80) u104 104),Z3531⟩,⟨⟨Z750,(R (R Z5340 u20 20) u84 84),Z750,Z750⟩,⟨(R u103 Z1796 103),(R Z6568 u64 64),(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2628,Z3868⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4310 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1186,Z6010,Z1186,Z1186⟩,⟨Z2047,Z7088,Z2047,Z2047⟩,(R Z2892 u104 104)⟩,⟨⟨Z290,(R Z4928 u79 79),Z290,Z290⟩,⟨Z1406,Z6196,Z1406,Z1406⟩,⟨(R u45 Z2303 45),(R Z7706 u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3298⟩,⟨⟨(R Z559 u79 79),Z5182,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u29 Z1565 29),Z6452,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2517 113),Z3633⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R (R Z5378 u20 20) u84 84),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1831,(R Z6612 u104 104),Z1831,Z1831⟩,Z2734,(R Z4056 u79 79)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4422,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1236,Z6052,Z1236,Z1236⟩,⟨(R u106 Z2184 106),(R Z7312 u104 104),(R u106 Z2184 106),(R u106 Z2184 106)⟩,Z3015⟩,⟨⟨(R u8 Z356 8),Z4953,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1440,Z6272,Z1440,Z1440⟩,⟨(R u109 Z2328 109),Z7776,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3326⟩,⟨⟨(R u16 Z576 16),(R Z5236 u79 79),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1643,Z6484,Z1643,Z1643⟩,(R u113 Z2550 113),Z3725⟩,⟨⟨(R Z958 u20 20),Z5477,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1859,Z6660,Z1859,Z1859⟩,Z2776,(R (R Z4128 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4554,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1330,Z6086,Z1330,Z1330⟩,⟨Z2220,(R Z7531 u104 104),Z2220,Z2220⟩,(R u60 Z3068 60)⟩,⟨⟨(R u8 Z372 8),Z5015,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u93 Z1489 93),(R Z6371 u104 104),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u45 Z2385 45),Z3427⟩,⟨⟨(R Z614 u80 80),(R Z5299 u79 79),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1712,(R Z6532 u64 64),Z1712,Z1712⟩,(R u49 Z2587 49),Z3813⟩,⟨⟨Z1108,Z5745,Z1108,Z1108⟩,⟨Z1937,Z6773,Z1937,Z1937⟩,(R u103 Z2827 103),(R Z4194 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4274 u20 20) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1154,Z5984,Z1154,Z1154⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z7012 u104 104),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,Z2868⟩,⟨⟨(R u65 Z221 65),Z4915,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1377,Z6152,Z1377,Z1377⟩,⟨(R u106 Z2270 106),Z7639,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3209⟩,⟨⟨Z506,(R (R Z5082 u20 20) u84 84),Z506,Z506⟩,⟨(R u93 Z1527 93),(R Z6420 u104 104),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2505 49),Z3572⟩,⟨⟨(R u16 Z781 16),(R (R Z5351 u20 20) u84 84),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1819,Z6580,Z1819,Z1819⟩,Z2660,Z3876⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4318,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1196,Z6018,Z1196,Z1196⟩,⟨(R u109 (R u106 Z2116 106) 109),Z7093,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z295 u72 72),(R Z4935 u79 79),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1410,Z6210,Z1410,Z1410⟩,⟨(R u109 Z2315 109),Z7727,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3305⟩,⟨⟨(R Z563 u79 79),(R (R (R Z5194 u20 20) u79 79) u84 84),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1580 93),Z6460,(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2522,Z3641⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5385 u20 20) u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1835,(R Z6624 u104 104),Z1835,Z1835⟩,Z2748,Z4066⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4462,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1252 u72 72) u84 84),Z6060,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u106 Z2188 106),Z7330,(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R Z3048 u124 124)⟩,⟨⟨(R u8 Z360 8),Z4979,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R Z1462 u124 124),(R Z6292 u64 64),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2339 45),(R Z7810 u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3337⟩,⟨⟨(R u16 Z582 16),(R Z5248 u79 79),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1653 u80 80),(R Z6492 u64 64),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u113 Z2554 113),Z3758⟩,⟨⟨Z979,Z5547,Z979,Z979⟩,⟨(R Z1866 u104 104),Z6674,(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z2783,Z4142⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4694,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1346,Z6096,Z1346,Z1346⟩,⟨Z2229,(R Z7540 u104 104),Z2229,Z2229⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u65 Z434 65),Z5028,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1494 93),Z6378,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u109 Z2409 109),Z3489⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5305 u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1736 u42 42),(R Z6540 u104 104),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u49 Z2591 49),Z3825⟩,⟨⟨Z1118,Z5784,Z1118,Z1118⟩,⟨Z1948,Z6833,Z1948,Z1948⟩,Z2840,(R Z4210 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4290 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1172,Z5994,Z1172,Z1172⟩,⟨(R (R u103 Z2028 103) u104 104),Z7054,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,Z2875⟩,⟨⟨(R u8 Z249 8),Z4920,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1389,(R Z6166 u64 64),Z1389,Z1389⟩,⟨(R u106 Z2279 106),Z7671,(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R Z3235 u64 64)⟩,⟨⟨Z522,Z5118,Z522,Z522⟩,⟨(R u93 Z1531 93),Z6430,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2509 113),Z3591⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R (R Z5357 u20 20) u84 84),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1823,Z6596,Z1823,Z1823⟩,(R (R Z2678 u84 84) u124 124),Z3881⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4354,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1205,(R Z6026 u64 64),Z1205,Z1205⟩,⟨(R u106 Z2171 106),Z7116,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z299 u72 72),(R (R Z4941 u20 20) u84 84),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1416,Z6228,Z1416,Z1416⟩,⟨(R u109 Z2319 109),(R Z7741 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3312 u124 124)⟩,⟨⟨Z567,(R (R (R Z5203 u20 20) u79 79) u84 84),Z567,Z567⟩,⟨(R u93 Z1592 93),Z6468,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u49 Z2526 49),Z3649⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5407 u20 20) u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1842,Z6634,Z1842,Z1842⟩,Z2757,Z4080⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4498,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1292 93),Z6068,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2197,(R Z7493 u104 104),Z2197,Z2197⟩,(R u60 Z3054 60)⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z4987,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨(R u29 Z1468 29),Z6356,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2359 109),Z7835,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3355⟩,⟨⟨Z594,(R Z5263 u79 79),Z594,Z594⟩,⟨(R Z1657 u80 80),Z6508,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u113 Z2558 113),Z3767⟩,⟨⟨(R Z986 u84 84),Z5596,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1870 u104 104),Z6696,(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2787,Z4168⟩⟩,⟨⟨⟨Z141,Z4714,Z141,Z141⟩,⟨Z1353,Z6118,Z1353,Z1353⟩,⟨Z2237,(R Z7544 u104 104),Z2237,Z2237⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z480,Z5050,Z480,Z480⟩,⟨(R u93 Z1498 93),Z6388,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u109 (R u103 Z2422 103) 109),Z3496⟩,⟨⟨(R u16 Z684 16),(R (R Z5315 u20 20) u84 84),(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u106 Z1753 106),Z6548,(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u113 Z2605 113),Z3829⟩,⟨⟨Z1131,Z5813,Z1131,Z1131⟩,⟨Z1967,Z6842,Z1967,Z1967⟩,Z2846,(R Z4238 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4252 u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1140,Z5962,Z1140,Z1140⟩,⟨(R Z1974 u104 104),(R Z6873 u64 64),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2856⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4905 u20 20) u84 84),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1358,Z6136,Z1358,Z1358⟩,⟨Z2242,(R Z7565 u64 64),Z2242,Z2242⟩,(R Z3180 u64 64)⟩,⟨⟨(R u106 Z492 106),(R Z5067 u79 79),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u29 Z1504 29),Z6402,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R (R Z2483 u80 80) u104 104),Z3506⟩,⟨⟨(R Z721 u80 80),(R (R Z5330 u20 20) u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1788 u39 39),Z6560,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u113 Z2616 113),Z3860⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4300 u20 20) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1181,Z6004,Z1181,Z1181⟩,⟨Z2044,Z7085,Z2044,Z2044⟩,(R Z2887 u104 104)⟩,⟨⟨(R u8 Z262 8),(R Z4925 u79 79),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1395,Z6188,Z1395,Z1395⟩,⟨(R u45 Z2297 45),(R Z7686 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3260⟩,⟨⟨Z537,Z5160,Z537,Z537⟩,⟨(R u93 Z1536 93),(R Z6448 u64 64),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2514 113),Z3619⟩,⟨⟨(R u16 Z790 16),(R (R Z5373 u20 20) u84 84),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1828,(R Z6606 u104 104),Z1828,Z1828⟩,(R u113 Z2708 113),Z3886⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4402,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u8 Z1221 8),Z6046,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u106 Z2178 106),(R Z7291 u64 64),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u60 Z3006 60)⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z4948 u20 20) u84 84),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u60 Z1429 60),(R Z6264 u104 104),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2324 109),(R Z7769 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3317⟩,⟨⟨(R u16 Z572 16),(R Z5229 u79 79),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1637,Z6478,Z1637,Z1637⟩,(R u49 Z2531 49),Z3675⟩,⟨⟨(R Z932 u84 84),Z5445,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1853,(R Z6652 u64 64),Z1853,Z1853⟩,Z2773,(R Z4122 u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4534,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1322,Z6080,Z1322,Z1322⟩,⟨Z2212,(R Z7523 u104 104),Z2212,Z2212⟩,(R u60 Z3062 60)⟩,⟨⟨(R u8 Z369 8),Z5010,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u93 Z1485 93),Z6368,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2364 109),Z3417⟩,⟨⟨Z606,(R Z5280 u79 79),Z606,Z606⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6524,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2578 49),Z3799⟩,⟨⟨Z1095,Z5721,Z1095,Z1095⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6723 u104 104),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u103 Z2816 103),Z4186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4262 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1145,Z5978,Z1145,Z1145⟩,⟨(R u103 Z2021 103),(R Z6951 u104 104),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R Z2865 u64 64)⟩,⟨⟨Z194,Z4909,Z194,Z194⟩,⟨Z1369,Z6146,Z1369,Z1369⟩,⟨(R u60 Z2262 60),(R Z7597 u104 104),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3195⟩,⟨⟨(R u106 Z503 106),(R (R Z5073 u20 20) u84 84),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u29 Z1508 29),Z6412,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R (R Z2487 u80 80) u104 104),Z3540⟩,⟨⟨(R u16 Z778 16),(R (R Z5341 u20 20) u84 84),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u103 Z1797 103),(R Z6570 u104 104),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u60 Z2642 60),Z3873⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4312 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1192,Z6012,Z1192,Z1192⟩,⟨(R u8 Z2049 8),Z7089,(R u8 Z2049 8),(R u8 Z2049 8)⟩,Z2893⟩,⟨⟨Z292,(R Z4931 u79 79),Z292,Z292⟩,⟨Z1407,Z6198,Z1407,Z1407⟩,⟨(R u45 Z2312 45),(R (R Z7711 u64 64) u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3299⟩,⟨⟨(R Z560 u79 79),Z5185,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 Z1566 29),Z6454,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2518 113),Z3635⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R (R Z5380 u20 20) u84 84),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1832,(R Z6614 u104 104),Z1832,Z1832⟩,Z2736,(R (R Z4058 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4434,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1242,Z6054,Z1242,Z1242⟩,⟨(R u106 Z2185 106),Z7313,(R u106 Z2185 106),(R u106 Z2185 106)⟩,Z3018⟩,⟨⟨(R u8 Z357 8),Z4955,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1445,Z6276,Z1445,Z1445⟩,⟨(R u45 Z2331 45),Z7789,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3328⟩,⟨⟨(R u16 Z578 16),(R Z5241 u79 79),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1645,Z6486,Z1645,Z1645⟩,(R u113 Z2551 113),Z3729⟩,⟨⟨(R Z959 u20 20),Z5480,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1860,Z6664,Z1860,Z1860⟩,Z2780,Z4130⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4608,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1336,Z6088,Z1336,Z1336⟩,⟨Z2223,Z7532,Z2223,Z2223⟩,(R u60 Z3072 60)⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z5023,(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨(R u93 Z1490 93),(R Z6372 u104 104),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u45 Z2386 45),Z3456⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5301 u79 79),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1733 u42 42),Z6534,(R Z1733 u42 42),(R Z1733 u42 42)⟩,(R u49 Z2588 49),Z3816⟩,⟨⟨Z1111,Z5746,Z1111,Z1111⟩,⟨Z1940,(R Z6798 u104 104),Z1940,Z1940⟩,(R u103 Z2832 103),(R Z4196 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4276 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1155,Z5988,Z1155,Z1155⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z7015 u64 64) u104 104),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,Z2870⟩,⟨⟨(R u65 Z227 65),Z4916,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1380,Z6154,Z1380,Z1380⟩,⟨(R u106 Z2272 106),Z7640,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3211⟩,⟨⟨Z512,(R (R Z5083 u20 20) u84 84),Z512,Z512⟩,⟨(R u93 Z1528 93),Z6424,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2506 113),Z3574⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R (R Z5352 u20 20) u84 84),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1820,Z6584,Z1820,Z1820⟩,(R Z2675 u124 124),Z3877⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4326,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1198,Z6020,Z1198,Z1198⟩,⟨(R u106 Z2164 106),(R Z7094 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z2946⟩,⟨⟨(R Z296 u72 72),(R Z4936 u79 79),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1411,Z6212,Z1411,Z1411⟩,⟨(R u109 Z2316 109),(R Z7733 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3306⟩,⟨⟨(R Z564 u79 79),(R (R (R Z5197 u20 20) u79 79) u84 84),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1581 93),(R Z6462 u104 104),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2523 49),Z3642⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5386 u20 20) u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1836,(R (R Z6626 u64 64) u104 104),Z1836,Z1836⟩,Z2749,Z4070⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4466,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1253 u72 72) u84 84),Z6062,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2189,Z7341,Z2189,Z2189⟩,(R Z3049 u124 124)⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z4980,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨(R (R Z1463 u84 84) u124 124),Z6350,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R Z7816 u64 64) u104 104),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3339⟩,⟨⟨(R u16 Z583 16),(R Z5253 u79 79),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1654,Z6496,Z1654,Z1654⟩,(R u113 Z2555 113),Z3759⟩,⟨⟨Z982,Z5555,Z982,Z982⟩,⟨(R Z1867 u104 104),Z6676,(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2784,Z4146⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4696,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1347,(R Z6098 u64 64),Z1347,Z1347⟩,⟨Z2232,(R Z7541 u104 104),Z2232,Z2232⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z455,Z5042,Z455,Z455⟩,⟨(R u93 Z1495 93),Z6380,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u109 (R u103 Z2410 103) 109),Z3491⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5306 u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1737 u42 42),Z6542,(R Z1737 u42 42),(R Z1737 u42 42)⟩,(R u113 Z2602 113),Z3826⟩,⟨⟨Z1119,Z5803,Z1119,Z1119⟩,⟨Z1950,Z6837,Z1950,Z1950⟩,Z2841,(R Z4212 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4292 u20 20) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1175,Z5996,Z1175,Z1175⟩,⟨(R u103 Z2029 103),Z7056,(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2877⟩,⟨⟨(R u8 Z250 8),(R (R (R Z4921 u20 20) u79 79) u84 84),(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1390,(R Z6168 u64 64),Z1390,Z1390⟩,⟨(R u106 Z2281 106),Z7679,(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3237⟩,⟨⟨Z531,Z5122,Z531,Z531⟩,⟨(R u93 Z1532 93),Z6432,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2510 113),Z3595⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R (R Z5359 u20 20) u84 84),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1824,(R Z6598 u64 64),Z1824,Z1824⟩,(R (R Z2679 u84 84) u124 124),Z3882⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4362,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u8 Z1211 8),(R Z6028 u64 64),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u106 Z2174 106),(R Z7146 u104 104),(R u106 Z2174 106),(R u106 Z2174 106)⟩,Z2999⟩,⟨⟨Z300,(R (R Z4942 u20 20) u84 84),Z300,Z300⟩,⟨(R u60 Z1417 60),(R Z6232 u64 64),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2320 109),(R Z7742 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3313 u124 124)⟩,⟨⟨Z568,(R (R (R Z5204 u20 20) u79 79) u84 84),Z568,Z568⟩,⟨(R u93 Z1594 93),Z6470,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u49 Z2527 49),Z3651⟩,⟨⟨(R Z906 u20 20),(R (R Z5408 u20 20) u84 84),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1846,Z6636,Z1846,Z1846⟩,Z2763,Z4088⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4506,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1304,(R Z6070 u104 104),Z1304,Z1304⟩,⟨Z2198,(R Z7504 u104 104),Z2198,Z2198⟩,(R u60 Z3055 60)⟩,⟨⟨(R u8 Z365 8),Z5003,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u29 Z1470 29),Z6360,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z7844,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3357⟩,⟨⟨Z599,(R Z5264 u79 79),Z599,Z599⟩,⟨(R Z1658 u80 80),Z6510,(R Z1658 u80 80),(R Z1658 u80 80)⟩,Z2574,Z3773⟩,⟨⟨Z988,Z5597,Z988,Z988⟩,⟨Z1871,(R Z6700 u64 64),Z1871,Z1871⟩,Z2791,Z4170⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4718,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1354,Z6122,Z1354,Z1354⟩,⟨Z2238,(R (R Z7545 u64 64) u104 104),Z2238,Z2238⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z481 u42 42),Z5052,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u93 Z1499 93),Z6390,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u16 Z2453 16),Z3498⟩,⟨⟨Z696,(R (R Z5317 u20 20) u84 84),Z696,Z696⟩,⟨(R u106 Z1756 106),Z6550,(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R u113 Z2612 113),Z3830⟩,⟨⟨Z1133,Z5954,Z1133,Z1133⟩,⟨Z1968,(R Z6848 u104 104),Z1968,Z1968⟩,Z2847,(R Z4240 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4254 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1142,Z5966,Z1142,Z1142⟩,⟨Z1975,Z6876,Z1975,Z1975⟩,Z2859⟩,⟨⟨(R Z191 u84 84),Z4906,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1359,(R Z6138 u104 104),Z1359,Z1359⟩,⟨(R u60 Z2250 60),Z7567,(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R Z3181 u64 64)⟩,⟨⟨Z497,(R Z5068 u79 79),Z497,Z497⟩,⟨(R u29 Z1505 29),Z6404,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R Z2484 u80 80),Z3528⟩,⟨⟨Z722,(R (R Z5331 u20 20) u84 84),Z722,Z722⟩,⟨Z1789,Z6564,Z1789,Z1789⟩,(R u113 Z2617 113),Z3861⟩⟩,⟨⟨⟨Z35,(R (R Z4306 u20 20) u84 84),Z35,Z35⟩,⟨Z1182,Z6006,Z1182,Z1182⟩,⟨(R u8 Z2045 8),Z7086,(R u8 Z2045 8),(R u8 Z2045 8)⟩,(R Z2889 u104 104)⟩,⟨⟨(R u8 Z263 8),(R Z4926 u79 79),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1396,Z6192,Z1396,Z1396⟩,⟨(R u45 Z2298 45),(R Z7689 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3261⟩,⟨⟨Z548,Z5161,Z548,Z548⟩,⟨Z1553,Z6450,Z1553,Z1553⟩,(R u113 Z2515 113),Z3620⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R (R Z5376 u20 20) u84 84),(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨Z1829,(R Z6608 u104 104),Z1829,Z1829⟩,(R u113 Z2713 113),Z4052⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4414,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1229,Z6048,Z1229,Z1229⟩,⟨(R u106 Z2182 106),Z7307,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u60 Z3009 60)⟩,⟨⟨(R u8 Z354 8),(R (R Z4950 u20 20) u84 84),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u60 Z1432 60),Z6268,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2325 109),(R Z7770 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3318⟩,⟨⟨Z573,(R Z5230 u79 79),Z573,Z573⟩,⟨Z1639,Z6480,Z1639,Z1639⟩,(R u49 Z2532 49),Z3716⟩,⟨⟨(R Z933 u84 84),Z5459,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1854,Z6654,Z1854,Z1854⟩,Z2774,(R Z4124 u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4538,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1323,Z6082,Z1323,Z1323⟩,⟨Z2214,Z7524,Z2214,Z2214⟩,(R u60 Z3066 60)⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z5011,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨(R u93 Z1487 93),(R Z6369 u104 104),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u109 Z2365 109),Z3418⟩,⟨⟨Z607,(R Z5281 u79 79),Z607,Z607⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6525,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2579 49),Z3800⟩,⟨⟨Z1096,Z5738,Z1096,Z1096⟩,⟨Z1924,Z6741,Z1924,Z1924⟩,(R u103 Z2819 103),(R (R (R Z4190 u20 20) u79 79) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4266 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1146,Z5980,Z1146,Z1146⟩,⟨(R u103 Z2022 103),(R Z6963 u104 104),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R Z2866 u64 64)⟩,⟨⟨(R u1 Z206 1),Z4910,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1370,Z6148,Z1370,Z1370⟩,⟨(R Z2264 u42 42),(R (R Z7611 u64 64) u104 104),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3207⟩,⟨⟨(R u106 Z504 106),(R (R Z5074 u20 20) u84 84),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u29 Z1509 29),Z6416,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2490 49),Z3564⟩,⟨⟨(R u16 (R u8 Z779 8) 16),(R (R Z5342 u20 20) u84 84),(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨Z1815,(R Z6572 u104 104),Z1815,Z1815⟩,(R u60 Z2645 60),Z3874⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4314,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1193,Z6014,Z1193,Z1193⟩,⟨(R u8 Z2050 8),Z7090,(R u8 Z2050 8),(R u8 Z2050 8)⟩,(R u49 Z2895 49)⟩,⟨⟨Z293,(R Z4932 u79 79),Z293,Z293⟩,⟨Z1408,(R Z6202 u104 104),Z1408,Z1408⟩,⟨(R u109 Z2313 109),Z7724,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3300⟩,⟨⟨(R Z561 u79 79),Z5186,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u29 Z1568 29),Z6456,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2519 113),Z3637⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (R Z5381 u20 20) u84 84),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1833,(R Z6616 u104 104),Z1833,Z1833⟩,Z2737,(R (R Z4060 u20 20) u84 84)⟩⟩,⟨⟨⟨Z88,Z4450,Z88,Z88⟩,⟨(R (R Z1248 u72 72) u84 84),Z6056,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u106 Z2186 106),Z7314,(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R Z3046 u124 124)⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z4964,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1451,Z6280,Z1451,Z1451⟩,⟨(R u45 Z2332 45),(R Z7797 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3333⟩,⟨⟨Z579,(R Z5242 u79 79),Z579,Z579⟩,⟨Z1647,Z6488,Z1647,Z1647⟩,(R u113 Z2552 113),Z3739⟩,⟨⟨(R Z960 u20 20),Z5499,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1864,Z6668,Z1864,Z1864⟩,Z2781,Z4134⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4616,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1337,Z6090,Z1337,Z1337⟩,⟨Z2224,Z7533,Z2224,Z2224⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z406,Z5025,Z406,Z406⟩,⟨(R u93 Z1491 93),Z6374,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u45 Z2394 45),Z3465⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5302 u79 79),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1734 u42 42),Z6536,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u49 Z2589 49),Z3823⟩,⟨⟨Z1114,Z5757,Z1114,Z1114⟩,⟨Z1943,Z6829,Z1943,Z1943⟩,(R u103 Z2833 103),(R Z4202 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4277 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1158,Z5990,Z1158,Z1158⟩,⟨(R (R u103 Z2026 103) u104 104),Z7029,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,Z2871⟩,⟨⟨(R u65 Z232 65),Z4917,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1383,Z6156,Z1383,Z1383⟩,⟨Z2273,Z7641,Z2273,Z2273⟩,(R Z3232 u64 64)⟩,⟨⟨Z518,(R (R Z5084 u20 20) u84 84),Z518,Z518⟩,⟨(R u93 Z1529 93),Z6426,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2507 113),Z3581⟩,⟨⟨(R u16 Z783 16),(R (R Z5353 u20 20) u84 84),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1821,Z6588,Z1821,Z1821⟩,(R (R Z2676 u84 84) u124 124),Z3878⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4334,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1201,Z6022,Z1201,Z1201⟩,⟨(R u106 Z2165 106),Z7095,(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R u60 Z2959 60)⟩,⟨⟨(R Z297 u72 72),(R (R Z4939 u20 20) u84 84),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1412,Z6216,Z1412,Z1412⟩,⟨(R u109 Z2317 109),Z7734,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3310⟩,⟨⟨Z565,(R (R (R Z5198 u20 20) u79 79) u84 84),Z565,Z565⟩,⟨(R u93 Z1583 93),(R Z6464 u104 104),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u49 Z2524 49),Z3644⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5388 u20 20) u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1837,(R (R Z6628 u64 64) u104 104),Z1837,Z1837⟩,Z2750,Z4074⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4474,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1255 29),Z6064,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2193,(R (R Z7376 u64 64) u104 104),Z2193,Z2193⟩,(R Z3050 u124 124)⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z4981,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R (R Z1464 u84 84) u124 124),Z6352,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2357 109),(R (R Z7817 u64 64) u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3351⟩,⟨⟨Z585,(R Z5257 u79 79),Z585,Z585⟩,⟨(R Z1655 u80 80),Z6500,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2556 113),Z3763⟩,⟨⟨(R Z983 u84 84),Z5593,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1868,Z6680,Z1868,Z1868⟩,Z2785,Z4148⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4702,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1348,(R Z6100 u64 64),Z1348,Z1348⟩,⟨Z2235,(R Z7542 u104 104),Z2235,Z2235⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z459,Z5045,Z459,Z459⟩,⟨(R u93 Z1496 93),Z6382,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u109 Z2411 109),Z3493⟩,⟨⟨(R u16 Z682 16),(R (R Z5313 u20 20) u84 84),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1750,Z6544,Z1750,Z1750⟩,(R u113 Z2603 113),Z3827⟩,⟨⟨Z1121,Z5807,Z1121,Z1121⟩,⟨Z1956,Z6839,Z1956,Z1956⟩,Z2843,(R Z4220 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4294 u20 20) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1177,(R Z5998 u104 104),Z1177,Z1177⟩,⟨Z2041,Z7082,Z2041,Z2041⟩,Z2879⟩,⟨⟨Z256,(R Z4922 u79 79),Z256,Z256⟩,⟨Z1392,Z6178,Z1392,Z1392⟩,⟨(R u106 Z2283 106),Z7680,(R u106 Z2283 106),(R u106 Z2283 106)⟩,Z3242⟩,⟨⟨Z533,Z5142,Z533,Z533⟩,⟨(R u93 Z1533 93),Z6436,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2511 113),Z3596⟩,⟨⟨(R u16 Z787 16),(R (R Z5362 u20 20) u84 84),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1825,(R Z6600 u64 64),Z1825,Z1825⟩,(R (R Z2680 u84 84) u124 124),Z3883⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4368,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u8 Z1215 8),Z6030,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u106 Z2175 106),Z7165,(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u60 Z3000 60)⟩,⟨⟨(R u8 Z308 8),(R (R Z4943 u20 20) u84 84),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u60 Z1420 60),Z6240,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2321 109),(R (R Z7747 u64 64) u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3314⟩,⟨⟨Z569,(R (R (R Z5206 u20 20) u79 79) u84 84),Z569,Z569⟩,⟨Z1606,Z6472,Z1606,Z1606⟩,(R u49 Z2528 49),Z3652⟩,⟨⟨(R Z907 u20 20),(R (R Z5414 u20 20) u84 84),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1847,Z6640,Z1847,Z1847⟩,Z2764,Z4106⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4510,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1307,(R Z6072 u104 104),Z1307,Z1307⟩,⟨Z2199,(R Z7514 u104 104),Z2199,Z2199⟩,(R u60 Z3056 60)⟩,⟨⟨(R u8 Z366 8),Z5006,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u29 Z1474 29),Z6362,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z7848 u64 64),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3359⟩,⟨⟨Z600,(R Z5267 u79 79),Z600,Z600⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6512,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2575,Z3774⟩,⟨⟨(R u29 Z1044 29),Z5612,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6704,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2796,Z4174⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4730,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1355,Z6128,Z1355,Z1355⟩,⟨Z2239,Z7546,Z2239,Z2239⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z483 u42 42),Z5053,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1500,Z6392,Z1500,Z1500⟩,(R Z2456 u64 64),Z3500⟩,⟨⟨Z714,(R (R Z5318 u20 20) u84 84),Z714,Z714⟩,⟨Z1761,Z6552,Z1761,Z1761⟩,(R u113 Z2613 113),Z3854⟩,⟨⟨Z1134,Z5956,Z1134,Z1134⟩,⟨Z1969,Z6850,Z1969,Z1969⟩,Z2850,(R Z4246 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4256 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1143,Z5974,Z1143,Z1143⟩,⟨(R Z1976 u104 104),Z6887,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R Z2861 u64 64)⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z4907,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1360,(R Z6140 u104 104),Z1360,Z1360⟩,⟨Z2251,Z7576,Z2251,Z2251⟩,(R Z3182 u64 64)⟩,⟨⟨(R u106 Z498 106),(R Z5069 u79 79),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u29 Z1506 29),Z6408,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R (R Z2485 u80 80) u104 104),Z3530⟩,⟨⟨(R u16 Z729 16),(R (R Z5336 u20 20) u84 84),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R Z1791 u39 39),(R Z6566 u64 64),(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z2626,Z3866⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4308 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1184,Z6008,Z1184,Z1184⟩,⟨(R u8 Z2046 8),(R Z7087 u104 104),(R u8 Z2046 8),(R u8 Z2046 8)⟩,(R Z2890 u104 104)⟩,⟨⟨Z281,(R Z4927 u79 79),Z281,Z281⟩,⟨Z1404,Z6194,Z1404,Z1404⟩,⟨(R u45 Z2299 45),Z7691,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3293⟩,⟨⟨Z558,Z5178,Z558,Z558⟩,⟨(R u29 Z1557 29),Z6451,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2516 113),Z3632⟩,⟨⟨(R u16 (R u8 Z792 8) 16),(R (R Z5377 u20 20) u84 84),(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨Z1830,(R Z6610 u104 104),Z1830,Z1830⟩,Z2731,(R Z4054 u79 79)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4418,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1231,Z6050,Z1231,Z1231⟩,⟨(R u106 Z2183 106),Z7309,(R u106 Z2183 106),(R u106 Z2183 106)⟩,Z3012⟩,⟨⟨(R u16 (R u8 Z355 8) 16),(R (R Z4951 u20 20) u84 84),(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨(R Z1434 u20 20),Z6270,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2326 109),(R (R Z7775 u64 64) u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3319⟩,⟨⟨Z574,(R Z5235 u79 79),Z574,Z574⟩,⟨Z1641,Z6482,Z1641,Z1641⟩,(R u113 Z2549 113),Z3719⟩,⟨⟨Z936,Z5464,Z936,Z936⟩,⟨Z1858,Z6656,Z1858,Z1858⟩,Z2775,(R (R Z4126 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4550,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1327,Z6084,Z1327,Z1327⟩,⟨Z2217,Z7525,Z2217,Z2217⟩,(R u60 Z3067 60)⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z5012,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨(R u93 Z1488 93),(R Z6370 u104 104),(R u93 Z1488 93),(R u93 Z1488 93)⟩,Z2382,Z3422⟩,⟨⟨Z611,(R Z5298 u79 79),Z611,Z611⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6528,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2586 49),Z3811⟩,⟨⟨Z1107,Z5743,Z1107,Z1107⟩,⟨Z1936,Z6742,Z1936,Z1936⟩,(R u103 Z2823 103),(R (R (R Z4192 u20 20) u79 79) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4272 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1148,Z5982,Z1148,Z1148⟩,⟨(R u103 Z2023 103),(R Z7011 u104 104),(R u103 Z2023 103),(R u103 Z2023 103)⟩,Z2867⟩,⟨⟨(R u1 Z207 1),Z4912,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1374,Z6150,Z1374,Z1374⟩,⟨(R u106 Z2269 106),Z7625,(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3208⟩,⟨⟨(R u106 Z505 106),(R (R Z5079 u20 20) u84 84),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1510 29),(R Z6418 u104 104),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u49 Z2491 49),Z3566⟩,⟨⟨(R u16 Z780 16),(R (R Z5346 u20 20) u84 84),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1818,Z6578,Z1818,Z1818⟩,(R Z2651 u20 20),Z3875⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4316,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1195,Z6016,Z1195,Z1195⟩,⟨(R u109 (R u106 Z2110 106) 109),Z7092,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z294 u72 72),(R Z4933 u79 79),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1409,(R Z6204 u104 104),Z1409,Z1409⟩,⟨(R u109 Z2314 109),Z7725,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3304⟩,⟨⟨Z562,(R (R (R Z5193 u20 20) u79 79) u84 84),Z562,Z562⟩,⟨(R u29 Z1569 29),Z6458,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2521 113),Z3639⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5384 u20 20) u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1834,(R Z6620 u104 104),Z1834,Z1834⟩,Z2742,Z4062⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4454,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1250 u72 72) u84 84),Z6058,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u106 Z2187 106),Z7318,(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R Z3047 u124 124)⟩,⟨⟨(R u8 Z359 8),Z4966,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R (R Z1461 u84 84) u124 124),Z6288,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2337 45),(R (R Z7807 u64 64) u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3335⟩,⟨⟨Z580,(R Z5243 u79 79),Z580,Z580⟩,⟨Z1650,(R Z6490 u64 64),Z1650,Z1650⟩,(R u113 Z2553 113),Z3756⟩,⟨⟨Z962,Z5532,Z962,Z962⟩,⟨(R Z1865 u104 104),(R Z6672 u64 64),(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z2782,Z4138⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4620,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1345,Z6092,Z1345,Z1345⟩,⟨Z2225,(R Z7539 u104 104),Z2225,Z2225⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u1 Z408 1),Z5027,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1492 93),Z6376,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u45 Z2398 45),Z3488⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5303 u79 79),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1735,(R Z6538 u104 104),Z1735,Z1735⟩,(R u49 Z2590 49),Z3824⟩,⟨⟨Z1117,Z5774,Z1117,Z1117⟩,⟨Z1947,(R Z6831 u104 104),Z1947,Z1947⟩,Z2835,(R Z4206 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4280 u20 20) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1167,Z5992,Z1167,Z1167⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z7030 u64 64),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,Z2873⟩,⟨⟨Z247,Z4919,Z247,Z247⟩,⟨Z1388,Z6160,Z1388,Z1388⟩,⟨Z2277,(R Z7642 u64 64),Z2277,Z2277⟩,(R Z3234 u64 64)⟩,⟨⟨Z519,Z5115,Z519,Z519⟩,⟨(R u93 Z1530 93),Z6428,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2508 113),Z3586⟩,⟨⟨(R u16 Z784 16),(R (R Z5354 u20 20) u84 84),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1822,Z6592,Z1822,Z1822⟩,(R Z2677 u84 84),Z3880⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4336,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u8 Z1204 8),Z6024,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u106 Z2166 106),Z7114,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u106 Z2991 106)⟩,⟨⟨Z298,(R (R Z4940 u20 20) u84 84),Z298,Z298⟩,⟨Z1413,Z6224,Z1413,Z1413⟩,⟨(R u109 Z2318 109),Z7735,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3311 u124 124)⟩,⟨⟨(R u16 Z566 16),(R (R (R Z5202 u20 20) u79 79) u84 84),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1590 93),Z6466,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2525 49),Z3647⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5389 u20 20) u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1838,Z6632,Z1838,Z1838⟩,Z2754,Z4078⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4494,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1281 93),Z6066,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2196,Z7390,Z2196,Z2196⟩,Z3051⟩,⟨⟨(R u8 Z363 8),Z4982,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R (R Z1465 u84 84) u124 124),Z6354,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2358 109),Z7825,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3352⟩,⟨⟨Z593,(R Z5262 u79 79),Z593,Z593⟩,⟨(R Z1656 u80 80),(R Z6504 u104 104),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u113 Z2557 113),Z3765⟩,⟨⟨(R Z985 u84 84),Z5594,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1869 u104 104),(R Z6688 u64 64),(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z2786,Z4156⟩⟩,⟨⟨⟨Z139,Z4706,Z139,Z139⟩,⟨Z1349,Z6114,Z1349,Z1349⟩,⟨Z2236,(R Z7543 u104 104),Z2236,Z2236⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z471,Z5049,Z471,Z471⟩,⟨(R u93 Z1497 93),Z6384,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u109 (R u103 Z2419 103) 109),Z3495⟩,⟨⟨(R u16 Z683 16),(R (R Z5314 u20 20) u84 84),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1751,Z6546,Z1751,Z1751⟩,(R u113 Z2604 113),Z3828⟩,⟨⟨Z1124,Z5812,Z1124,Z1124⟩,⟨Z1957,(R Z6840 u104 104),Z1957,Z1957⟩,Z2844,(R Z4234 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4296 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1179,(R Z6000 u104 104),Z1179,Z1179⟩,⟨Z2042,Z7083,Z2042,Z2042⟩,Z2881⟩,⟨⟨Z257,(R Z4923 u79 79),Z257,Z257⟩,⟨Z1393,Z6180,Z1393,Z1393⟩,⟨Z2286,(R Z7681 u64 64),Z2286,Z2286⟩,Z3243⟩,⟨⟨Z534,Z5143,Z534,Z534⟩,⟨(R u93 Z1534 93),Z6440,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2512 113),Z3613⟩,⟨⟨(R u16 (R u8 Z788 8) 16),(R (R Z5363 u20 20) u84 84),(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨Z1826,(R Z6602 u104 104),Z1826,Z1826⟩,Z2681,Z3884⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4370,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1216,Z6034,Z1216,Z1216⟩,⟨(R u106 Z2176 106),(R Z7207 u104 104),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u60 Z3003 60)⟩,⟨⟨(R u103 Z342 103),(R (R Z4946 u20 20) u84 84),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u60 Z1423 60),Z6246,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2322 109),Z7748,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3315 u124 124)⟩,⟨⟨(R u16 Z570 16),(R Z5213 u79 79),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u16 Z1623 16),Z6474,(R u16 Z1623 16),(R u16 Z1623 16)⟩,(R u49 Z2529 49),Z3653⟩,⟨⟨(R Z930 u84 84),(R (R Z5417 u20 20) u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1848,Z6644,Z1848,Z1848⟩,Z2769,Z4114⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4520,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1316,Z6074,Z1316,Z1316⟩,⟨Z2209,Z7520,Z2209,Z2209⟩,(R u60 Z3060 60)⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z5007,(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨(R u29 Z1483 29),Z6364,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z7851 u64 64),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3412⟩,⟨⟨Z601,(R Z5271 u79 79),Z601,Z601⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6516,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2576 49),Z3793⟩,⟨⟨(R u93 Z1070 93),Z5643,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1906 109),(R Z6708 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2809,Z4176⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z4732,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1356,Z6130,Z1356,Z1356⟩,⟨Z2240,Z7558,Z2240,Z2240⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z485 u42 42),(R (R (R Z5057 u20 20) u79 79) u84 84),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u29 Z1501 29),Z6396,(R u29 Z1501 29),(R u29 Z1501 29)⟩,Z2467,Z3503⟩,⟨⟨(R Z719 u80 80),(R (R Z5323 u20 20) u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1765,Z6554,Z1765,Z1765⟩,(R u113 Z2614 113),Z3858⟩,⟨⟨Z1135,Z5958,Z1135,Z1135⟩,⟨(R Z1971 u104 104),(R Z6857 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2852,(R Z4248 u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23383 ok23383)
