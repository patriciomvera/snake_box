import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s15721 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963882476215320652) (lf 57349) (lf 57349)) (lf 127008023060679) (lf 15638257831) (lf 13087408144)) (node (node (lf 774698310208405636) (lf 1130533261996294212) (lf 774698310208405636) (lf 774698310208405636)) (lf 44535523106831) (lf 1974385) (lf 963880284506996808)) (node (node (lf 10773348923200854310916) (lf 114358605185036) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 134155184283844) (lf 141304224719085) (lf 109962706092076)) (node (node (lf 1548443) (lf 129755526299716) (lf 1548443) (lf 1548443)) (lf 6376054815) (lf 3375425) (lf 983118))) (node (node (node (lf 1597587) (lf 2056200) (lf 1597587) (lf 1597587)) (lf 5436416069) (lf 16175145161) (lf 548928)) (node (node (lf 96217938911367) (lf 936826793187459080) (lf 96217938911367) (lf 96217938911367)) (lf 53331750412305) (lf 1153054011731804368) (lf 112159850332176)) (node (node (lf 3154485291) (lf 8560226076996030562318) (lf 3154485291) (lf 3154485291)) (lf 6510272585) (lf 3187075) (lf 131953073193006)) (node (node (lf 8389107757) (lf 130857722298476) (lf 8389107757) (lf 8389107757)) (lf 106994141370981130044981282) (lf 3539279) (lf 16912449656))) (node (node (node (lf 107763146522757) (lf 140747891392526) (lf 107763146522757) (lf 107763146522757)) (lf 1044949476249747652) (lf 130307900154029) (lf 15033172035)) (node (node (lf 1204243) (lf 16509747208) (lf 1204243) (lf 1204243)) (lf 132506252353741) (lf 66528305913909) (lf 783705508053106704)) (node (node (lf 8707709974640019669132) (lf 13153894422) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1810643) (lf 3326223) (lf 639030)) (node (node (lf 175926223028284) (lf 8560226107782356140102) (lf 175926223028284) (lf 175926223028284)) (lf 7315726437) (lf 3195235) (lf 1008900880973873196))) (node (node (node (lf 1188959098322862084) (lf 13288824902) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 130305886871749) (lf 1957999) (lf 107212987891742)) (node (node (lf 10551960982613777399822) (lf 1107999865461932040) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 16309199059) (lf 7986667575) (lf 95668115193886)) (node (node (lf 16308920467) (lf 130852890460196) (lf 16308920467) (lf 16308920467)) (lf 8389402717) (lf 3162407) (lf 13422411848)) (node (lf 97926681115941660810297348) (lf 16443547845) (lf 3187075) (lf 8053702708)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855446073854818779212) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1035937878814244998) (lf 16577781959) (lf 1135014318145765392)) (node (node (lf 918828891447050372) (lf 1071971070926241872) (lf 918828891447050372) (lf 918828891447050372)) (lf 61028197523471) (lf 1657386792662171728) (lf 117660831105102)) (node (node (lf 1026915284114751620) (lf 17181016076) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 7986667543) (lf 9445872513900345000124) (lf 117659287601196)) (node (node (lf 2056383) (lf 17181474884) (lf 2056383) (lf 2056383)) (lf 15101321431) (lf 3178821) (lf 131955623329876))) (node (node (node (lf 1409359877) (lf 138004547862536) (lf 1409359877) (lf 1409359877)) (lf 4899512329) (lf 15906726091) (lf 13690830915)) (node (node (lf 783713206245908614) (lf 129749619998728) (lf 783713206245908614) (lf 783713206245908614)) (lf 44535388905489) (lf 16577896691) (lf 123154966773776)) (node (node (lf 15772000427) (lf 180244) (lf 15772000427) (lf 15772000427)) (lf 8120967253) (lf 3285391) (lf 524340)) (node (node (lf 4362592303) (lf 17181868148) (lf 4362592303) (lf 4362592303)) (lf 1876163) (lf 3211609) (lf 1008893184392462366))) (node (node (node (lf 2617319431) (lf 2056214) (lf 2617319431) (lf 2617319431)) (lf 1663051) (lf 139104396091565) (lf 16107724912)) (node (node (lf 115460667555987) (lf 1044942872669356040) (lf 115460667555987) (lf 115460667555987)) (lf 123709085524113) (lf 139104664461525) (lf 918813493921579024)) (node (node (lf 61026049777679) (lf 15838576662) (lf 61026049777679) (lf 61026049777679)) (lf 1827027) (lf 3211543) (lf 983094)) (node (node (lf 21475369020) (lf 1153051260267364422) (lf 21475369020) (lf 21475369020)) (lf 7315693637) (lf 3211625) (lf 1135001672419835948))) (node (node (node (lf 1188989885118226438) (lf 15570526312) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 114912724033677) (lf 7449960495) (lf 918841537910636588)) (node (node (lf 1843359) (lf 1071986461069115400) (lf 1843359) (lf 1843359)) (lf 16309182611) (lf 135805928259798) (lf 109961766567966)) (node (node (lf 65424633258007) (lf 1153056755543883812) (lf 65424633258007) (lf 65424633258007)) (lf 15101305045) (lf 3309863) (lf 13422755912)) (node (lf 125908377247941) (lf 7986815079) (lf 3416479) (lf 1135030259721961524)))) (node (node (node (node (lf 1335429) (lf 123153356161102) (lf 1335429) (lf 1335429)) (lf 4899528773) (lf 13282196222757368004680) (lf 11544059948)) (node (node (lf 43432789811215) (lf 140754334613612) (lf 43432789811215) (lf 43432789811215)) (lf 1712209) (lf 141303419363561) (lf 1080981571400237142)) (node (node (lf 11745419399) (lf 1153035863212032012) (lf 11745419399) (lf 11745419399)) (lf 135804653068487) (lf 210014640521278) (lf 11677368366)) (node (node (lf 2056347) (lf 134153707094086) (lf 2056347) (lf 2056347)) (lf 1585320401457348688) (lf 3342661) (lf 131955757547606))) (node (node (node (lf 2483134469) (lf 10403020812) (lf 2483134469) (lf 2483134469)) (lf 57729796874249) (lf 1941613) (lf 639043)) (node (node (lf 44531361898509) (lf 11140382728) (lf 44531361898509) (lf 44531361898509)) (lf 62128917192777) (lf 16577880243) (lf 711647909585862672)) (node (node (lf 11068316684945203691532) (lf 13959299092) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 1549304248956272724) (lf 3547567) (lf 14227767348)) (node (node (lf 4228309023) (lf 1153030369411907652) (lf 4228309023) (lf 4228309023)) (lf 1892547) (lf 3473755) (lf 1008893184392675358))) (node (node (node (lf 4764852231) (lf 747687708499165220) (lf 4764852231) (lf 4764852231)) (lf 1053954476615417994) (lf 130307497500845) (lf 16912769148)) (node (node (lf 10256777044238822162438) (lf 936857579513495560) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 1008921229187940496) (lf 134706416615636) (lf 9298077826646756917264)) (node (node (lf 1071961176664260774) (lf 1062977062656868374) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1728715) (lf 3440927) (lf 639040)) (node (node (lf 680003) (lf 1153052360450097232) (lf 680003) (lf 680003)) (lf 6778560549) (lf 3342703) (lf 95665565319214))) (node (node (node (lf 9597722763) (lf 15973179502) (lf 9597722763) (lf 9597722763)) (lf 130305886822541) (lf 132507192090799) (lf 1008901984982138926)) (node (node (lf 319523) (lf 78074720927756) (lf 319523) (lf 319523)) (lf 7852433429) (lf 8121147497) (lf 117658348077086)) (node (node (lf 516157) (lf 129753513033766) (lf 516157) (lf 516157)) (lf 16980353237) (lf 3506479) (lf 117661435084876)) (node (lf 8412670170696942895236) (lf 7449927751) (lf 3383707) (lf 109959216431168)))) (node (node (node (node (lf 1335431) (lf 9298167936022699835476) (lf 1335431) (lf 1335431)) (lf 44535120453641) (lf 16175145191) (lf 1335348)) (node (node (lf 43432789794823) (lf 9395339272) (lf 43432789794823) (lf 43432789794823)) (lf 53331750412361) (lf 141303419314385) (lf 9664102416)) (node (node (lf 15637733541) (lf 114358739402766) (lf 15637733541) (lf 15637733541)) (lf 135254360342726) (lf 17249042656) (lf 11677581358)) (node (node (lf 4362575917) (lf 130855843250256) (lf 4362575917) (lf 4362575917)) (lf 17248821469) (lf 3293511) (lf 15033368672))) (node (node (node (lf 4630814725) (lf 10403037198) (lf 4630814725) (lf 4630814725)) (lf 128107132035271) (lf 132507057873101) (lf 14362632278)) (node (node (lf 114908697059469) (lf 13959299080) (lf 114908697059469) (lf 114908697059469)) (lf 101553901283135817486237712) (lf 66528306159669) (lf 774698305979777040)) (node (node (lf 846771849111306380) (lf 1062977062656868372) (lf 846771849111306380) (lf 846771849111306380)) (lf 761931) (lf 3293449) (lf 983092)) (node (node (lf 516127) (lf 1153035866970128452) (lf 516127) (lf 516127)) (lf 1925283) (lf 3490145) (lf 1008893186003435550))) (node (node (node (lf 11208351879) (lf 16845684774) (lf 11208351879) (lf 11208351879)) (lf 59928820162573) (lf 8855504637150434525356) (lf 900827138461597726)) (node (node (lf 1302683) (lf 1044949469739221000) (lf 1302683) (lf 1302683)) (lf 8855446076609772716176) (lf 8121147479) (lf 954842293893496848)) (node (node (lf 3691421747) (lf 108862657576996) (lf 3691421747) (lf 3691421747)) (lf 1663131) (lf 3195173) (lf 16107044928)) (node (node (lf 1728707) (lf 1153056760912593012) (lf 1728707) (lf 1728707)) (lf 15638241445) (lf 3252619) (lf 8053588020))) (node (node (node (lf 1155085) (lf 16510050422) (lf 1155085) (lf 1155085)) (lf 8707854109071898132620) (lf 1080995317913796782) (lf 918844288233209928)) (node (node (lf 1466531) (lf 90169349013516) (lf 1466531) (lf 1466531)) (lf 1098999269653364932) (lf 2056427) (lf 138549069316126)) (node (node (lf 11584834534455200006170) (lf 8707908129171172032550) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 794719) (lf 3359031) (lf 14227767374)) (node (lf 98530627489893313900199942) (lf 6912794663) (lf 3506559) (lf 138546787582016))))) (node (node (node (node (node (lf 155655) (lf 1008918473160114252) (lf 155655) (lf 155655)) (lf 118210990497927) (lf 16577847527) (lf 878296495001272336)) (node (node (lf 918813498284261508) (lf 1130534361642156102) (lf 918813498284261508) (lf 918813498284261508)) (lf 61028331806735) (lf 62129856946257) (lf 1080973874818842696)) (node (node (lf 10773348927598900822020) (lf 130851279847436) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 1761367) (lf 141304224653533) (lf 112161729380396)) (node (node (lf 2056381) (lf 130855037943876) (lf 2056381) (lf 2056381)) (lf 778319) (lf 3408193) (lf 16912449614))) (node (node (node (lf 7158066364012550996100) (lf 114359611817992) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 57729796874309) (lf 1080992019110461640) (lf 1597504)) (node (node (lf 711647915559436422) (lf 1062927584632881160) (lf 711647915559436422) (lf 711647915559436422)) (lf 62127843434513) (lf 1990771) (lf 9664315408)) (node (node (lf 3020251147) (lf 8781587005880947834894) (lf 3020251147) (lf 3020251147)) (lf 8120967255) (lf 3195139) (lf 11677925422)) (node (node (lf 16980091053) (lf 135255768875116) (lf 16980091053) (lf 16980091053)) (lf 1892581) (lf 3178833) (lf 8264916051025648255006))) (node (node (node (lf 1105927) (lf 1269780) (lf 1105927) (lf 1105927)) (lf 127556839325892) (lf 132507057823949) (lf 15033983072)) (node (node (lf 1543675923) (lf 2097160) (lf 1543675923) (lf 1543675923)) (lf 123709085556881) (lf 68727329169461) (lf 954842291477315600)) (node (node (lf 1062952877763625100) (lf 13288128534) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 1810635) (lf 3195157) (lf 14227767350)) (node (node (lf 175926223028284) (lf 8707800060372300988486) (lf 175926223028284) (lf 175926223028284)) (lf 7852597349) (lf 3309923) (lf 94566053576748))) (node (node (node (lf 9740205138888510980100) (lf 16845946950) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 112713566560397) (lf 7584211023) (lf 1135014319085289502)) (node (node (lf 14966579343) (lf 140751447654408) (lf 14966579343) (lf 14966579343)) (lf 14295916691) (lf 113038991888536552793096246) (lf 10603626526)) (node (node (lf 133052920774802) (lf 134151425392676) (lf 133052920774802) (lf 133052920774802)) (lf 6241820749) (lf 3211559) (lf 117661166649416)) (node (lf 117111747322053) (lf 16443547813) (lf 3219847) (lf 1008922871206674484)))) (node (node (node (node (lf 1106053) (lf 1008918474770874444) (lf 1106053) (lf 1106053)) (lf 8486466154191170060422) (lf 16577781927) (lf 10940039198)) (node (node (lf 918828891648401540) (lf 1130534362313244752) (lf 918828891648401540) (lf 918828891648401540)) (lf 100949364644900102929465414) (lf 1657386792662138960) (lf 123156241842254)) (node (node (lf 1368103) (lf 8560226075896518934540) (lf 1368103) (lf 1368103)) (lf 65426781003799) (lf 9445872513899808129212) (lf 123156845821996)) (node (node (lf 2056371) (lf 114362497499206) (lf 2056371) (lf 2056371)) (lf 15101321375) (lf 3195205) (lf 14228062292))) (node (node (node (lf 2483101701) (lf 17181138952) (lf 2483101701) (lf 2483101701)) (lf 57729259970569) (lf 15906726059) (lf 13691805772)) (node (node (lf 783713206178758790) (lf 180232) (lf 783713206178758790) (lf 783713206178758790)) (lf 62128917192781) (lf 16443662547) (lf 131951059927056)) (node (node (lf 15772016811) (lf 11006148628) (lf 15772016811) (lf 15772016811)) (lf 8120868937) (lf 3293443) (lf 13422362676)) (node (node (lf 4362592287) (lf 17181884534) (lf 4362592287) (lf 4362592287)) (lf 1876131) (lf 3277145) (lf 86869472083998))) (node (node (node (lf 4764803079) (lf 114359611818006) (lf 4764803079) (lf 4764803079)) (lf 5302231115) (lf 132507057627309) (lf 1335416)) (node (node (lf 1243039678052057092) (lf 1062957271447273480) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 132505178546321) (lf 1135041812513980628) (lf 79170072215568)) (node (node (lf 11142328850567594852366) (lf 15972810774) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1827019) (lf 3277079) (lf 16912449590)) (node (node (lf 565315) (lf 1153056757825585222) (lf 565315) (lf 565315)) (lf 7315693605) (lf 3309929) (lf 954858784151732270))) (node (node (node (lf 1188989885118226436) (lf 16846225512) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 130306155323533) (lf 7449927727) (lf 94568939372588)) (node (node (lf 1843345) (lf 1099008059235991560) (lf 1843345) (lf 1843345)) (lf 1744981) (lf 16577773782) (lf 112160789856286)) (node (node (lf 65424633159703) (lf 107763280150566) (lf 65424633159703) (lf 65424633159703)) (lf 15101305037) (lf 3326247) (lf 138551887888456)) (node (lf 8412670172896167502018) (lf 7047274567) (lf 3506557) (lf 138546787582004)))) (node (node (node (node (lf 1597573) (lf 131949449314382) (lf 1597573) (lf 1597573)) (lf 40136939708425) (lf 13282196226605860044872) (lf 11543273516)) (node (node (lf 43433863553039) (lf 1130538762373087342) (lf 43433863553039) (lf 43433863553039)) (lf 53331750412365) (lf 132507192074449) (lf 131949449314371)) (node (node (lf 15503581351) (lf 90169483231246) (lf 15503581351) (lf 15503581351)) (lf 1108007568553951430) (lf 210014103650366) (lf 11677466670)) (node (node (lf 9224227824150015983770) (lf 135253218738246) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 15101321425) (lf 3162439) (lf 14362280022))) (node (node (node (lf 4630618117) (lf 16845471756) (lf 4630618117) (lf 4630618117)) (lf 7047028745) (lf 68727060930637) (lf 1597518)) (node (node (lf 44531361898505) (lf 1062940778772611080) (lf 44531361898505) (lf 44531361898505)) (lf 53331750363153) (lf 16309182643) (lf 711647910256951312)) (node (node (lf 130303739125901) (lf 15972810772) (lf 130303739125901) (lf 130303739125901)) (lf 1549304248956272712) (lf 3178761) (lf 14362001460)) (node (node (lf 516151) (lf 8560226106682844512324) (lf 516151) (lf 516151)) (lf 1892515) (lf 3318163) (lf 86869472296990))) (node (node (node (lf 2617434119) (lf 11007123492) (lf 2617434119) (lf 2617434119)) (lf 1679437) (lf 139104127393965) (lf 16912449603)) (node (node (lf 1269787) (lf 1044943972181000200) (lf 1269787) (lf 1269787)) (lf 1080978823225868432) (lf 138554908639444) (lf 1080943082922950672)) (node (node (lf 1071952929991475342) (lf 140753998102550) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 2056403) (lf 3473695) (lf 14227767360)) (node (node (lf 1614019) (lf 1153055658985029712) (lf 1614019) (lf 1614019)) (lf 15906709733) (lf 3375473) (lf 1008901982096457774))) (node (node (node (lf 13624254603) (lf 16846274670) (lf 13624254603) (lf 13624254603)) (lf 8707854109071898132676) (lf 132507192058031) (lf 123156241842228)) (node (node (lf 1351843) (lf 936825693675880460) (lf 1351843) (lf 1351843)) (lf 64327135043605) (lf 8121131113) (lf 123155906297886)) (node (node (lf 499763) (lf 134151559610406) (lf 499763) (lf 499763)) (lf 16980353229) (lf 3522863) (lf 131955086458956)) (node (lf 8412670172895966150788) (lf 7449927719) (lf 3408255) (lf 112155421147200)))) (node (node (node (node (lf 1597575) (lf 1008923972329013334) (lf 1597575) (lf 1597575)) (lf 7047028807) (lf 15638257865) (lf 1335350)) (node (node (lf 43433863667727) (lf 936825693675814920) (lf 43433863667727) (lf 43433863667727)) (lf 62127843434569) (lf 9445818464107210014928) (lf 9664118800)) (node (node (lf 1908903) (lf 129751902421006) (lf 1908903) (lf 1908903)) (lf 135254830145734) (lf 141304157569248) (lf 116559910174766)) (node (node (lf 8389140541) (lf 134154378182736) (lf 8389140541) (lf 8389140541)) (lf 17248821457) (lf 3457357) (lf 138553498501216))) (node (node (node (lf 11074117765) (lf 16845488142) (lf 11074117765) (lf 11074117765)) (lf 128107132035269) (lf 132507057873069) (lf 14362001475)) (node (node (lf 14026940559) (lf 15838576648) (lf 14026940559) (lf 14026940559)) (lf 123709085556937) (lf 68727597867093) (lf 774698308798349328)) (node (node (lf 1062952877763674276) (lf 140753998102548) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 778267) (lf 3326217) (lf 16912449588)) (node (node (lf 12819226783) (lf 8707908145663846449220) (lf 12819226783) (lf 12819226783)) (lf 1990851) (lf 3514795) (lf 1134993975838441502))) (node (node (node (lf 13355835527) (lf 140754334040102) (lf 13355835527) (lf 13355835527)) (lf 59928551661581) (lf 9298240007368015970476) (lf 918841536971112478)) (node (node (lf 1269907) (lf 1062963868517138440) (lf 1269907) (lf 1269907)) (lf 5839167571) (lf 8121147447) (lf 9298113855443775946768)) (node (node (lf 3557187603) (lf 114360215797796) (lf 3557187603) (lf 3557187603)) (lf 9224371956932425629850) (lf 3260709) (lf 983104)) (node (lf 1613893) (lf 16443613413) (lf 3277175) (lf 138546787123252))) (node (node (node (lf 42334217707533) (lf 16846340214) (lf 42334217707533) (lf 42334217707533)) (lf 8707854107422429315212) (lf 131957436268718) (lf 109962102161480)) (node (node (lf 1351717) (lf 91268860657676) (lf 1351717) (lf 1351717)) (lf 120960574963908) (lf 2072701) (lf 11543150636)) (node (node (lf 1564861) (lf 1153056755678101542) (lf 1564861) (lf 1564861)) (lf 6510338079) (lf 3424567) (lf 14362001486)) (node (lf 98531217785703672605851654) (lf 16040927463) (lf 3539327) (lf 7822338331533634011208))))) (node (node (node (node (node (lf 548871) (lf 8265096220299510841420) (lf 548871) (lf 548871)) (lf 1035945575462789314) (lf 16040911047) (lf 900827137522073616)) (node (node (lf 7527046280383705464964) (lf 140754334302278) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 61028197556295) (lf 62129856913489) (lf 112163272900684)) (node (node (lf 11611185285) (lf 134149814779916) (lf 11611185285) (lf 11611185285)) (lf 7986667591) (lf 141304224653501) (lf 11543363628)) (node (node (lf 1564843) (lf 134153572876356) (lf 1564843) (lf 1564843)) (lf 6375989279) (lf 3506497) (lf 117661971955796))) (node (node (node (lf 1089541) (lf 138002668584968) (lf 1089541) (lf 1089541)) (lf 44535120437257) (lf 7449976939) (lf 13422362691)) (node (node (lf 783705509597364358) (lf 163848) (lf 783705509597364358) (lf 783705509597364358)) (lf 53331750395977) (lf 7986913395) (lf 116557896908816)) (node (node (lf 7181017131) (lf 9076734911060837531662) (lf 7181017131) (lf 7181017131)) (lf 8120885321) (lf 3219847) (lf 138550143057966)) (node (node (lf 1564735) (lf 134156391448686) (lf 1564735) (lf 1564735)) (lf 1925349) (lf 3195219) (lf 783713204634501150))) (node (node (node (lf 1006706695) (lf 2056212) (lf 1006706695) (lf 1006706695)) (lf 127557309112518) (lf 132507057823917) (lf 16107462768)) (node (node (lf 5570224147) (lf 891820483057057800) (lf 5570224147) (lf 5570224147)) (lf 132505178579089) (lf 112434528969722038816768052) (lf 79172890689552)) (node (node (lf 1433647) (lf 13959299094) (lf 1433647) (lf 1433647)) (lf 2056413) (lf 3277077) (lf 15033172022)) (node (node (lf 175926223028284) (lf 8781587036667273412678) (lf 175926223028284) (lf 175926223028284)) (lf 7047258181) (lf 3342691) (lf 1008900882584829996))) (node (node (node (lf 9740205138888510980100) (lf 13959913552) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 130305886871693) (lf 7584210991) (lf 94568939159596)) (node (node (lf 999903581552459918) (lf 1062977062656868360) (lf 999903581552459918) (lf 999903581552459918)) (lf 16309215443) (lf 16577872102) (lf 10603642910)) (node (node (lf 64324987297813) (lf 135250937036836) (lf 64324987297813) (lf 64324987297813)) (lf 8389369941) (lf 3227943) (lf 123158724870216)) (node (lf 112713432342661) (lf 15369543845) (lf 3375485) (lf 116556286296116)))) (node (node (node (node (lf 1138821) (lf 116556286296142) (lf 1138821) (lf 1138821)) (lf 1035945575395639430) (lf 15503777959) (lf 10603749406)) (node (node (lf 1171471) (lf 140754334384208) (lf 1171471) (lf 1171471)) (lf 100948774286038799349235726) (lf 132507192107241) (lf 131954482479182)) (node (node (lf 10847144907794593103878) (lf 9002947933666353479692) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 65426780905495) (lf 9335178535360133824700) (lf 131952938975276)) (node (node (lf 1400987) (lf 129755660517446) (lf 1400987) (lf 1400987)) (lf 14967038111) (lf 3260741) (lf 138552693194836))) (node (node (node (lf 4630585349) (lf 85221546573836) (lf 4630585349) (lf 4630585349)) (lf 7047094345) (lf 16040943819) (lf 639011)) (node (node (lf 1187857) (lf 129749620015112) (lf 1187857) (lf 1187857)) (lf 53331750395921) (lf 16443662515) (lf 9664659472)) (node (node (lf 1417261) (lf 13153894420) (lf 1417261) (lf 1417261)) (lf 8120967241) (lf 3350935) (lf 13690830900)) (node (node (lf 532543) (lf 7674737355146901635140) (lf 532543) (lf 532543)) (lf 1925351) (lf 3342681) (lf 1134993975837884446))) (node (node (node (lf 1543626759) (lf 130852286480406) (lf 1543626759) (lf 1543626759)) (lf 15772262603) (lf 139104127590605) (lf 983107)) (node (node (lf 10182981059645083369476) (lf 1098986069003108360) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 132506252353681) (lf 138554908754148) (lf 918813494055895056)) (node (node (lf 131403384938639) (lf 2097174) (lf 131403384938639) (lf 131403384938639)) (lf 2056415) (lf 3326231) (lf 13422362688)) (node (node (lf 581699) (lf 8707908152260916215888) (lf 581699) (lf 581699)) (lf 7852564549) (lf 3195245) (lf 900815588220796974))) (node (node (node (lf 1006739467) (lf 15838961772) (lf 1006739467) (lf 1006739467)) (lf 130306960629957) (lf 7449731119) (lf 107213927071788)) (node (node (lf 15033680016) (lf 140753326931976) (lf 15033680016) (lf 15033680016)) (lf 7852433477) (lf 66528440393833) (lf 10603839518)) (node (node (lf 11437512784544503578662) (lf 108862791794726) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 16980386013) (lf 3391789) (lf 13690847308)) (node (lf 7822338331541218279556) (lf 7047274535) (lf 3539325) (lf 123153356161078)))) (node (node (node (node (lf 1138823) (lf 138546787582030) (lf 1138823) (lf 1138823)) (lf 5436416071) (lf 13282196226605860028488) (lf 11678277678)) (node (node (lf 25840603750411) (lf 140754334629998) (lf 25840603750411) (lf 25840603750411)) (lf 62127843434573) (lf 141303419347177) (lf 86871082516496)) (node (node (lf 1035923583015338118) (lf 107761669537806) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 122060220809414) (lf 141304224686305) (lf 109962840309806)) (node (node (lf 1548349) (lf 17181491270) (lf 1548349) (lf 1548349)) (lf 17248821471) (lf 3211591) (lf 138552827412566))) (node (node (node (lf 2483200005) (lf 140747891376140) (lf 2483200005) (lf 2483200005)) (lf 114912455614661) (lf 68726792233005) (lf 14228414548)) (node (node (lf 44531361882121) (lf 13153894408) (lf 44531361882121) (lf 44531361882121)) (lf 62127843385361) (lf 2007157) (lf 711647914015047696)) (node (node (lf 130303739076749) (lf 2097172) (lf 130303739076749) (lf 130303739076749)) (lf 1549304248956256328) (lf 3211529) (lf 15033172020)) (node (node (lf 4228243487) (lf 8707800059272789360708) (lf 4228243487) (lf 4228243487)) (lf 1990891) (lf 3375457) (lf 954849990474891294))) (node (node (node (lf 4764917767) (lf 16845668388) (lf 4764917767) (lf 4764917767)) (lf 59928820162629) (lf 9298240007368016167116) (lf 774708756708950046)) (node (node (lf 253979) (lf 1062958370958917640) (lf 253979) (lf 253979)) (lf 1080987069898653840) (lf 2023543) (lf 79172890902544)) (node (node (lf 1071961176664260750) (lf 91270471270436) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1728667) (lf 3490079) (lf 14362001472)) (node (node (lf 1630403) (lf 1153056758496673872) (lf 1630403) (lf 1630403)) (lf 16443580645) (lf 3482023) (lf 1080959576134516782))) (node (node (node (lf 13624270987) (lf 16375832692) (lf 13624270987) (lf 13624270987)) (lf 8117504253868195217548) (lf 131957436268774) (lf 131948912074806)) (node (node (lf 1368227) (lf 9395421196) (lf 1368227) (lf 1368227)) (lf 134704470319301) (lf 2072827) (lf 131951999451166)) (node (node (lf 499755) (lf 17181229094) (lf 499755) (lf 499755)) (lf 1135030266232471756) (lf 3375413) (lf 13691191372)) (node (lf 1630279) (lf 7986798663) (lf 3441023) (lf 116556286296128)))) (node (node (node (node (lf 1335435) (lf 1135030259722158176) (lf 1335435) (lf 1335435)) (lf 4899528713) (lf 16175145189) (lf 548918)) (node (node (lf 81605370723237347941498886) (lf 1062926485121237000) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 44535523123217) (lf 1153054011731837160) (lf 9664200720)) (node (node (lf 1908901) (lf 130851414065166) (lf 1908901) (lf 1908901)) (lf 1108007568553951430) (lf 17248944352) (lf 117659421818926)) (node (node (lf 4094074925) (lf 135253889826896) (lf 4094074925) (lf 4094074925)) (lf 1153045214564942032) (lf 3359055) (lf 16107110512))) (node (node (node (lf 13221601413) (lf 1071941932995690510) (lf 13221601413) (lf 13221601413)) (lf 1044949476249747652) (lf 139104127639757) (lf 14362894422)) (node (node (lf 14026940557) (lf 15972810760) (lf 14026940557) (lf 14026940557)) (lf 132505178579145) (lf 68727597867061) (lf 783705505234534416)) (node (node (lf 1062944631225090188) (lf 11006148630) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 12765570287955020955674) (lf 3162383) (lf 524342)) (node (node (lf 12819218590) (lf 1153049061109858372) (lf 12819218590) (lf 12819218590)) (lf 1990819) (lf 3539297) (lf 94562295382060))) (node (node (node (lf 13356032135) (lf 13154607172) (lf 13356032135) (lf 13356032135)) (lf 100344827939109294114947084) (lf 9298226494919463764140) (lf 107212987547678)) (node (node (lf 1269899) (lf 1071971067906097160) (lf 1269899) (lf 1269899)) (lf 102158438002440724053245970) (lf 66528440148023) (lf 1134986279257047056)) (node (node (lf 7717953587) (lf 127554355527716) (lf 7717953587) (lf 7717953587)) (lf 6510321749) (lf 3309861) (lf 16912449600)) (node (lf 97926090784102505085681668) (lf 15906676933) (lf 3342711) (lf 954873077803057204))) (node (node (node (lf 112711552868493) (lf 2097307) (lf 112711552868493) (lf 112711552868493)) (lf 8707854109071898083468) (lf 131957436235950) (lf 109964249645128)) (node (node (lf 29140078338053) (lf 107761535320076) (lf 29140078338053) (lf 29140078338053)) (lf 134155184283858) (lf 1711436585662906428) (lf 11543167020)) (node (node (lf 1548467) (lf 108864805060676) (lf 1548467) (lf 1548467)) (lf 6376054863) (lf 3359035) (lf 15033172046)) (node (lf 98531217821732469624815622) (lf 16577798375) (lf 10939924496) (lf 918844283200045128))))) (node (node (node (node (node (lf 155659) (lf 8265105227498765598796) (lf 155659) (lf 155659)) (lf 963880284776317062) (lf 16040911015) (lf 918841536031588368)) (node (node (lf 918828891648401546) (lf 1044949473161969744) (lf 918828891648401546) (lf 918828891648401546)) (lf 61029271330887) (lf 62129722695761) (lf 1135019269370642508)) (node (node (lf 15369347237) (lf 135249326424076) (lf 15369347237) (lf 15369347237)) (lf 5839052823) (lf 9445872513900345131196) (lf 116559775957036)) (node (node (lf 1564827) (lf 135253084520516) (lf 1564827) (lf 1564827)) (lf 778271) (lf 3522881) (lf 123159530176596))) (node (node (node (lf 872488965) (lf 127553751547912) (lf 872488965) (lf 872488965)) (lf 7047028805) (lf 16040960235) (lf 13423370312)) (node (node (lf 783713206245908618) (lf 114354578161672) (lf 783713206245908618) (lf 783713206245908618)) (lf 62127843418185) (lf 7986896979) (lf 117657408552976)) (node (node (lf 11745468587) (lf 1153035863346249742) (lf 11745468587) (lf 11745468587)) (lf 6510256201) (lf 3260675) (lf 442420)) (node (node (lf 4362592311) (lf 17181818990) (lf 4362592311) (lf 4362592311)) (lf 1990885) (lf 3178841) (lf 954849988058710046))) (node (node (node (lf 1543577607) (lf 1269782) (lf 1543577607) (lf 1543577607)) (lf 127557309112516) (lf 139104396091597) (lf 16107044931)) (node (node (lf 14161436819) (lf 936856480001851400) (lf 14161436819) (lf 14161436819)) (lf 132506252353737) (lf 139104664576213) (lf 1134986279256490000)) (node (node (lf 61026049810471) (lf 15570108438) (lf 61026049810471) (lf 61026049810471)) (lf 1810587) (lf 3162391) (lf 16107044918)) (node (node (lf 21475369022) (lf 1153049061244076102) (lf 21475369022) (lf 21475369022)) (lf 7047258149) (lf 3178857) (lf 1080958476622889004))) (node (node (node (lf 1188989884648439812) (lf 16846028880) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 130306155323589) (lf 62129856700463) (lf 918828892922937388)) (node (node (lf 1302673) (lf 140753058463752) (lf 1302673) (lf 1302673)) (lf 14430134419) (lf 16577872086) (lf 10603724830)) (node (node (lf 11363716799950764785700) (lf 17181212708) (lf 11363716799950764785700) (lf 11363716799950764785700)) (lf 8389369933) (lf 3260711) (lf 131954818023496)) (node (lf 117111478853765) (lf 7449944167) (lf 3391869) (lf 123153356161076)))) (node (node (node (node (lf 1204357) (lf 1080987063388209230) (lf 1204357) (lf 1204357)) (lf 1646665) (lf 13282160193960349040712) (lf 13087522846)) (node (node (lf 25840603766799) (lf 1130533264412213352) (lf 25840603766799) (lf 25840603766799)) (lf 100949364644900102929465358) (lf 132507192107217) (lf 138551552344142)) (node (node (lf 10847144912192639614982) (lf 9076734909961325903884) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 135804116164807) (lf 210014640652350) (lf 11543707692)) (node (node (lf 2056363) (lf 130855172161606) (lf 2056363) (lf 2056363)) (lf 1843297) (lf 3293509) (lf 123159664394326))) (node (node (node (lf 1409392645) (lf 738675560435449868) (lf 1409392645) (lf 1409392645)) (lf 5436416009) (lf 9224444023324234301610) (lf 1335374)) (node (node (lf 9346855575561) (lf 11006148616) (lf 9346855575561) (lf 9346855575561)) (lf 62127843418129) (lf 16577880275) (lf 138548129792016)) (node (node (lf 59926403915789) (lf 13288128532) (lf 59926403915789) (lf 59926403915789)) (lf 1549291054145634376) (lf 3482023) (lf 639028)) (node (node (lf 4228309039) (lf 8560181070686570725444) (lf 4228309039) (lf 4228309039)) (lf 1990887) (lf 3359067) (lf 1008893184392478750))) (node (node (node (lf 2617368583) (lf 17181925398) (lf 2617368583) (lf 2617368583)) (lf 13758980235) (lf 139104127590573) (lf 1597560)) (node (node (lf 47832447049751) (lf 140750642249736) (lf 47832447049751) (lf 47832447049751)) (lf 1080987069898653896) (lf 138554908754132) (lf 918813496874467344)) (node (node (lf 855780147877691534) (lf 140751447654422) (lf 855780147877691534) (lf 855780147877691534)) (lf 1826971) (lf 3359007) (lf 13690830912)) (node (node (lf 614467) (lf 1153049061915164752) (lf 614467) (lf 614467)) (lf 7852564517) (lf 3285391) (lf 8855337970971087274030))) (node (node (node (lf 2885804043) (lf 16846258284) (lf 2885804043) (lf 2885804043)) (lf 121509793800333) (lf 110620845065368920025317422) (lf 900815593925050414)) (node (node (lf 303139) (lf 140753998102536) (lf 303139) (lf 303139)) (lf 5704818709) (lf 8121147509) (lf 116558836432926)) (node (node (lf 11437512784544503578646) (lf 114360350015526) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 14832804045) (lf 3457327) (lf 116561923440716)) (node (lf 8412634141899923931268) (lf 7986864231) (lf 3359103) (lf 954873077803057216)))) (node (node (node (node (lf 1204359) (lf 1008922872817385556) (lf 1204359) (lf 1204359)) (lf 57729796874311) (lf 132506789404873) (lf 11677491246)) (node (node (lf 25840603750407) (lf 140754334695542) (lf 25840603750407) (lf 25840603750407)) (lf 44535523155985) (lf 132507057856721) (lf 94567664025616)) (node (node (lf 1368229) (lf 108861181181966) (lf 1368229) (lf 1368229)) (lf 135254830145746) (lf 17249042672) (lf 112161863598126)) (node (node (lf 4362575925) (lf 129756331606096) (lf 4362575925) (lf 4362575925)) (lf 15101305041) (lf 3260743) (lf 131956428636256))) (node (node (node (lf 4630683653) (lf 747682759824424974) (lf 4630683653) (lf 4630683653)) (lf 128106595147973) (lf 110016824881924623630630988) (lf 14227767363)) (node (node (lf 9731956877) (lf 13288128520) (lf 9731956877) (lf 9731956877)) (lf 62128917192721) (lf 68727597867123) (lf 9297870661063897497616)) (node (node (lf 130304812884109) (lf 140751447654420) (lf 130304812884109) (lf 130304812884109)) (lf 778333) (lf 3260681) (lf 16107044916)) (node (node (lf 516143) (lf 9002947964452679057476) (lf 516143) (lf 516143)) (lf 1925315) (lf 3408225) (lf 9298113863140357341214))) (node (node (node (lf 4765048839) (lf 11141341222) (lf 4765048839) (lf 4765048839)) (lf 44535388872717) (lf 9298240007368016167084) (lf 89620801306654)) (node (node (lf 221203) (lf 140750776483848) (lf 221203) (lf 221203)) (lf 1080987069898621072) (lf 66528440377399) (lf 1134986279256702992)) (node (node (lf 1071961176664227982) (lf 107763145932836) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 2056395) (lf 3178789) (lf 15033172032)) (node (node (lf 1663171) (lf 1153056760107286632) (lf 1663171) (lf 1663171)) (lf 15638241477) (lf 3277173) (lf 116553870213172))) (node (node (node (lf 13624500363) (lf 16846323828) (lf 13624500363) (lf 13624500363)) (lf 8707800064226900869260) (lf 1080995317913796782) (lf 123156241842240)) (node (node (lf 1400995) (lf 936825693675896844) (lf 1400995) (lf 1400995)) (lf 134705007206597) (lf 2056435) (lf 10604183582)) (node (node (lf 417835) (lf 1153035864956862502) (lf 417835) (lf 417835)) (lf 6510338127) (lf 3391797) (lf 138552156323916)) (node (lf 47834058006599) (lf 7986798631) (lf 3473791) (lf 1135023662652096576)))) (node (node (node (node (lf 1597579) (lf 1269768) (lf 1597579) (lf 1597579)) (lf 57729259986953) (lf 15638241481) (lf 1335360)) (node (node (lf 96217938911371) (lf 9529573384) (lf 96217938911371) (lf 96217938911371)) (lf 62128917192783) (lf 1085498367919587536) (lf 109960827043856)) (node (node (lf 15570616484) (lf 17181032462) (lf 15570616484) (lf 15570616484)) (lf 6510272597) (lf 141304157569248) (lf 123156980039726)) (node (node (lf 8389107765) (lf 17181573200) (lf 8389107765) (lf 8389107765)) (lf 843877) (lf 3457359) (lf 138554572243056))) (node (node (node (lf 13221798021) (lf 1130534357884059662) (lf 13221798021) (lf 13221798021)) (lf 114362699792580) (lf 139104127639725) (lf 15033720928)) (node (node (lf 114358941237388) (lf 16375513096) (lf 114358941237388) (lf 114358941237388)) (lf 114912724066449) (lf 66528306044981) (lf 8855220860888101011472)) (node (node (lf 1062952877763674252) (lf 11140382742) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 1827037) (lf 3244303) (lf 13690830902)) (node (node (lf 175926223028284) (lf 1153051260133146692) (lf 175926223028284) (lf 175926223028284)) (lf 8929278100447367282850) (lf 3162467) (lf 1135001672419278892))) (node (node (node (lf 40133315338247) (lf 16845930564) (lf 40133315338247) (lf 40133315338247)) (lf 114912724082885) (lf 9298240007367613317292) (lf 963877533244899358)) (node (node (lf 10551960982613777399830) (lf 1098992666072973320) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 14430150867) (lf 7986896951) (lf 94568603549726)) (node (node (lf 7717969971) (lf 129753378816036) (lf 7717969971) (lf 7717969971)) (lf 6510321741) (lf 3326245) (lf 112163608428616)) (node (lf 97926681079912863791333380) (lf 15906676901) (lf 3449251) (lf 109959216431156))) (node (node (node (lf 112711552835717) (lf 2097403) (lf 112711552835717) (lf 112711552835717)) (lf 61028331806791) (lf 131407344877742) (lf 963880282359513160)) (node (node (lf 55528894341157) (lf 108861046964236) (lf 55528894341157) (lf 55528894341157)) (lf 134154714497220) (lf 1711436585126035516) (lf 11543248940)) (node (node (lf 1548459) (lf 114362363281476) (lf 1548459) (lf 1548459)) (lf 778327) (lf 3350935) (lf 16107044942)) (node (lf 98531217821735768159698950) (lf 15638257863) (lf 9664225296) (lf 1080973869248528456))))))
set_option maxRecDepth 524288 in
private def p15721 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe8219ec5b10679149e2d7833c85bb169416e40098a4e0022295c52b00110c6e28083db063528f6202820480a3014454845dd843a1772104c1d5041128b60798a5e82030f2c080408b81b2022a4a1c1d71285142e27a850a94370e1451e450983a628b217bc1d305ed032606d80c884a3075c128410981e604220f6c1d303d907ce0e981f2885f13e4217450789ea1422105c4f50a0d058e0ea820a81f303e40b140e581b20392286c4f50a1907be0e981ee83d7074c0f54a0380ba286a2c7c1d30b1d09a61b98a0282ff09a40f7414385be0c4a09ec13d02fe050a3dfc05301e22a343df8a6694d7089c5354a9f881228aa54ec03714d52a6e2028a2a94a30fa45288564950b109c22a456b87ba2a122a6c57f0ad501ae271806b0a992946528841094e329c42074a6b83960f145354a99805a019a547c1cd151d2a5e0788149021907860e581e0821f03c4087459981e22a440a4859894ef02bc03244cb87b6132a530c3c309e62982531c02900cd287602e8a1c927f140422a430f86220c3a003c007013917861bc893e8b9b178c2e6453d8bc214f2186c16b061a298c53b457d88de15ac2bf85d082f317c42be817895030ffc5404a958afe1532549c427091a1162548c3f1051207ea180c4e300d615aa17fc2ff06820c020f8c1d303e1151e2f08546950b074c01e8a848b17162c17785e30b520cd2547c30703f92a3606180d095170ec41d980229513162c2f1853500cd2a1e0ea83d3007a08dc542c27103dd2a0e137826306b52a061eb8a80861f0c3c1ad4a7f81c6028a2eec04b07e917062468a7e80d715fc2ee40698bc617041d0400180d200040354a81846e108a53fc42708f129f62468a26899712a428084ca825704ac0c94a5394a6162a53dc02d05d929e607883f702d6043a53bc0f107f2043a539c30309d116662cc8a7302190fd60e683f5060a07f253ac5b70b2929ce2d9856888ff0ed423f4a71948a171a18dc457076a132a176c1cb079a0bb40f0431986320d2418d4a2380ba288a537c2df062d29b625483e1077d29ae17781e093f3074c4fc456582d615922ecca610096172c03385398b6614e22b2c0f114cd14fe2b285d90a7d29a6078810d0d8e019a533c3ed00a6043a532c4a909d108160ea820494c703443dfc5670a97173c2a5420980b608223dec38d062d134e11d83d70845068626787db03421ef2267c19b032e06643df445f89a60e9c267445b88be0e9422d47f7897a13043fb4a6187d6104252fc3e50211297625483e10999200e1de80228bbf0a8c15b82af100515be2b7814a820303bc018812f02010216038808489d712a426844e789ce0ebc275457b8bbe15ea52dc0710105296606e808294af01c40514a558096293a0fdc1cd03f5175e2ad85cf0bad1b6e07a8407077d1b1e23e85328d871b6c36384bb0d851b6e25e84c10db51566032855914a7178c29a4a5188fa171a527c1cd03f6293603285938b2617842994a4b877e13dc524c4af06b5291e0bc85810be215f20efc1cb03bd29162f0859294870d1c1ac8274948303bc0804a3f829e11e2255c4f70955088e0e583c50446077a255c4ab06b5022e1c680e4810f021c006808a947b03540da809b01c1132626484c7077d28ee0d0843509fd28e61c88a37838a251e2dc85bb0b09142e1b9850a8a4b13d4284850b09520f6c1df4523801214942914943885a094249fc3910a2624a64f385b485ef0f5c0f5405f878e0402001c0470096250c05a8047128a011c024804b008624fc2948235128e2504023805f000624a217ac2f505ee0d6a51ac77500f61c3a519c199140928c60e980f3007e008a517c2df06b528b61ee826d03d520fe11b8004907b20fc41e835a8b1f0f9401f81ee8abf16cc2c745438bc61562294c239000b0ffc5154003878a0014001800105de14a40f0452d8a5a157a065c5a90bc6150c06545ab8b9e16aa03ac0750145081e0ea8206945707541044a298a02147a49fc94303aa24fa512c0ad01d9288e0ea8a248a9f288c2a749f588c205522cfc9f50b3d289e2138474927f250c49f8a25881a082208ac0f50229288e2f885b49443049c0aa4a1f86de0bea106c1d5041928760ea840d0419286e07a840d022916762f8859c8a8b173c2a245e989ea142a2dbc5e30b1514be297859e8adb17a42b6458d8bce16da294c58d0a5215140654a198b1e16cc2ae4a1781b2037405145ef897a067c27e44898ba612222bac5ef0be215d250ac12702a1284e1fe842288a3049c2288107027528461d184e4941f0ebc1da8474941b0e8c1d284749417100c27245d38bde17c42e94a0981ee03e40c94a07824e04fa502c46313c9280e27a81a308a61432500c9fb038115de2f4857693ff075c0ec835a93fb02441c289f093f7179c2c149f987c207c22b0c55708fb17842b0447b88f60eb423e40a9812227aa053c0a7002a02a24fbc5810381161e0e085318a62161a2b9c5310ae516fe1c185128a4314842df83a08adf15bc28949f58baa17da2b7c5f70baa15ba4f9c2df05f9179e2f485e693e303540d581c501c227be2c089ed8be2153a4f5c38501aa118c0dc851301c227a62fc85558b7615524f3c5f10bdd27960d6838313c7144c4f0c1c513bf17bc2f8858083930a7c0e3c377072105c60e48171038d277606a837b0356037a4edc24d04e5) (q (ReplayFast.packedGroup 6 0x14d42db82ed03c221d417583db09d50d66023823304ae009401f88531086298c29a85390a86172c081816510ea096c43c827b8952139212dc3e909e2104212bc3c5078e217401f8852806f036c06e83bb100500ce13381ee80630d6406d834701ba00dc018802303a600cc43282751062074c42e82570c5500ce41880dd01b600dc018802303a6217401981d510c20edc12c83d3031a060424b8211023a04e4429845907a2094c0ef85910a76207c0258066806320c40798853006206040c68139077203d401b827b04b20f4c12d820f084211641298a5310ca290c5858861103e012c2dd80b50a660192529c20f01e6214c11d823910ba21841e885bb0b12077a518c497084516ee07a885707f2291402a884684f7036c06e8a8a806f207c01b83fb04b20f4c0088013084e0efc246827b10ba009441882290b7614a443080030cab012c11485350a6616dc5228a7b07ea21d425488788b77290c22c8105008100de13d885d004a20c440f82290b76219412b8843006e164429d80028b77096424b827b10ba207c1148871004a0f4c418818d030e210c02080030a6a16dc5508037073e094c08c810510ae054422c85bb0caa0eb40a48861155220e232ac05701ba03641098aad0ca909ee12c8831031a060401f8139103e009413d825b08020ffc1fe885710c221e4182859284f7207c1e9820f03ca08ec11b886510c2293c549887084b70f4c43e84950845096612c886d1062096c42e881f04f6083c10e8233146109ee40f803f10a6009455f810084b720c44368359068e0d540ed825b04f6210c17d82ef0edd28c6434800510c119ae0ef8a5300c9199e0238a8c8157037406c80aa8cab02ac41c42598302063409f835901b60d1c06e80d910da20c45188853025e096413d81d3004603d41d9865510ae2c3408088610aae0fe402b847d021a0514055866b013620e212cc853025e036c06e866704b2096c432885d03a6008c07a83ab03de08ec08f4a31906221b41ac80db068e03740798a31004609ec42e825b0c552aae06e80d90156285c0a280ad155519a60d581c28ccf036c06e86670cd2008a586ca2b161708dc08f4b098222044c1064b0788e628aa21cc43908860efa582c1d903aa0c524edc2bd03ca091a1a5c2bd088e0dcc16f81e306960be44ed84c896070b7c17d4b0183a6075c139456f8242024c2b74a3b875e0e8c268456f836e11b42b74417836628ea1a5c417047b080411e415786a20d2c18b415382ae06140a94aff93be144257ec3610bdd2bee17380c895f30d0418b457383720e1c289414b829615cc14749f5811a27d22b8c14b0aaa15c2563c17702cd28ee1bc8ac686cf0d9c51d4489835a118c1c1848895ef111421d83be95c70dfc5714af5835a1442572c38315c92bce0cf84c309f92b7e0d18ade95e30e140dc8ae495df11942894aed869609e2575c3dd03e12ba61a882788aa315ec2a84adf86da2b7a573c3e103dd0b8e17180c895bf145456f4ae588c6144a571c4d90a212b8616f83149583119424441338266064c07c83a715812b7e22485e895bb112c56dc07d027d1226244851295b306e428889e901c12b5e20482048b3f167c1454ad588da144a569c5130b3e0a3a568c2df05f12b3e0c2813a959b0d9425d84fc959713842884ac983662b1e26d85108ae715cc2d04ac584a20d6a561c3db099a2b061da84548b27012410e83f900ce164c0fe411580b2045255fc55d0a72000e00180669537016c54d4a89805a2a241764a6b8052298c5298a6a879b0bcc1e6426f807a09bc0f74aa1805208a45504a7187ca29c255ec49309a52aee25680f895730f9401f81f294ef009c0228a768007000c0004a71807e07c22cdc533148a01522a2c54502050d8e0a48a6082ff08d40bf425d878a097219ec3e7090a09fc538408587a2077c5208253025a021216dc3d7047605fe01e817e84bb07840ef836305b609742cd833c954f0f5c553483f80ba20fa55bc3d508452ad61e881de95670ffc5544aad87e6009c0578aac885f093421745458a8a0332558c05b00092abe1f9804901662ab60a48aab80ca1b1c0864aa984720822553c23703dd293e1f8804b004e09fc05a8a4e94e329c40fd4aa5867e0c5a551c3a314552a8617781e0953b0c1c10a81fc882b0fec20a4a91830a04fa2adc543020515162a2855a94c30fb4086427d8092298a13bc277068609f201bc03714c12a3e225849e822b053420381148b930fac2e485c70b6e2914111829703f5015602a8a8e94db12144b04a698612138a533c3ad08a9298617781ca94bf0fd418285970b560cca2d8c4050419162e2c585b08be30da417d45cf8066173a1e6c3cd03c1178e18489648bb70f5c0f744158922108a209c415073e104a2ecc3c5081d17561e984228b9f095c111453f813a14fc08645c586920bf2004c545001115f6212857c82c710340b145c387fe058a2ddc04914d116e610f85d88b330fc42cc430d80ae0c320bfc1d302fd16ce10d8a6083bb074c536405f81de017a070c0d501c1040e07781028397072c0ee40df81aa037a0fec1cd03f90436078810c83f307340fc41ff839a07fa2d8c227153915fe2dd85b88a8315fc2a0453b8afe14ea295c5b30a55166e2ea859a8a4f17c429345798be215e22d7c5cf0bb50b762f182dc874317141d045a58b86) (ReplayFast.packedGroup 6 0x2ae0248a60814f00e41e881e08113101423a408587d213b4208405f82ca040a028c00b145500ce0f18246804b13cc2084001903e000443680ab10da029c044803310ca0094028886100be012c06e83f104fe293c52a81fb106202b405985950ad6020441c85b70a86217409a808510a5029e01380a710610226019886510da0094028886100be000411f80891062293c055c0b910e10226019886510da0094028886100be012c06e80a704e2022452c812d026a02b442980650a6a14cc2a18a4514820e7c54e8846806721b4012805110c2017c025800101ba00cc42e80b7005a2184025834f06aa20bc03285bb0caa21e41fe831509d100ce11d803280bf083c109821910f90146012886d00a208bc114886515422172028c05100b620e40c381d5004a298c0c6814f10ae012400083ff10da02ac4188aad00bd02ae028818703aa0094531818d00b6053c42b804900020ffc43680a700ce14cc23e85cf00bf1704438405183aa009453188570092000443680db01ba00c401180a7150e03cc42e885307a208a403385350b6e150c55a8a4104a60162012c00b006200f442e82290002046c0558861001600c4012800110da014442b886501a621c4557805f1071034e1ff8a7c8157002c43680010096046c05c885710e202ac2cc8838817312341fd8a2680a30ffc1e984970472108a000c86d00020144107856b14ed01460288868816f09ac1a38089015a04b409a855910a501460008051001600f442e884300be20e40228a6a80bf02dc06c8a5680a302e402881d5000221b4531805f01a6044410f818100c9087e06d80dd0086012401180f310a1044602881d514c603ec08f40d390da0374056808101a6286408841818a6a16dc088405f80a2075453180b9000203740448a59025a02b40c0805f0aba14e40328049008a02dc41b418190da0374044813510a502e600080a710d90146000886d00a2109c43680dd10c2012c1f580b9014e019429a85390b6e150c2e580d30222022401e825710ba210c20781e1079a1204175887506360602088c25304d609c4432822310b9034e436812d026a017c42940a781ba029a05cc04b10da037405680b9004a00b4041827110b902e6056886d01ba02e404183470102094c1388865025a04d442e822310a61644296805e817302b41f5807901a600f401d825710ba214c05c8087025a017c2ab855d148a157c0fd81fd03be092c1be829704b902e601e885d04ae0fac436825304d6077c43285890b9229142ec82a303f50146000886d00a202b443088710096044401280b8822321c406e8083068e0204138827f10ca0904225848481730fac03c886d01a600f401d825710ba214c19e886504d6021c096805f0aae1574522855f03f607f4143828504b90166096808880a30144000886d01ba218443883eb00b20f9c053c0250221016643080f500b2029c52a827f0172285a053c0db01ba0094016802303a62172028c00110da06340c380dd02a2215c02483ed10c221c42cc883900a2029c52a8111805a00ac42e885304e204d404440a781b209fc05c80a680a30124005802515550006018800100b2215c118847710c2164c4234001846221840188043105e21a410f83eb00a20004013806514aa14cc5228839006221b414082890aca212c4268427080e123c08884788acb0fac02a400187d6087c416859b000101460288477804e20c2028c839043e0fac0188043105e01942998a4514aa061c0c6814f10da0144140887110ca109c2478a930b7621e21f3ca4310c220e4434887107ce0a2452a4231846200c402e8565030e016c0c6814f001621b423b8aa10d02215a550c23500651a0643886810062010c41785cf0ad214e40328a7790d208ac42e45cf87e604340a488388acb061c018805b031a01740a7804310da08c423b856510e2217442b883910d220c41158aac8acb08d45504477884e101424784788463061c018805b031a01740a7801910da215c41c88691062211c43283ed004e08c45578a7710e214d42998539084e10142db847d0b96173c2b2885d10f2077443a83c3081e120423b4aa184ce163a003c00701a1121624287fe868f09ac52c418183020d1c22d845907b6141a549c40308f12a3619486f68a8b0f3c0b28544951715845204a6381b6037407a805d0045294e11b84148ab30f4401c8559148114fe0a483f3050614fa031c20f00c529461c380e0949b04bc429427f90ca09fc4304a4390d2087c430483d81b203b2066c9ed13ed002600480cc905f00c4418882f107202bc40f482f80b6016440f886110ae211c0138593860e164a055c18d030e02aa401c463107902ae0a880aa8d0300ac013882e8b77012c52685dc88bb14d403042ed876a1172001c027000509660e981d5048500c62dd803110d209641768a43108e036c06e83590046074c0ea886104860c1c34045bb80620bb406d834f01ba2c14011835981e603d408f42ed806221a44188259069e0d542dd885705da21e418b8359041e086c0b1886086b3095c401825a85db095c012840b103e08cc176885d06b2211a2ddc5bb108d290e1078227045a21f642e886500670f7401945bb8b7608cc40f45bb87da095c41885bb10f2200c20884f310ea21f41ed84a90a021332401c0250b9614e4001881e8b7713c452842ed8006))) (q (q (ReplayFast.packedGroup 6 0x31c03f813d0042146c0c1817d01b2044c08d874501c602dc09984e702562c140208354826716e44d5412b87ba139c27283b505ca02e422a40c78a3606ec43e407f8972003c09b88510346146c0dd80a10e8a01fc50a8a0d141e282c08f83fb084611d421680c10f7a0c641a08b0b156609cc23c8977129e05ac4ea40c189c208344b4897b1276254c47789cb006a164a03fc8510972003c0be81a30a361d1401080ad023602dc1e1807f026502de08980c905c60ba4173845f09ca2c24270896913ae23bc4ec89cb09e602da010c1bb07660ee423a85c8801f21440dd80d90972049c0078a07027203cc0838105004200bc22485190c862bdc09583bb09620d5443c4021897221440078a070a3a008422980ad0265008625c8851024e003c50381bb108212e4428851d024e003c09c810501e6190c08381bb01b20d5406083bb0042031c0c58a1514160c720c5c10701e602b42178132804306ec093812b02260c3450a400f90a206ec06c84b9024e02b400784f5032628240c58449050e041c010820b14420a14256850d067e0392105c105020e06ec06c812705fd062e06c8851037612e4093800f09ea064c28e80db041610fc22780d3107203640dd84f5032602b452d82d508f2162401e895b126e26e428389d305e60dc4438400f90a206ec25c8127015a1464007802f10d2190c0c58a21029e11c429281070db6114409545258376190c01780d9024e0a1c2928af708a31d14258808b10e9062e05688690c8606ec06c81270316041c08282ff909e216c1aa418b813e02b44348643024e06ec01780d9050e149457b844b0876062c25984ad14b6094401e80d901c60d6c17f8374801f21440dd84b9024e16c41438841050e190c06c81bb0a32212c093800f08a201fc2208355077610bc1df8a15110b0fec08f45b18972214428c81bb0b6221f65108a0f141621e6072838d0a1f21d43a2412b83760364095850f032516c625c810510a202b428c80d90376212c3218127109e0d5450a80c10776282c18680c7063b21440dd84b9142a028428c874501c60c7418b85b090eb13844d5431d81c60c74270893b12a625ec4e588ef0052164a41cca211072053a438c1650fc521064208a2090d303cc40d844b050d216e50a83bb0509213e050809f037603640938107020a020c01183bb085d212e43f8a0882670b5423c899e801f06ec06c80ad14b60b5423c800f020a22340998286861b06ec06c812b032611d442d8403080a225c442830d109d10be0938113029a0efc220842e877713dc0b0819280430eec01080f882df27b44f3816e8b1312b455d8589001e296a105c287041617a408384ad109521860cb857890a31c7c0db87350eae065c2bc858113ce10443be44b989721c2a25fc9ed0aa112e63ab874507be16044f3877d070621421d0c4b9097e0e8242bc3ff077d00ce210803290a316e457a484d895228ec272484b86e213422a8c58102690f7e0d3813484ef0af413b43818aee059a0b7c1b907bd037e1d184cc819f033c1c0816f0aa2037a423c3d50999206e00e80110105138626d84e11035166e2cd8580908706b45724841829e109c41cc11308e920de57f81708b13053c0aa85890db511e62ef8479101120d61c381b901bd20be0dc8a50905b0804122482b8506144a340c1a7037d1956230808d02a5176616f81e383c6287a2ebc1f71315173e04882568b9303dc07a8150825713e409545c188c61df22ddc2df06de078c17c418783620b820b4c1b3070e061c0b480de8b731e6426d87448ae30dbc517456f8ade15c405780b3120116de48d812f1225166e4f381868af306b40e24147835e279c2bc814702f1166620484e48b2b0e0c569458b83e62ae401e81388b130ec41db8474880f06e41c384070ae514b60dc852c8ae3227c47880b5123115be44f8899016222e22b2c4db04ad157e420882b015e20d22aec3fd09c9002617880088a7f0e040dc8181019e101a296c127029e285404684610a1629420ffc46703fd149609d819309ee2bda287c4f7077d142e4f48572898b175c26244a1833613f219dc33b0a2112160cc870a828f051c2874479852e203a23bc38113e111ce4ff852488230e0c56a440f83560b82203c9e901bd0fa60dd808a87cf06b450043df8ae627d452843cd867e2bb21e1c64306a90e7e0cd80cc86fb1274250844b05a105de0df89ef01bd051e0bb814702d90d56050835484ef078c13b436393de03821aac09f00450d3e50084fe85130dbc0f1828905f10d1e50d81b50ae10cf601e81f28637078c13942e181220e1407042dd85c20be2094c129085d0a261a88272850f049c09d428588e211cc1df4281836e2b0213fc04f0a7d085e10b833c84fb089c2c5426d836e2bba042c3c30109017e1e7805e84d70f5c529425d870615ba12bc38715b10906119827c846301241b1422383a20b720c3c387030d06060d98180843f0d945794219845229ea069c3df01a5058e02e8162807f00fc51641e193ce07820fdcaf1125207220f0c387030e135418b418d86be0aac1c84131958e04c20c3c1b90a2106061bf8aca827f0dac160839c826b06640df402f822611cc50a400980da00bc004411192521442084c19b159903760c2817b089604fa06dc4530a15034e01d8135021102e6130826d06b502de01583c70b71) (ReplayFast.packedGroup 6 0x18f21cbc4d915e90e4e28e80c887170dc428f42c393ce0b0a1a3c1d5058700c457a4113923e044c4d342bb8c0602443364287825e265a13ac1b708da024c2ca4241835604d2118c361033612ba115c2930721075e1bb837b0cb9074e1af862a8323048404d8346828b112414340cf93f619a2032c15909ba033a018c4d50631007e321801380260fb400dc4210939004e0758013028a007c1618031003e0644032401380ca007c1f682bb0736006c0098191142e157a0c8c4f50455004e27a801314b208aa00fc1d700ca0db40e9819104ea007c009823108a602020c8c06509ea09040c880318036004c52c803084830edc1d8806508ea0db40a2839d0716090406986830cfa19e4302865908c60a541cb40d383aa074c11f40658c920e4c0a28065076e0ec423a83a90d0e1a3c14a84631116222406943a9876e0ea422a83b108ea18cc3158463086626821c9c649028a0194118843107520edc22b81d306d6075c13a800100fa0ec423a8392872f024449143938c0218cc15184631116034e0c889d080cb0edc1d8847507520e6c0328455057612cc341867d01b2118c44a822a80cb0e5c1c98291076e0ec423a801b01a608ac06c840b10da12cc32480d900c912ce16182bb0d0619f4054865881a70e6c1db83b108ea12cc15d868301a619f2259c39b09661a14346850f0d1d12ce1db83b108ea12cc324450f88662242259c39b01a512760ea81d304860fb2205c0bd00610fb60a2862680cb007c00d80a303ae076403283ed0cb61a14048880287db10cc34786630496118c0dc80910b290b0e15d82c30c090f961c48314878b26344ac812f11fd0f062e8854101390d5e1b6834587120e72120c01b003e29fa0a2c1d303aa09041a2820f07620ea421181d303aa09040a28345093212721a2c21d046608a44d74241828a0d141ab849904810d5e0e981d5093909060ea81d30482084410d88c8868b0ea41d8820f03aa0d1410882270846234a1a2c1d311690906462822711a508ae0eb81d9045508c61b58b0084570e5c1c9835a828b05140ea81d30456231410a88c68457088410888d0828b08a40a24217812220ba0c8c395073227fa0bfc38d062905160ea81d3045e08744d6412b87460eb422c4117815e018206dc2fb15ce0bf2069c463112902ae44183051125029627b840b09c9021627a839b0a3501c634884630d11019630484330c0d015623684650ffd009610e82151049000e08b88591042000c2b4853900aa143a001c50f0466143c00183ed0092217c1e2806510ee08ac012406589ee13d409540038a1e13e41ab84f703220d341a284f501e6074c1f2800300e2036c43d808500c901c600184f709ea218c2d98065825621da02ac2411089000e25985c7148a000c43984050806218c2ee887a800702ac0a282311076000c03288668007172c29c85c707da0154001883280ab29141f2817f10c6015442440658b9614e4024807100ca00a44224071815a02d441980d300e221bc1e0821710c6016c052450f823a21aa270c4f909ee075442b44b988c61f3a115c5cb0a7208ac54c44b389f213dc07981d307ca0efa258c3e108e112be0d5837b1471127624e84af11ad0c461888ad6895f08a44d8449d84220874467437f87e214821a1c1ad06fe2bfc1ba41b186f206c457a42f986a20d0c17c434986920e72088c379022111e61b782f888e30da44f9437d8d5a1a7434c81970d4611c41be86aa88e3281434e4451865a1a7a1c0c3ff04090df61ae86a50bfa18041c0837d065a0c8c34f834b0d4d111634c86ad0d3a10460cb816687cf14c40b8419d836e104202fc03500bd04c60ce813086cf0f9c1b3443b951a1bba217c01500160202105c271041506c60d885f8822304441c8442d86f22bd21e1c379077706b451c413b81e604ea1dcc1ad0bc10e061b086ae86fb0d7c350413b81ee04ea1bac19b0af10d8e313832d0c9d0cfe38a832d0e450cf615982ad0ff60ca43fe433b84b2127a18ec3d703e10c361af835d0edd0bfe1b9827285db0e9c17642f386461d6a174c36106be1dda171c36106ba1e3212cc3dd03d5082e1ee833c83cf06ac1b141b18afe0e42084c109033628020c5c37b0356060e1c8854f01c105f60be87f5064e1fc2066c0cd01c105f619683290fdd059e0d689e115c504ae1f184cc816f04ac05b87e8825712f4095414d801a002c05140f9896203e2067c1b1019d051e1c085f2826f065c5024133871a29ba095c4bb0fc5044e0a48974820f279c19d8146820b065c0e240e385ca0d6a06dc409149503260d180da8183068c0c940b789822062050c4b305ce03e204fc68100ff136c2cd400f801e2892010c15902cd003e42884b90376003c0be81a30042146404f807f0116139c287407f829a02843218519037600bc071807f0022041408f8421083a2c1c1428745016e0c6406040b789ce12bc18a407f829a190c05b811f083a18fc03f40b781e6041c03f409f837600bc0d1818302fa03640568a151442172408b811b013e12741be80e3026e112c21d844504b202dc0208251077e079c09983751491031e0d689e280ff01fc14240b795ee01fe1aa82e90191008625c800f034621440dd851b0042045c50a8a0f141604ca010c8510972003c0d181bb018e01fc09e8021142a109c4428474804312e4428800f0346)) (q (ReplayFast.packedGroup 6 0x15cc141882e877f05ac3df43bd885e081a1dbc38914dd0ece01e89f8872f0e0c0e681cf072d0ec610282070746002c0f743a98a6221821acc40904110d4607483510c190a5614a8594851312d427f843105110d461d4835106b214540dc81cf0c6202441d5869304ae136c33a43ab88c60a8c2ca435986b218a43188351075203240dc82e113da160431081350c250d661ac83a981d617fa1cbc84308c6167a1acc359070e20bc2a9852f0c6207340e7829705190d8e0cd866886a3194c310819b01d60d442ff89f106b302443184351870a18c2072c38d15c1004e00980e484eb1b4414986d6815706b40908199015506de0db833904e90cde21e80f48577122c2e98572816f02dc3f3881709862072053c05704220fd453a80a68503125c509423184ce09620dbc1b7054211b42f041e3835228e20eec1990785075e2c2857f0b02279c0d6837906c20d8c15d41d5853e08c2081c1650205074e25284ef14d1040e26281028023004427040138022004a0a5c0110295071e00881d6832300440ea418f8022074a0c4c011038d04ee00881dc825b00440c740f580220622011c0110045014e0298a7881e70a041a881e2810311b40c840658532175a008c3bd01e60d640328011108e26a449a8967129a00661788035066d0046032835900320ecc1d580f501e600441d48423041e24d44b38975129a230c01a80530b2604b4540899480cb006404081a300c9020607980190276020407a811f092a147207bc1970785020607980f7003201940d18139010203ac40d420d87120832096c019025a03cc46189670ab226220a2c29f08ce026c0a2818a86ff251c038434f81220e140f3406580ca187a1a6c36100e10d161b9850c866f030c2a242bf87f62af215ec5c507390a3e1148a88850f0a1c480428186de0af2132c515069d070e1bc8396837f0da41a241af871a0afa0bac36915a101ce132807282531104094414b89ea11ca083c1af020d05160d4833706720a3c0a585a102ea161a0a0c1a308a62b6a060c4f5018102960e1866880b70f4402d401d83460512008c34d015a13d400e81a3002220f45044011834a00740d180f701e60dfc0dd81bf0762029400881410862191430a8379050100461d8834d015a147400843b1803a0ea60d18449027506fe1a686730cee065c0df858113ce1a2c0ce867086ff28941a6c34d15be00721a6c0e906990d962478152869b182c322862f069a27aa15dc36105750d5657c839c838716044f689e705f5061e4f3842c814b0adc32240658ca2192c30d819b014a1a042c185e70c320d54032837e814b19440c3863f06c202920c3c65107560ef405284cd030d029630d864b0ca2066c30c85ef014a17b20c3c36508e218d2067c3610336033c2f7405f879e12941788165098a017a032c36109410066325818707560ef426680190386182c30d863900ca186200cc019030d0bee41786550ae500661d983ab01ea00641de80f309a20dc416f82fb161a0ecc1de84e50631061e0c381c3803a039c2fe41878c3e007432581c3030e0ea430c861b0c16019431f8639065218d41b889f2830f061c1d4c0eb0bf9070e0d581a70cad061e0c386510386160c2f3861915fa18fa18dc0e1011a02fa0c3c1970332199200ec61f0c960c6c30d86110c7e0f7c00e858113da061c317437f8c36186431f863900ca007218dc1710b02279c20b861a857b0af418d43638a26120c1c843558ca212f4325408188a6068c09d401d81d2182a008c011003a0204064881a869f0db409f82c1088e2bb21a6c62f0122182a0f3c1e702e10ac615982b105321b4a1a5ca4d00010d1e15082ad0ed90c4e00a800b01050afe17383168577066c1a74225878211ba08bc02b00922a2c087405b805a0894024866a808b016c1034027808a009c08b41438712050a142c03d041607cc12dc3e10a1901ce214807304a1004e009835483af004c57b41d580260a120e9c0130695071e0098438831f004c264418980260efa011c013004505ce0e6837e82a328ac1d6825081a714a40058aa6814b14c4340408588be297417d400380060212012c04b043a297a001c0250006216441080a501a621ec119825b0b8e29142ee8a2310c5000e001810b023d034e00183c710a902ae52381c0810b21ac012c11b10fe13e40c78189004a034c04280aa81a70ffc54d8491147d02ae001885910ce21544398821045e00ac557883b00b6170c1a6835301a60c5a012c87f09ea00942488516810b1264042402590fe034c43184f5031e06240a880250a2d015602a84b90f9900960098353069a0c4c27c84f70932106420e8025077e19fc33d866f08da02aa069c4f70ab901c615081c6803705cc0e140138026190c00d8362806306744f48a1a803f065c257401b8036188c0d680130c86007c0eb80d30aaa17e42168513006201c4191864e81a7004c32183470762188c4ee81d306c214740d6801f03ae075406982bb0b02279c161842d0a260c2403841d38026074c32142bb905e0afc1db80c907520aea018c1d500610d1e00986430c46007c0eb80d305220e442da89e7068e188c0098643003e075c0698291072216d44f3842d13da0fb44ee83090c790fb600f866109b2197a1dbc609042e1a3a1d8c01f0c1d0ea631181d9835a04d200fc01f0c9e07540ec832302fe) (ReplayFast.packedGroup 6 0x1172085c24b08c60a5200dc3870356136c12b8af5011a17d42fd81530af614c4085801b02d90116022820486cf06641b3407f80fe21821e7c9b304522362022c045080a288c0a94103879e040a1bac377128e08aa155c2930555073e0cd81ad06ea27dc2c189e70bce073c2164397872e1a021e1c29f0ed90ece0cd86f8875707ec38242ab85561dfa152c2a505261d820d0c377045504a609481a084570d7c115428187a60a021d0c1a3074100be01780c082ef06ac0bb42c386f20b0a1d4c1a3089214321cbc9df082d0df63ac829f0ea10dce26d8110835306a409a43538d9a10d435c41a18d920a4c365419f899e067c0d0434d8d460cf614986a085af1b0404d86d4856f204c23687d48567297458140f981f20c62047c08f0fa202443d242b1883a03d2156ca0b080611fa13cc8b7015e23fa134c503087e2b12124c4c10f6d080610083fd0631074617280b883270e9c50840f985ca1392042c08505f9024e0c9809301f20c5a0e4c2a1056e1dfa050c3a314cd024e1a980a10325023e049808f0f65067e0cf875c836f08cc11388c682ff0e34009411982a6046424f414b87fe0c62041c77900770ca43c0402f805e1a74041817f0076052c01786ad036e1abc1f4837706fa072411586ab031e1a820dbc37706fa17bc2f5857f0bb208ac350417f805e1a8a0a5c02f0d5a0ca435240838d3200be0bf83770076052c017838f0eb6020c159874f06be08ac2da818793ce105c39e417f805e1d420a5c02f01931d4c194875a805f00ec01782a1056e0ab43c0872f0efe1db443085830652179c3bc8afd031e1e0a017c38f01da0e3406c803b071e09e401782df019213d40d1837106b605fc3de8409029614742248268829707440a540c985be05fc3de840909aa09ec2dd82e9030e01c2017c24904f20324017835d056100be16b81b7005e1c6a064c27904920b5c1c7851d0786032418687bd00e213540c3c1870b690b5e17182b187d201c2124c279071a0364158873b09ea0b5c39882df06e20d6c12481ad036e1c440dd802f0e6e0e5c1d542d784f20ac439d835d036e0f7c388802f0e6d0ac61a685bd0a620dd213cc03b071e1e0439782790f060ca43bc82b106be1db4159c0c9031e1472158c0f70e5d09e61b085ef075217b20bec69f05321a8a01dc03b08a21ab2041c7290eba1d6c3a88afd0b1a0d3202ac3610eb900ee1c780ed056200ec16f8055071a0364001838f04f20d643de80e508121464515827b002a002c0be838f05a2020c2b7427988920dc40d1826988ae14320bec36f08f20d6c541825f086500ee158826902f900be0d181bb005e00741d0803b011509a61c780550566068c224827905a209a44268a3b0f7a0c64172820909a2022c1f18ace84f301541598449067a09a41b9884d02ae0bfc1d98278856705f4171849d0376022c1f6831909aa06c2158c2a105661d8202ac38f05ae0ac4247813301ca0b7c204835909ca022c28e83a70376238c21180550466273a247c17d071e123c28e80c906790f0e0d1834105ca141c1e185e886b30e343de83590629123e15882e3091e0b8c25042b185420ac415b87fe895b1ce4196872a893b0b8c24e84ad0fba0ca43ef44ad832e0b8c19f81a9038a160c2f384ad064e087c3b544ad8f1a17bc3c5403b8076296a19ec30d067a1274250c0f70e55119e3618466893b0acc247446788ce1b62247c17d065a0c9c07b87e4891706ac082418386f6060a241c90f11c202bc492416182c22bea07fc0ff0f6911ee23d87d90ff2130c3fa447b8fee1f6c25d87d688eb1b4c23286bc88e706b451b446f86822a92233c6dd09861b1202ac47b00aa2742009c1bb0025115e09980e5098e1662227c15106b510ce4718927015e24421f6ca23153628521e1c44f09a10e862248a06832307d418c4131824e04e2094c2a1055a1fca07fc4c309761eaa060c0c1026204a407f8adf0d4e1d540d68709097e0e82094c7910eaa1a9c07f81ad0ef6118c22b40ff81d20306060878e81af035c0ad80aa818303fc1e18131088e1e4c1948785065a03cc3b1402f84d200741f1812701b206ec060802f095a064409480f487871d5435383ed08ce10cc1e140ff8f1e1e44098875501fe1c240cc8a050ef503fe1c980fe8867065c39940ff88ce0f7c3bd40fd81fa03fc219446786be1dc2220c44f087e03d2098c4410f2901e603c81308883110435380e90eaa066c3bd89fd0de111063c787550d4e066c1b0877b05420f0a219c4330881115e1d089e90b7e1dea1d0c6f105c21dea0e6c1cd074100260e68008888307342d24069839a01a221cc1cd0a4110ce0e6852a881707342914277889609da1fdc461018d0fd61af81dc87db0a84156880085130a2427e426d835a278413643e9928e21820cec1ad033227840ce43df853e118c1dc4169837203544f689e702d205e21e3c19b1592277c34041d783ae0dd21cbc08d01150d461f081ea83a310a42f441cf89de13f20e6c3510c82193431081cd06ba18dc196862506c2194c1af8629064618ec0c78396839b18c40e68293053218a431281cf0c76193419485d90c6d073e191864c839b0f1c31d8377072216d42ce81cd011a279c0e881cf033a149c30b80d507d218321e3c377072216d44f381810c3907360e681cf051b0ddc14643978c8e18c414f83968783)))) (q (q (ReplayFast.packedGroup 6 0x6b401887050f021cbc3168199024206a406784110b02160c0f38783093a05dc06b80c7015615b42bb8097012a111c16f806f08d611a40ae81e1152a073407e80790799011601980710dbe1b840ce86ec8067001c01d82c50066001c01d806b058a011403287010e561d8c0cc812280cb01ac032832d0f26065c0528170824702944304065865a1ce2022c303008a019439584110ed1019607b806502fd03de1918738814b160421f80a481cb0a641dd406b80e21b8c07285d900d61bda072c6e9065a1bda01dc03b01ee001c038875901f603943a740fb86be1142072c75906f60df43a880e503f6118c2fb8339080e14bc14583070eaa17643a6821b057500ee01d80f7824603ec07b870d0ee60c84092c1a10efd048e07d800702461e442ec8767065a1e72091c3230f3903ee07b80fb06f6048c38186fb013a0632091c37b048216142bf818d14661db207dc17d000e03dc07d82410b02279c09185d915e21e04196876082472bc43bd40fb848216044f689dd13ce0c2421640c986be1baa04ec197070501ae20886f0809b06d404d82990305001e00380c8807701c4373400781f604a4219800700761dbc19081a10ef100ee02681a90b0227b450d803a809b01344f6809c809b06ac2a889dd06f606ac070812d0332001c1868481015a0c841c8831f0652279c02680d50a26144414183ef024605e4037816902ba01aa091c123024a0892096c0070e5a0c840d0872e800f001c04e81ab06f627b44f380e10e0e0d74096839110561c12096c6fb0b7a14c40824007835604b4003835d05c6056c2c0810482b727b40c889ed13ce111c16281ab06f61e2c20885130a220bec3c2846109aa0b0c0ab849f144608dc17f400786420dec1c88007013a06ac1bd89ed13ce056c070419188fe1c6a0adc779050615ca003c007013b16040b8400783220dec190832704a6120405683910572168c2a3831f025a06640d589ed13ba03840268007024201be06a816902f2056c0684007809a094c24080ad0572168c29e8199000e02740378168832306ac25f81ab06f603841908391050615444f38572825b1cc41948738800f013415c85a30a7a151c003412981f60eac22b845c81f701c421d40f780e21b7c37a8a330dd903ce3978ae50e6d03963a8875915e21b9a06cc8f302ca2432045ca350d5901c603880f301ce03041c68a6f01160364072834705d213540d8811103661cf2072c08b00e203cc07380c101b20ba40cf838d14de13540728275025210b42f985e709fe0cf41a940e5811601c407980e7018203641c68a6f09aa0ba40d8869c81b301c407980e701ca0302045c07101ce03cc1b780c1071a0b7c537808505be0e3418a8a6f0812036427a8571049a04b42dd847906b202e4045817b068903961c68a6f05be0dc407282fc81e703cc07b834701ce03cc1a680f781f603cc381835f0df603dc37f40fb81e603ec1798411028e077207dc72d07ea1ca2079c0f30df606bc37f40f3837603cc150872f054205fc3a840f381e60d8419181dd0eb503ce0c881c305e601c420887a1088e03cc07d4181882206043a441c38e5206b409a858113ce070c39c41bb81ce11120c8c1910e6e1e74208875883230bcc0c886fb035f1044387419194661cbc0bfc4110f0105f637d81370e09020e23a846d08c61afa038c08301ce1c1c352817f0ea606b409a85810b0a279c2ce857f085a13540be86a50376022c3bc808d054201c419c8191051905fe041875301061e140c0874282fb1c6c12e87788107020c0be80e70d3a078c3894083810605f6073831f01820d74155817d0e7a1a743a881b30542044426d875a82fb0d740be86970e0a0dfc0b8417d86f20d740ec85810b0616144f385e70afe087c1c883270522106c57a84d502ae06bc0bf817d0d461d840e484a1068d05f61c8829100e228cc11586ab02fa1a84250c44703ca0bfa155c7290df60aac0ee41818302277c0b84083865210cc041819d0e4512763aa871d0e1206743bd42ab8d320a8439741b7836e0aaa247cae50dd904ae09585d4890b00f41e642bb853e118c15d447f94361de21d5c7070e1a0d741d5445d8f1228cc3bc445786521e74519808288a307ec3a8443f94460b0a219c70706521c3a20ec34115d1106e35782a10f05102e20d841f01e903e607c831484ef01f413b4405884209121fdc0310efd0fb6018876c87d31d6c1f1c32d0e990f3e1ae80310ef106160c2817b15ba00ba1e1c3610df10ebe1ae86ee85570aac3b943a980621d421c1c1ab146d0dde1ae871a8643251c12040df875e037a14ac3230ea9078e37f825d0ea106de15583c282b30ddc14f81e2828f0d7c3ba40fb86421da204fc09f036e0f3a04fc221045a08bc464408191b2086c468402181020a5404f801d01f6039c0a383710eae0a5404083a9096a05643d787b90f621ea41c1802082b31d1439a8387052a02041d484b50f3200860cb84db004215d457a41478102027c0738295003a03ec3ab86f30e6a1e640cb83870e8a1e1c26d81590982051c57a40e589ce09ec20480e4810302043ab409f8e3e0fa4018877c8103020404f87c10f8a12141f1838707f6006a04fc3e90e8a066404f879881031c7c04083e981ce1bca040c70b01021df21f1c0e70f450a563ab879701ce1bcc1c38735032e1704063416d8816) (q (ReplayFast.packedGroup 6 0x1320bcc213009905de108804c82df08cc026415b845a0132092c37102b5013e027812480f3114c03c41698442013202ec40d00ba0832047c08f05ae1ad20aec20104790416232810482b7131c16e409f813e091c0264159854e01320aac25f0ae1053e0fb804c81c7110c0c4806701c5051e0e88188810309140404035894a00d20a2c1eb03e2121409f414186820d2209bc38906a9049e113804c81030204026c04d0e9a1cac07486e901d6122c2c089ed0d3e103c3b040bd8d46279434e40bb83de12c40f6400f801e031a019c51506ad00be017878b09861e82017c0b7006603a401740338fd611ec0cd80b701d600cc3624065824e02ec05e836500ca053a09ac17b02a904b6536895c82530bdc19d412587e62a5a091c4db0e7904860f5825904b50466157807b11e5045620c82b080f701ec0624111889a0cda040c081045e08b410a88d281030204119821d1381041623187d0819f2bac0f689f90689031606286df01d2033a081c4db106d031637d86ff019e03ac24586970b0227b42078704807700ec017409d869620c2010c5df018a0a5c04e4007800e008205bc007016d0096003802481ff001c13e40fd800e207207dc0070f3503de003880a81eb001c19740f3800e0cc2076c00706650396003833481c3001c3f640dd800e205a06cc007100d035e00386f281ab001c3dc40d1800e1f12067c0070e15033600387568193001c3cc40c7800e1aa2062c007101d02ae003877c814b001c3e9409d800e202204bc0070f2d0256003881080ff1cf404a8007035a01fc34d87450dca1d0410b80a913da1d1c2c08adf026a1bf204ac00701d21d1203fc00701d61d1203ec2a9052e1d82037c315153e0c5a033c4f709f203d2032c17b152101560038744809b001c3b24045800e03ac010403b80761e9c25d87ac807712f41244033835607142c0858313da179c2078033102900c600382ef04aa2012017c0ff0f75003e003800e803b083c0334007803a03dc003401d803a0604003401d8eb60c8c003c007003a00ba00fc0d912b5007601d875b0076039c003801f009a00740378031024e051c0a0827705c500c61af806504ee0f3c1bb401d803e0134165800700aa00c403e80070062015400f804d059600ec3c08775008a0a4c0cd818b07721e8404684610892046400e407d80fa02fc06e84210a5a045454740458f021dd423981a0806300c402a801f009a0b2c003804500ca01f405f8421011a2a3c41784610a15011601d80450f01013603f8361003e001c04a804d00fa00c41d0873a812b06b403f805506f200ec003801f032e02540a3407f80fe00ec39c407f80aa06ac1bc8007003e065c03f809580fa0b1405f808d019901fe0cb837900fe1d7c072876c80ff065c1bc82a50775015601d80e70ded01361af872c8077001c00f803b0ea2061c2da832903421d4c3a7827707c500ee003803b00aa0d7c1b08097009901be04a80c880ab001c073803b0dc601340e781ab0e5e1cec02a829306e61c9a026c0310077007c01d82cb06f2039c003819700de0d7c02681ab019a023405f807d00ca104403f404d809a025613b83ae80df065c00f803b06f2039c003809d0cd216042c2857f07220254037409d809a09dc21d40978e76015609381410e5900ee003801f01ce015401d84ad0646025c1af807f835604142c0812700fe05bc0c2873e812f06ac08285850afe16041bc8391065a027201dc007003e039c02a81ab06f2025c4f680e1011a00c408285850afe00ec1af806500fa0b1405f403b86f200ec1c8809d812a1d8204bc1ab0b0204140184055865a1ba2018c0e700621b8a00fc01f01ce1b9c3ac8055012e001c093814101f61d3a02ac05508a1007e00f80e70dea029404e879f06c20dec0cb8473072206dc3bf829106c20a6404a87670bca0a2410f8788813b007c07386f5014a001c04e83fb0e4102760cb812702821dcc2398124803f029400f81370189007e052809d003e065c00380ab06be0dec1c7839301a102ae003812702820d7c1bd876d032e118c063401f8156065c067800703560dec03e801f05220a7c3c1839f0635033e0db84ae81570dec0cb80ab07be033a068c26d0e2d033e13687188157001c093814106f606dc1c883e70b79027604e80ab01ce0f0a055c09d06be02ac003838f07250276052809d032e039c37081590dd902ae07386ea813b001c09380e7013a03240a083c2813b039c04e40a58e6e02ac052873b03aa1cba062c1d70f0502ae05281ab06f602ac0c685b513ce03ca055c0070e5a068c03e8453140e1c440a2872e814b039c371409d87be1bb204cc369057901e627a8268806b00d4081407181221e02035c3db099900ce3f0821f1019001e038838f01da01ac03c803306f2001c3a7875103720d7c06a82eb03420a4c12585b50306044429389ed13ce026425388350616031411185490eb6105c068409787521c4a04ac9ed13ce0f0203cc00700661d6c1f485d9052901ae03880330dcd01961f6871680631c44018872e806700cc0328071009a027403581a10f0201be03f874080d7065c3ba83970e7d0196038804d0e5e1bec39683210341013637186eb0dda01161ba886080770cfc196804d0f0100ce02280330076001c162806b00ca1c4439180cf08221c940c7849c80d70cfc032c37b01aa) (ReplayFast.packedGroup 6 0x22d2027c8b9009a25fa014c04f041200a2027c1bf02820e2405c8258806b0f4c1ff8a30804f00940208027030205dc45a83d7006a125c11882670502108c46080a1060a011416c81430f2500d60138181008205dc45a82db004a007445d813d030205dc45a82db113204bc1eb82bf117a0fc401a8a130f8e108c4608401060a22c408080570aae11f452281ff021900d606882db006a2262013c041004a22dc026897d07ae0b6c47f80270502284c09e83c501a200d616082cd0115009e026897d07ae009400e8993004e125c11882eb125e265421183ad00d200d44c84027809a25f416d813d078a26541cd80d0804b00740778025023601040278063030201344c9802712da25f41ea83f705b60afc4ca88ff131e126455b83ad00d226341e283cb0202109408b855709ae10e2031c041031622c445b88c1014e13bc45a88c3117e0f5c16d82bf09322adc44c88bd075a018c45d806984ce24fa031c3f900ae03bc1e58101084a155c23e817309ae043a027c041003a03bc1fe8281009e22dc45d8177079622d416d82bf113222f408084250aae05cc25184e4809f0ff40c0804d12fa134c24c89948083010445c8181131501060be8185116d00c64618185133d00a62b780bf018d009e4c884ef132500961ff801d023600944588027116a05a401c83d111722acc44f802908460e941e983d5117622fc0188089117900c607783f3009e10942b1854d039a156a014c4991185009e5408481004e22e4014856b11762ac444f802d117a068c461402d85060fcc02781490af900a60138a8107fe060c104889911720f5c44f856f017e01b406386a704fe22f40d1848d037e0512013ca8105b62acc15f84971132227c45e88bb020215840274025823606140268025004e25ac4b784991501009e08d8025009a061400e80ef004e25fc1ff8499156e2614277898708460f4c4c083a71566217408d818b00522454505898302a60fcc0278149084a15340e687ca80530ffc24c8423074e2adc00182f909d20c3c0ba838a804f00741ff80ef15020f5c0d18481093212544cc899707e610941e58027007a07bc1298ab11232013c2b185cd00d210dc25184fb096e13344cd4027803a24040108209123100960268185003a26244cf897515020b6c55982bf092e242448f8021804e14d4299854308fa040402789a0803b22bc00e816f030a0604026895d12b625644ab83ff0362134a00ec01d115e011c49e401d915e02dc4ae801d032e255a00ec1db00420374014801d12ca13bc4b18967016e257402088af004a00b44ac80c10472055c2378273092a28a2010c0dd005200744b284ef12c6259c05b895d115e00944ac82370472255c4ad80d9040600b406380b50166008447c8913092a295c4af8133006224aa016c0b712ba22bc0128959046e255c0168029008202b403185370b56025c49540d98052010406c80c104aa001c4af849515850376014801d12ca02dc4ae8041115e037417580f50b4e16b4522853b0bba256411b8957005a018c1db80ad0181037605b895d005200744b284ef12c60f54014896509de258c4b3804110a60e641ca80eb0182055c25584d0803b22bc06e80b712ba00a402088af046e255c016828f003a258c29b83d50b5603d417584ea816f00a4279896309e2259405b80e5881209ea05bc0dd115d00a6457893d008e02dc4ac892b0052030c072816f030a01344ae895b12ae0b6c55988f9122601b4057811b02da03c44aa40e5927a24ac4578029016e256402380ed046e255c177819901c903b6457892b005202dc4ac893d008e257407f8957046a256c07685e3003a14dc29c85ab0b9603940c882f1090e04b44b1813b12bd03b6457892b005224f402380ed033306742d64197846e03760128958816f0094457409785de03d2025c3890ae1010602581830606025c02088ae812f178c49e404b927a0c1c4ac8303143a047a020c93d008e00944ac823712ae0ffc1478a6512c500960c0893d060e0094020892b005207d449e8593035e2552020c39b12cd00964b380250082255c02581b512c6067c04b8007016d025e025804112ae00940cf81b512c6031c04b82f11255025e06e80f509e6169c4ae8a45047606640cb895b07e20a8c4b08491012d067e0fa819e836b07d41f084eb033f0bac07a85a7148a06641f583f912ba255411d81ae804b07d44b283050bba00942cb84ef0b56258c07a82eb033e06d4003845e833f259418281f5063203ac060404183ea076c11f80410592067c4b28305036b0c64060419f83ea076c12183fd005a012c20f828f003a258c29b84a90b5629cc07a82eb09a10106016804b008216440cec53b0039010610c896303ea076c121823f005a012c00e8533148a17744b284210082259c129819d033e0f2417584cb12bd010602082d48277109c09d41b380a605ac18041b18932259a020c0070a3e259a011c0410045044e28c8112835f046c04041a98d9e1aec21a86dc83470f5c20a413b880604ea0d0c1ab069e1de43c081090f05036e1b480da81eb083c07a40ed841e03b20cfc20f0395067610781de81cb083c0724199841e07f20cbc20f03f106461078412809b08a4026418f853a01320c6c29b0099062e195804c830f0ad40264185845e01320c1c3250099060610e804c82ff086c026417d842a))) (q (q (ReplayFast.packedGroup 6 0x164358401983560422007c2df01a9002622f847b0071000600080090842002400f80010172027c04083dd0406019c00789db031200dc0a3400f813e0f74004801f000200cc05980610172003c0e382e5062e00ac1058ab903e602740a68131004215bc0ca84610179003e04f83dd00660bb403580c903e6053401980870ade1a84062869d06ce1aba004c001001200cc00780b701a20b7c042400f813e018c04080b914e20964284826101c6103408f4009800202e424a848d019a031c094800e8003018400c80010d5610c434e80350d45000605c800900ca02ac000801d0a2d000600f801901720024030811b023a03e4218800107a6019c2ec82531502080c00d8111108e119c4cd8985117e25cc02d89628037019405c82e502c20d6c12780730045006600480650166018421880b9003613d421e8019000201a400f840b01f20b94101835b00ea01cc2b740198172002403280ab00361404064850508a613d40598061013e02041308271007e00740678063061e053402384830052006405788a712b6237c277805e808f061c03e401d8102027c27a80b9003e07941018111006e074200dc0b90012019428b80aa803324840b788a0801302cc03080d3003202e405280ab0a0a140406480dd003e0f740f98ab9050a01dc22c8427029a15bc00486950d5a1a7400d807e8013020c4d2801d120622f4499891d129603bc02381650186002203bc43100020f740f9800d01720294055844105ca01e200fc2011059006606980b9014a02ac28285010192037427a80b300c210c404f815d07a6047408d800100320d6c214807304a2116403b8138803310c40008a270172029405585050a02032406e84f505ca0b9c20584410856021c04981a5037a054c04680e1016a00643b9873700f61dfc14b801e8033039c00e80db126200644a240e7855e01ec08c895b003223da070c6a10d56042c35140b5920a266c05a88be81bb0294090809f00d3004c034814a81a7034c04f83dd08aa10ac542845b0166018456180c903e6053406e81350b150376069809f1586032455c809c81a702841e98455076a145c27280d281b70a8c3b6409781720bd2003c097000d03661f2800681af036c00340d58be2001a025c04b000d00ae015800680bb017400340bb8176001a019c033000d034e09b800681a30edc00340998132001a066c1bf000d032e1328006819311c400340c7827e001a05fcadf000d02e61c48006816f0da400340b381d2001a056c2c1000d02ae1ce8006814f0e6c00340a586da001a032c36b000d0096003839b0049011602280a0809f013c03286a0802f005c00340138026108a04ec11f1406020204dc00b0bb5025e1b68515073902564c4804d118501960ac804f0d5500e60328038811f041415b4025804a05bc02689bc811706140be81691189022628a800680fb1aac0c7877e80d3004c5094065830a05a4466406380c6221c0b7882280c706140ad882680c303ac0034059834e042202bc07b0ed901560098414809f061c03e8772807300e44db4027804e060402689b080930fdc0d940318062231c0c089ac80270f6420f801280870c3c56b4039809a237a018c8b902f2262a00ac3a3006200545154035831a1222018c3a503d20942007c00f13720614467400f82d201344714007819a003c00380fb00aa02ac01880d7070a0f1c064403181ce003a00bc0810736005c0c088d702de271a016c2c70596003a015c369056611c2014c89b02de242a013c8cf02ee235a012c8e7024e233a010c13102f6288200bc8e702fe235a009c02707020c0c013802d00520ffc012801d1456002c009831d002e22d44558039114a0bbc06180cb01e5005e1ff8a2b00160c745118303156601344a0801700420f544c28019125900864b589151426124c0a989830042052447e80a505820b341894017928225ac4c3816b07ee014c2b385af03a6138c4c284a307aa1342009c02707fe28ac0218a23005a2acc01480250026013400b83b700560b6c4a0896b0062261a015c3b705d60c0c09e803501a20074015812f0b6e25c44d18949015e01843638052806b23ec483803511e9005e0128027005200b400983ff1456002c00a801d0622005c1eb82db01a62a04008813d093204fc027809d01a1005e026802b05d60c0c4c0885f10ba0f2c02b80f30b52150c0808a4100b223f2009c3ff1456002c00b8a231566207c41088bb00920c44027805700c6004c13d84e5055a05d409281130149018e559889f1042207c1ff8a2b002a288c031830f06d20dc404a80d501ee0b4407e809b086a0294167806501a1018e458889f1286094445e8153074a05240478a13059a029202bc2df08f215c41ea84a9049a0454509404f82aa034a024c8b1115623041db803182d60382016c029004e013c0248185117600c41eb83ff0846068c240811b117a22c40168209113d01260138381003a00a44cb83cb1172013c1eb802707fe00940778057050e04f448080310346108c06889990066046c21287c90f8604044b7819b035a155c02483f3022e070423e843902be160408684df020d015e1818865009e0f5c008803d04de20fc0f881ef12de0bac131830f128a267401ac0f300a615342d64029804e0ffc21883d30002004401a8423092a0e04027856b0051013e027818502d2) (ReplayFast.packedGroup 5 0xec40124003800200240208381013e000c1038205147a0ec4005849b01962bac06f80988007000400480410702027c0018005007e058c08f40058702112c51e849e8007022403080c10006001404f858f00c2004c09e8183035100260208001001201841de4009800200240308313040d00262258001147a0e0424f40018022002400f8a71000200f418e8015002d000600c80090022003c056801f14e2000409e40198012004400780ad003e000400c841d0036002c05c806e803702e40f88193062d0066030803d085e0c740f88aa3002d003e0048011003e003a009c49f153615ba007c1eb074607b40058a2b0022002417b80168013004400780250011003e008800909320252004c00f0022018401980b30012117c01c802f0076119c0c580128023004401080190035008605980190dcd006e3a880910eb6048c12b4019805a00cc059801f0022068437786f9035a042437b40138f1a06ac1b1858113da0b843bc4011803e00b4030803301661a9400c86b70d66006c35a4005800a06040094005800a004400981851385007609e83c50189004e002801111aa05f446d4011800a004405381811391004605388ec800b00140088169009a236a008c0a7000a0134476400580520074008802100260014511897910da01840c289cd0046268c01580c106122542015c30312a205ac02985670a96199c49c400580260e04002800b003e0c72009c01d13760ffc014802b015a004a015c031004100a600e8011004221b401489bb005600c60c289b4805701841698499137d00a61d880b9017600340058a2b02a20e8c0f582f501910046447888107ae0042010c01d119623941eb83ff004201440f7402180ca0ffc1eb882910da0e040028a23041202e400588b3114607c4025825f04c6236c055889d016209ac036827f11d10076436816f119620a4030815b11b6007447588a90052008c51189a31166008418183bf115900a61f0835103de003400583b102a2025a00ec15b11b620a4436801d1346008c2048ad71456002c05d402380ca097c021401d80c2288c459802106060074456402181820c24456401d89da129402440159446047a001c0a70002000c00b8495014e015400a804f003a27140c088dc803b029c00180170042125400980a10ad604ac2c78505026200540608183011d000e053801d0006027a00ec0a700020e0200ac495008a004a001c00301360012001c0230762000c16f80b9016e018c1ad801503de002c00e402385ee07ac0f683a300a20202010c08b0061007e06482df01b202e40728a6e803b02dc06b8063001a113a00cc6ad0d3a1abc00c86a48037)) (q (ReplayFast.packedGroup 3 0x1a8c00080610d56000c42185fb0a62218434c400380c21a72000c005000602cc3738001001213642e78750800b1d6c001c003005a002c003800500ba108404f80bf007e2c2a005c0010016003426c853f06861d2a006c00d03361e82006c00b0002002403884768017000405983b302ce1bda000c00100c20302004c06108890016001802d0809000e03080010182060c0058003000a02b40048061092e163c16d8001070200740a786d48017000c00280ad0012176c00680610166002c051858f092e0b6c09e80010702003c13c8916801f053c0c0805711310026002800100060e0424c8026800b000400180ad002e) (ReplayFast.packedGroup 2 0x16600043738171000206b42c089e7091e001a000c0010006002a000c005001600242b28000801700143a881ab070e040c3a040058166001437b8781000702a400140098122000a000c0010e8d001e00086f4800b00043ce400380c2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15721 : (runProg 6 (evenMask 217) (s15721,get4 s15721 0) p15721).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h44 h63 h64 h76 h78 h80 h84 h88 h92 h103 h108 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u80 (R u76 Z597 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z603 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z608 76) 80) 92)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u92 (R u84 (R u76 Z1447 76) 84) 92)
  have u90 := (R u92 (R u84 (R u76 Z1453 76) 84) 92)
  have u96 := (R u92 (R u84 (R u76 Z1456 76) 84) 92)
  have u124 := (R u92 (R u84 (R u76 Z1459 76) 84) 92)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s15721 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5790 u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1799,(R u113 Z2605 113),(R (R Z3980 u14 14) u78 78)⟩,⟨⟨(R Z294 u78 78),Z6552,(R Z294 u78 78),(R Z294 u78 78)⟩,Z1984,Z2840,Z4568⟩,⟨⟨(R Z906 u20 20),(R (R Z6974 u24 24) u88 88),(R Z906 u20 20),(R Z906 u20 20)⟩,(R (R Z2188 u74 74) u108 108),Z3195,(R (R Z5092 u14 14) u78 78)⟩,⟨⟨(R u93 Z1487 93),(R (R Z7647 u24 24) u88 88),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u45 Z2395 45),Z3614,(R (R (R (R Z5169 u14 14) u78 78) u103 103) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5984 u24 24) u68 68) u88 88),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u44 Z1829 44),(R u84 Z2673 84),(R (R (R Z4147 u14 14) u78 78) u96 96)⟩,⟨⟨Z343,(R Z6740 u68 68),Z343,Z343⟩,Z2039,(R Z2891 u88 88),(R (R Z4759 u14 14) u78 78)⟩,⟨⟨(R u29 Z1044 29),Z7146,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u44 Z2247 44),Z3318,(R (R Z5111 u14 14) u78 78)⟩,⟨⟨(R u29 Z1509 29),(R (R Z7678 u24 24) u88 88),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2505 49),Z3688,(R (R (R Z5190 u14 14) u78 78) u124 124)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R Z6166 u64 64),(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,(R Z1867 u68 68),Z2770,(R (R Z4171 u14 14) u78 78)⟩,⟨⟨Z406,(R (R (R Z6827 u24 24) u68 68) u88 88),Z406,Z406⟩,Z2070,Z2962,(R Z4823 u124 124)⟩,⟨⟨Z1146,(R (R (R Z7333 u24 24) u75 75) u88 88),Z1146,Z1146⟩,(R u109 Z2314 109),Z3390,(R (R (R (R Z5130 u14 14) u78 78) u91 91) u103 103)⟩,⟨⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z7770,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,(R u49 Z2523 49),Z3767,(R Z5449 u91 91)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z6458 u24 24) u88 88),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,Z1956,Z2787,(R Z4244 u124 124)⟩,⟨⟨(R Z748 u16 16),(R Z6861 u68 68),(R Z748 u16 16),(R Z748 u16 16)⟩,(R u109 Z2115 109),(R u63 Z3018 63),(R (R Z5059 u14 14) u78 78)⟩,⟨⟨(R u93 Z1299 93),(R (R Z7508 u24 24) u88 88),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u45 Z2332 45),Z3498,(R (R (R Z5149 u14 14) u78 78) u103 103)⟩,⟨Z1736,(R u113 Z2556 113),Z3866,(R (R (R Z5629 u90 90) u103 103) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5807,(R u1 Z18 1),(R u1 Z18 1)⟩,(R Z1814 u103 103),(R u113 Z2615 113),Z4044⟩,⟨⟨(R Z298 u78 78),Z6614,(R Z298 u78 78),(R Z298 u78 78)⟩,Z1996,(R (R Z2864 u24 24) u64 64),(R Z4628 u103 103)⟩,⟨⟨(R Z934 u90 90),(R (R (R Z6981 u24 24) u64 64) u88 88),(R Z934 u90 90),(R Z934 u90 90)⟩,(R u44 Z2199 44),Z3207,(R (R Z5096 u14 14) u78 78)⟩,⟨⟨(R u93 Z1492 93),(R (R (R Z7651 u24 24) u64 64) u88 88),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u109 Z2409 109),Z3632,(R (R Z5174 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6012 u68 68),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u44 Z1833 44),(R u113 Z2713 113),(R (R Z4155 u14 14) u78 78)⟩,⟨⟨(R Z351 u103 103),(R (R Z6759 u68 68) u74 74),(R Z351 u103 103),(R Z351 u103 103)⟩,Z2043,(R u113 Z2921 113),(R (R Z4763 u14 14) u78 78)⟩,⟨⟨(R u93 Z1077 93),(R (R (R (R Z7176 u24 24) u74 74) u75 75) u88 88),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u44 Z2254 44),Z3324,(R (R (R (R Z5116 u14 14) u78 78) u90 90) u96 96)⟩,⟨⟨(R u29 Z1555 29),(R (R (R Z7686 u24 24) u64 64) u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2509 113),Z3726,(R Z5242 u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z6248 u24 24) u75 75) u88 88),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1871,Z2775,(R (R Z4176 u14 14) u78 78)⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R Z6842 u68 68),(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,Z2074,Z2989,(R Z4850 u96 96)⟩,⟨⟨Z1167,(R (R (R Z7338 u24 24) u75 75) u88 88),Z1167,Z1167⟩,(R u109 Z2318 109),Z3424,(R (R (R (R Z5135 u14 14) u78 78) u91 91) u124 124)⟩,⟨⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R Z7790 u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,(R u49 Z2528 49),Z3794,(R Z5506 u124 124)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z6470 u24 24) u88 88),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,Z1963,(R u63 Z2802 63),Z4336⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z6874 u68 68),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,(R u109 Z2128 109),(R (R Z3049 u91 91) u124 124),(R (R Z5063 u14 14) u78 78)⟩,⟨⟨Z1376,(R Z7566 u64 64),Z1376,Z1376⟩,(R u109 Z2356 109),Z3505,(R (R (R Z5154 u14 14) u78 78) u124 124)⟩,⟨Z1755,(R u49 Z2577 49),Z3875,(R Z5645 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5829 u103 103) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u44 Z1820 44),(R Z2652 u20 20),(R (R Z4130 u14 14) u78 78)⟩,⟨⟨Z309,(R Z6688 u64 64),Z309,Z309⟩,Z2030,Z2871,Z4680⟩,⟨⟨(R u84 Z968 84),(R Z7015 u64 64),(R u84 Z968 84),(R u84 Z968 84)⟩,Z2232,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R Z5102 u14 14) u78 78) u90 90)⟩,⟨⟨(R u93 Z1498 93),(R (R Z7657 u24 24) u88 88),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R (R Z2459 u16 16) u64 64),Z3641,(R (R Z5179 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z6054 u24 24) u88 88),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1837,Z2734,(R (R (R Z4159 u14 14) u78 78) u103 103)⟩,⟨⟨Z357,(R (R (R Z6806 u24 24) u68 68) u88 88),Z357,Z357⟩,Z2047,(R u113 Z2934 113),(R Z4772 u91 91)⟩,⟨⟨(R Z1116 u24 24),(R (R (R Z7230 u24 24) u74 74) u88 88),(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R u44 (R Z2265 u12 12) 44),Z3339,(R (R (R Z5120 u14 14) u78 78) u90 90)⟩,⟨⟨(R u29 Z1565 29),(R Z7740 u64 64),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2513 113),Z3738,(R Z5287 u103 103)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6350,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1920 u103 103),Z2779,(R (R Z4182 u14 14) u78 78)⟩,⟨⟨(R Z536 u12 12),(R Z6848 u68 68),(R Z536 u12 12),(R Z536 u12 12)⟩,(R Z2078 u103 103),(R (R Z2996 u90 90) u124 124),Z4874⟩,⟨⟨(R Z1196 u88 88),(R Z7383 u75 75),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u109 Z2322 109),Z3463,(R (R (R (R Z5140 u14 14) u78 78) u96 96) u103 103)⟩,⟨⟨(R u49 (R u1 Z1679 1) 49),(R Z7814 u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2532 49),Z3825,(R (R Z5563 u103 103) u124 124)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z6478 u24 24) u88 88),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1969,Z2817,Z4402⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z6889 u24 24) u88 88),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u44 Z2152 44),(R u44 Z3060 44),(R (R Z5067 u14 14) u78 78)⟩,⟨⟨(R u29 Z1468 29),(R (R Z7573 u24 24) u88 88),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u109 Z2361 109),Z3542,(R (R Z5159 u14 14) u78 78)⟩,⟨Z1762,(R u49 Z2587 49),Z3881,(R (R Z5714 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5845,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1825,(R u84 Z2661 84),(R (R (R Z4138 u14 14) u78 78) u90 90)⟩,⟨⟨Z318,(R (R (R Z6719 u24 24) u68 68) u88 88),Z318,Z318⟩,Z2035,Z2883,(R (R (R Z4755 u14 14) u78 78) u90 90)⟩,⟨⟨(R u84 Z1019 84),(R (R Z7110 u24 24) u88 88),(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R (R Z2239 u75 75) u108 108),(R (R (R Z3313 u96 96) u124 124) u127 127),(R (R (R Z5107 u14 14) u78 78) u103 103)⟩,⟨⟨(R u29 Z1502 29),(R (R Z7663 u24 24) u88 88),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u80 Z2477 80),Z3649,(R (R (R Z5184 u14 14) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z6122 u24 24) u88 88),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1850,Z2763,(R (R Z4166 u14 14) u78 78)⟩,⟨⟨Z383,(R (R (R Z6821 u24 24) u68 68) u88 88),Z383,Z383⟩,Z2053,Z2950,(R Z4805 u103 103)⟩,⟨⟨(R Z1142 u88 88),(R Z7278 u74 74),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u45 Z2299 45),Z3357,(R (R (R (R Z5124 u14 14) u78 78) u90 90) u124 124)⟩,⟨⟨(R u63 (R u29 Z1569 29) 63),(R Z7747 u64 64),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u113 Z2517 113),Z3762,(R Z5304 u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z6404 u24 24) u88 88),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1940,Z2783,Z4216⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z6857 u68 68),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z2082,(R u63 Z3005 63),(R Z4886 u124 124)⟩,⟨⟨(R u29 Z1255 29),(R (R Z7503 u24 24) u88 88),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2326 109),Z3489,(R (R (R Z5144 u14 14) u78 78) u96 96)⟩,⟨⟨(R u113 (R u65 Z1705 65) 113),(R Z7852 u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2552 113),Z3854,(R (R (R Z5605 u90 90) u96 96) u124 124)⟩⟩,⟨⟨⟨Z247,(R (R Z6486 u24 24) u88 88),Z247,Z247⟩,Z1974,(R Z2836 u103 103),Z4556⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z6947 u24 24) u88 88),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R Z2183 u108 108),(R u109 (R u93 Z3151 93) 109),(R (R Z5071 u14 14) u78 78)⟩,⟨⟨(R (R u29 Z1483 29) u61 61),Z7618,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u63 (R u45 Z2385 45) 63),Z3572,(R (R (R Z5165 u14 14) u78 78) u103 103)⟩,⟨Z1787,(R u49 Z2591 49),Z3885,(R (R Z5750 u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5791 u103 103),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1800,(R u113 Z2612 113),Z3992⟩,⟨⟨(R Z295 u78 78),Z6588,(R Z295 u78 78),(R Z295 u78 78)⟩,Z1987,Z2843,Z4576⟩,⟨⟨(R Z907 u20 20),(R (R Z6978 u24 24) u88 88),(R Z907 u20 20),(R Z907 u20 20)⟩,Z2189,Z3198,(R (R Z5093 u14 14) u78 78)⟩,⟨⟨(R u93 Z1488 93),(R (R Z7648 u24 24) u88 88),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u63 (R u45 Z2396 45) 63),Z3615,(R (R (R Z5170 u14 14) u78 78) u103 103)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5998 u68 68),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1830,(R Z2675 u124 124),(R (R (R Z4148 u14 14) u78 78) u96 96)⟩,⟨⟨(R Z348 u103 103),(R Z6743 u68 68),(R Z348 u103 103),(R Z348 u103 103)⟩,Z2040,Z2893,(R (R (R Z4760 u14 14) u78 78) u103 103)⟩,⟨⟨(R u29 Z1050 29),Z7148,(R u29 Z1050 29),(R u29 Z1050 29)⟩,(R u44 Z2248 44),Z3319,(R (R (R Z5112 u14 14) u78 78) u124 124)⟩,⟨⟨(R u93 Z1535 93),(R (R Z7680 u24 24) u88 88),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2506 113),Z3689,Z5217⟩⟩,⟨⟨⟨Z88,(R (R (R Z6186 u24 24) u74 74) u88 88),Z88,Z88⟩,(R (R Z1868 u68 68) u108 108),Z2772,(R (R Z4172 u14 14) u78 78)⟩,⟨⟨(R u1 Z408 1),(R (R (R (R Z6828 u24 24) u64 64) u68 68) u88 88),(R u1 Z408 1),(R u1 Z408 1)⟩,Z2071,Z2965,(R Z4831 u90 90)⟩,⟨⟨(R Z1147 u88 88),(R (R (R Z7334 u24 24) u75 75) u88 88),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u109 Z2315 109),Z3413,(R (R (R Z5131 u14 14) u78 78) u91 91)⟩,⟨⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z7771,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,(R u49 Z2524 49),Z3773,(R (R Z5461 u96 96) u124 124)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z6460 u24 24) u88 88),(R Z163 u12 12),(R Z163 u12 12)⟩,Z1957,(R u63 Z2795 63),Z4248⟩,⟨⟨(R u80 Z759 80),(R (R Z6862 u64 64) u68 68),(R u80 Z759 80),(R u80 Z759 80)⟩,(R u109 Z2116 109),Z3023,(R (R (R Z5060 u14 14) u78 78) u90 90)⟩,⟨⟨(R (R Z1304 u90 90) u91 91),(R (R Z7509 u24 24) u88 88),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,(R u45 Z2334 45),Z3500,(R (R Z5151 u14 14) u78 78)⟩,⟨Z1749,(R u113 Z2557 113),Z3868,(R Z5633 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5808 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1815,(R u113 Z2616 113),(R (R Z4122 u14 14) u78 78)⟩,⟨⟨(R Z299 u78 78),Z6616,(R Z299 u78 78),(R Z299 u78 78)⟩,Z1998,(R (R Z2865 u24 24) u64 64),(R Z4630 u103 103)⟩,⟨⟨Z936,Z7010,Z936,Z936⟩,Z2205,Z3208,(R (R Z5097 u14 14) u78 78)⟩,⟨⟨(R u93 Z1495 93),(R (R Z7652 u24 24) u88 88),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u109 Z2412 109),Z3633,(R (R (R Z5175 u14 14) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z6026 u64 64) u68 68),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1834,(R u113 Z2714 113),(R (R Z4156 u14 14) u78 78)⟩,⟨⟨(R Z352 u103 103),(R (R (R (R Z6767 u24 24) u68 68) u75 75) u88 88),(R Z352 u103 103),(R Z352 u103 103)⟩,Z2044,(R u113 Z2927 113),(R (R Z4764 u14 14) u78 78)⟩,⟨⟨(R u93 Z1083 93),(R (R (R Z7203 u24 24) u74 74) u88 88),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u44 Z2256 44),Z3325,(R (R (R Z5117 u14 14) u78 78) u90 90)⟩,⟨⟨(R u29 Z1556 29),(R (R (R Z7687 u24 24) u64 64) u88 88),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2510 113),Z3729,(R (R Z5244 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6262 u75 75),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u45 Z1873 45),Z2776,(R (R (R Z4178 u14 14) u78 78) u124 124)⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R Z6843 u68 68),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,Z2075,(R Z2993 u124 124),(R (R Z4851 u96 96) u103 103)⟩,⟨⟨(R Z1172 u24 24),(R (R (R Z7339 u24 24) u75 75) u88 88),(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R u109 Z2319 109),Z3427,(R (R (R Z5136 u14 14) u78 78) u91 91)⟩,⟨⟨(R u49 (R u1 Z1669 1) 49),(R Z7796 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2529 49),Z3799,(R Z5514 u90 90)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),(R (R Z6472 u24 24) u88 88),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,Z1966,(R u63 Z2805 63),(R Z4338 u103 103)⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z6875 u68 68),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,Z2136,(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R Z5064 u14 14) u78 78)⟩,⟨⟨Z1380,(R (R Z7568 u24 24) u88 88),Z1380,Z1380⟩,(R u109 Z2357 109),Z3506,(R (R Z5155 u14 14) u78 78)⟩,⟨Z1759,(R u49 Z2578 49),Z3878,(R (R Z5650 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5832 u103 103) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1822,(R Z2653 u20 20),(R (R Z4131 u14 14) u78 78)⟩,⟨⟨Z310,Z6696,Z310,Z310⟩,Z2032,Z2872,(R Z4711 u124 124)⟩,⟨⟨(R u84 Z969 84),(R (R Z7083 u24 24) u88 88),(R u84 Z969 84),(R u84 Z969 84)⟩,(R Z2236 u108 108),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R (R Z5104 u14 14) u78 78) u96 96)⟩,⟨⟨(R u93 Z1499 93),(R (R Z7658 u24 24) u88 88),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u80 Z2470 80),Z3642,(R (R (R Z5180 u14 14) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z6056 u24 24) u88 88),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u44 Z1838 44),Z2748,(R (R (R Z4160 u14 14) u78 78) u103 103)⟩,⟨⟨Z360,(R Z6813 u68 68),Z360,Z360⟩,Z2048,(R u113 Z2939 113),(R Z4773 u96 96)⟩,⟨⟨Z1131,(R (R (R Z7234 u24 24) u74 74) u88 88),Z1131,Z1131⟩,(R u44 (R Z2267 u12 12) 44),Z3351,(R (R (R Z5121 u14 14) u78 78) u90 90)⟩,⟨⟨(R u63 (R u29 Z1566 29) 63),Z7742,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u113 Z2514 113),Z3756,(R (R Z5289 u103 103) u124 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z6354 u24 24) u88 88),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1924,Z2780,(R (R Z4183 u14 14) u78 78)⟩,⟨⟨Z618,(R Z6850 u68 68),Z618,Z618⟩,(R Z2079 u103 103),(R (R Z2998 u90 90) u124 124),(R Z4879 u103 103)⟩,⟨⟨(R Z1197 u88 88),(R (R Z7397 u64 64) u75 75),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u109 Z2323 109),Z3464,(R (R (R Z5141 u14 14) u78 78) u96 96)⟩,⟨⟨(R u113 (R u65 Z1695 65) 113),(R Z7816 u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2549 113),Z3826,(R Z5578 u124 124)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z6480 u24 24) u88 88),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1971,Z2820,(R Z4450 u90 90)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6909 u74 74),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2156,(R u44 Z3066 44),(R (R Z5068 u14 14) u78 78)⟩,⟨⟨(R u29 Z1469 29),(R (R Z7575 u24 24) u88 88),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u109 Z2363 109),Z3543,(R (R Z5161 u14 14) u78 78)⟩,⟨Z1763,(R u49 Z2588 49),Z3882,(R (R Z5717 u96 96) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5854 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u44 Z1826 44),(R u84 Z2664 84),(R (R (R Z4142 u14 14) u78 78) u91 91)⟩,⟨⟨Z320,(R Z6723 u68 68),Z320,Z320⟩,Z2036,Z2887,(R (R (R Z4756 u14 14) u78 78) u91 91)⟩,⟨⟨(R u92 (R u84 Z1024 84) 92),(R (R Z7113 u24 24) u88 88),(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,(R (R Z2240 u75 75) u108 108),(R (R Z3314 u96 96) u127 127),(R (R Z5108 u14 14) u78 78)⟩,⟨⟨(R u29 Z1504 29),(R (R Z7664 u24 24) u88 88),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u80 Z2481 80),Z3675,(R (R Z5185 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6124 u24 24) u88 88),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1856,Z2764,(R (R Z4167 u14 14) u78 78)⟩,⟨⟨(R u80 Z388 80),(R (R (R Z6824 u24 24) u68 68) u88 88),(R u80 Z388 80),(R u80 Z388 80)⟩,Z2067,Z2958,(R Z4810 u124 124)⟩,⟨⟨(R Z1143 u88 88),(R (R Z7292 u64 64) u74 74),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u45 Z2305 45),Z3359,(R (R (R Z5125 u14 14) u78 78) u90 90)⟩,⟨⟨(R u93 Z1593 93),Z7754,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2518 113),Z3763,(R Z5310 u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6448 u64 64),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1943,Z2784,Z4220⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z6858 u68 68),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u45 Z2084 45),(R u63 Z3006 63),Z4887⟩,⟨⟨(R u29 Z1260 29),(R (R Z7504 u24 24) u88 88),(R u29 Z1260 29),(R u29 Z1260 29)⟩,(R u109 Z2328 109),Z3493,(R (R (R (R Z5145 u14 14) u78 78) u96 96) u124 124)⟩,⟨Z1712,(R u113 Z2553 113),Z3855,(R (R Z5606 u90 90) u96 96)⟩⟩,⟨⟨⟨Z263,(R (R Z6488 u24 24) u88 88),Z263,Z263⟩,Z1975,(R (R Z2837 u103 103) u127 127),(R Z4558 u103 103)⟩,⟨⟨Z883,(R (R Z6959 u24 24) u88 88),Z883,Z883⟩,(R (R Z2184 u74 74) u108 108),Z3158,(R (R (R Z5089 u14 14) u78 78) u90 90)⟩,⟨⟨(R u93 Z1484 93),(R Z7632 u64 64),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u45 Z2386 45),Z3575,(R (R (R Z5166 u14 14) u78 78) u103 103)⟩,⟨Z1788,(R u113 Z2602 113),Z3886,Z5754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5797,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1812 u103 103),(R u113 Z2613 113),Z4012⟩,⟨⟨Z296,(R Z6600 u64 64),Z296,Z296⟩,Z1989,Z2846,(R Z4592 u103 103)⟩,⟨⟨(R u84 Z921 84),(R (R Z6979 u24 24) u88 88),(R u84 Z921 84),(R u84 Z921 84)⟩,(R u44 Z2197 44),Z3199,(R (R (R Z5094 u14 14) u78 78) u103 103)⟩,⟨⟨(R u93 Z1490 93),(R (R Z7649 u24 24) u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u45 Z2397 45),Z3618,(R (R Z5172 u14 14) u78 78)⟩⟩,⟨⟨⟨Z35,(R Z6000 u68 68),Z35,Z35⟩,Z1831,(R u49 Z2682 49),(R (R Z4151 u14 14) u78 78)⟩,⟨⟨(R Z349 u103 103),(R (R (R (R Z6752 u24 24) u68 68) u74 74) u88 88),(R Z349 u103 103),(R Z349 u103 103)⟩,Z2041,(R u49 Z2895 49),(R (R Z4761 u14 14) u78 78)⟩,⟨⟨(R u29 Z1051 29),Z7150,(R u29 Z1051 29),(R u29 Z1051 29)⟩,(R u44 Z2250 44),Z3320,(R (R Z5113 u14 14) u78 78)⟩,⟨⟨Z1553,(R (R Z7682 u24 24) u88 88),Z1553,Z1553⟩,(R u113 Z2507 113),Z3699,(R Z5232 u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z6188 u24 24) u74 74) u88 88),(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1869 u68 68) u108 108),Z2773,(R (R Z4174 u14 14) u78 78)⟩,⟨⟨(R u1 Z421 1),(R Z6839 u68 68),(R u1 Z421 1),(R u1 Z421 1)⟩,Z2072,Z2970,(R (R Z4835 u90 90) u124 124)⟩,⟨⟨Z1148,(R (R (R Z7335 u24 24) u75 75) u88 88),Z1148,Z1148⟩,(R u109 Z2316 109),Z3417,(R (R (R Z5133 u14 14) u78 78) u91 91)⟩,⟨⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z7772,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u49 Z2525 49),Z3774,(R Z5500 u124 124)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z6462 u24 24) u88 88),(R Z164 u20 20),(R Z164 u20 20)⟩,Z1960,(R u63 Z2796 63),(R Z4318 u90 90)⟩,⟨⟨(R Z776 u75 75),(R Z6869 u68 68),(R Z776 u75 75),(R Z776 u75 75)⟩,(R u109 Z2121 109),(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z5061 u14 14) u78 78) u91 91)⟩,⟨⟨Z1327,(R (R Z7510 u24 24) u88 88),Z1327,Z1327⟩,(R u45 Z2335 45),Z3501,(R (R Z5152 u14 14) u78 78)⟩,⟨Z1751,(R u113 Z2558 113),Z3873,(R (R Z5635 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5820 u103 103) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z1817 u103 103),(R u113 Z2617 113),(R (R Z4123 u14 14) u78 78)⟩,⟨⟨Z300,(R Z6628 u64 64),Z300,Z300⟩,Z1999,Z2867,(R Z4636 u103 103)⟩,⟨⟨(R Z959 u20 20),Z7013,(R Z959 u20 20),(R Z959 u20 20)⟩,Z2209,Z3209,(R (R Z5098 u14 14) u78 78)⟩,⟨⟨(R u93 Z1496 93),(R (R Z7655 u24 24) u88 88),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u109 Z2421 109),Z3637,(R (R Z5176 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6038 u75 75),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u44 Z1835 44),(R u113 Z2719 113),(R (R (R Z4157 u14 14) u78 78) u103 103)⟩,⟨⟨Z353,(R (R Z6774 u68 68) u75 75),Z353,Z353⟩,Z2045,(R u113 Z2928 113),(R (R (R Z4765 u14 14) u78 78) u124 124)⟩,⟨⟨Z1095,(R (R (R Z7228 u24 24) u74 74) u88 88),Z1095,Z1095⟩,(R u44 Z2259 44),Z3328,(R (R (R Z5118 u14 14) u78 78) u90 90)⟩,⟨⟨(R u63 (R u29 Z1557 29) 63),Z7733,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u113 Z2511 113),Z3732,(R Z5245 u90 90)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z6278 u75 75),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u109 Z1905 109),Z2777,(R (R (R Z4179 u14 14) u78 78) u124 124)⟩,⟨⟨(R Z483 u12 12),(R Z6845 u68 68),(R Z483 u12 12),(R Z483 u12 12)⟩,Z2076,(R (R Z2994 u90 90) u124 124),(R Z4868 u103 103)⟩,⟨⟨Z1193,(R (R (R (R Z7342 u24 24) u64 64) u75 75) u88 88),Z1193,Z1193⟩,(R u109 Z2320 109),Z3430,(R (R (R Z5138 u14 14) u78 78) u96 96)⟩,⟨⟨(R u49 (R u1 Z1675 1) 49),Z7803,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2530 49),Z3811,(R Z5543 u103 103)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z6474 u24 24) u88 88),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1967,(R u63 Z2807 63),(R Z4340 u103 103)⟩,⟨⟨(R (R u80 (R Z827 u78 78) 80) u96 96),(R (R Z6877 u64 64) u68 68),(R (R u80 (R Z827 u78 78) 80) u96 96),(R (R u80 (R Z827 u78 78) 80) u96 96)⟩,(R u44 Z2150 44),Z3054,(R (R (R Z5065 u14 14) u78 78) u103 103)⟩,⟨⟨(R Z1382 u28 28),(R (R Z7569 u24 24) u88 88),(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u109 Z2358 109),Z3528,(R (R (R Z5157 u14 14) u78 78) u103 103)⟩,⟨Z1760,(R u49 Z2579 49),Z3879,(R (R Z5699 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5835 u103 103) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u44 Z1823 44),(R Z2654 u20 20),(R (R Z4134 u14 14) u78 78)⟩,⟨⟨Z314,(R Z6700 u64 64),Z314,Z314⟩,Z2033,Z2877,(R (R Z4751 u14 14) u78 78)⟩,⟨⟨(R Z988 u91 91),(R (R Z7108 u24 24) u88 88),(R Z988 u91 91),(R Z988 u91 91)⟩,(R (R Z2237 u75 75) u108 108),Z3304,(R (R Z5105 u14 14) u78 78)⟩,⟨⟨Z1500,(R (R (R Z7659 u24 24) u64 64) u88 88),Z1500,Z1500⟩,(R u80 Z2471 80),Z3644,(R (R Z5181 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6098 u64 64),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1845,Z2754,(R (R Z4162 u14 14) u78 78)⟩,⟨⟨Z366,(R (R (R Z6819 u24 24) u68 68) u88 88),Z366,Z366⟩,Z2049,Z2946,(R Z4781 u124 124)⟩,⟨⟨Z1140,(R (R (R (R Z7237 u24 24) u64 64) u74 74) u88 88),Z1140,Z1140⟩,(R u44 (R Z2268 u12 12) 44),Z3352,(R (R (R Z5122 u14 14) u78 78) u90 90)⟩,⟨⟨(R u29 Z1567 29),Z7743,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2515 113),Z3758,(R Z5295 u124 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z6356 u24 24) u88 88),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1936,Z2781,Z4194⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z6851 u68 68),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R Z2080 u103 103),Z2999,(R (R Z4880 u103 103) u124 124)⟩,⟨⟨(R Z1198 u88 88),(R (R Z7489 u24 24) u88 88),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u109 Z2324 109),Z3465,(R (R (R Z5142 u14 14) u78 78) u96 96)⟩,⟨⟨(R u113 (R u65 Z1701 65) 113),(R Z7817 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2550 113),Z3830,(R Z5581 u124 124)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z6482 u24 24) u88 88),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1972,(R (R Z2834 u103 103) u127 127),(R Z4499 u91 91)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z6920 u24 24) u75 75) u88 88),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2170,(R u109 (R u93 Z3141 93) 109),(R (R Z5069 u14 14) u78 78)⟩,⟨⟨(R u29 Z1470 29),(R (R (R Z7577 u24 24) u64 64) u88 88),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R Z2381 u78 78),Z3563,(R (R (R Z5162 u14 14) u78 78) u124 124)⟩,⟨Z1765,(R u49 Z2589 49),Z3883,(R (R Z5735 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5866 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u44 Z1827 44),(R u84 Z2667 84),(R (R (R Z4143 u14 14) u78 78) u91 91)⟩,⟨⟨Z323,(R Z6726 u68 68),Z323,Z323⟩,Z2037,(R Z2888 u88 88),(R (R (R Z4757 u14 14) u78 78) u96 96)⟩,⟨⟨(R u92 (R u84 Z1030 84) 92),(R (R Z7114 u24 24) u88 88),(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,(R Z2241 u75 75),(R (R (R Z3315 u96 96) u124 124) u127 127),(R (R Z5109 u14 14) u78 78)⟩,⟨⟨(R u29 Z1505 29),(R (R Z7665 u24 24) u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R Z2482 u108 108),Z3680,(R (R (R Z5187 u14 14) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6154,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1865 u108 108),Z2768,(R (R Z4168 u14 14) u78 78)⟩,⟨⟨(R u80 Z394 80),(R (R (R Z6825 u24 24) u68 68) u88 88),(R u80 Z394 80),(R u80 Z394 80)⟩,Z2068,Z2959,(R Z4818 u103 103)⟩,⟨⟨(R Z1144 u88 88),(R (R (R Z7308 u24 24) u75 75) u88 88),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R (R u45 Z2312 45) u61 61),Z3382,(R (R (R (R Z5127 u14 14) u78 78) u91 91) u96 96)⟩,⟨⟨(R (R (R Z1604 u91 91) u96 96) u127 127),(R Z7758 u64 64),(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,(R u113 Z2519 113),Z3764,(R (R Z5432 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6454 u24 24) u88 88),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1948,Z2785,(R Z4224 u103 103)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z6859 u68 68),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z2107,Z3009,(R Z4901 u124 124)⟩,⟨⟨(R u29 Z1261 29),(R (R Z7506 u24 24) u88 88),(R u29 Z1261 29),(R u29 Z1261 29)⟩,(R u45 Z2330 45),Z3495,(R (R (R Z5146 u14 14) u78 78) u96 96)⟩,⟨Z1734,(R u113 Z2554 113),Z3857,(R Z5610 u90 90)⟩⟩,⟨⟨⟨Z289,(R (R (R Z6490 u24 24) u64 64) u88 88),Z289,Z289⟩,Z1976,(R (R Z2838 u103 103) u127 127),(R Z4560 u103 103)⟩,⟨⟨Z900,(R (R Z6972 u24 24) u88 88),Z900,Z900⟩,(R (R Z2185 u74 74) u108 108),(R (R Z3181 u61 61) u64 64),(R (R (R Z5090 u14 14) u78 78) u91 91)⟩,⟨⟨(R u93 Z1485 93),(R (R Z7643 u24 24) u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u45 Z2393 45),Z3589,(R (R (R Z5167 u14 14) u78 78) u103 103)⟩,⟨Z1789,(R u113 Z2603 113),(R (R Z3978 u14 14) u78 78),(R Z5758 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5802,(R u1 Z12 1),(R u1 Z12 1)⟩,(R Z1813 u103 103),(R u113 Z2614 113),Z4016⟩,⟨⟨(R Z297 u78 78),Z6606,(R Z297 u78 78),(R Z297 u78 78)⟩,Z1994,Z2852,Z4616⟩,⟨⟨(R u84 Z922 84),(R (R Z6980 u24 24) u88 88),(R u84 Z922 84),(R u84 Z922 84)⟩,(R u44 Z2198 44),Z3206,(R (R Z5095 u14 14) u78 78)⟩,⟨⟨(R u93 Z1491 93),(R (R Z7650 u24 24) u88 88),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u63 (R u45 Z2398 45) 63),Z3619,(R (R Z5173 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6006 u68 68),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u44 Z1832 44),(R u113 Z2708 113),(R (R Z4152 u14 14) u78 78)⟩,⟨⟨(R Z350 u103 103),(R (R Z6756 u68 68) u74 74),(R Z350 u103 103),(R Z350 u103 103)⟩,Z2042,(R u49 Z2907 49),(R (R Z4762 u14 14) u78 78)⟩,⟨⟨(R u93 Z1070 93),(R Z7151 u64 64),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u44 Z2253 44),Z3323,(R (R (R (R Z5115 u14 14) u78 78) u90 90) u91 91)⟩,⟨⟨(R u29 Z1554 29),(R (R (R Z7684 u24 24) u64 64) u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2508 113),Z3725,(R Z5240 u90 90)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z6246 u24 24) u75 75) u88 88),(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z1870 u68 68) u108 108),Z2774,(R (R Z4175 u14 14) u78 78)⟩,⟨⟨(R u65 Z452 65),(R Z6840 u68 68),(R u65 Z452 65),(R u65 Z452 65)⟩,Z2073,Z2978,(R Z4836 u90 90)⟩,⟨⟨Z1161,(R (R (R Z7337 u24 24) u75 75) u88 88),Z1161,Z1161⟩,(R u109 Z2317 109),Z3422,(R (R (R Z5134 u14 14) u78 78) u91 91)⟩,⟨⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R Z7786 u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,(R u49 Z2526 49),Z3793,(R Z5503 u124 124)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z6464 u24 24) u88 88),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,Z1962,Z2797,Z4334⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z6873 u64 64) u68 68),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,(R u109 Z2122 109),(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z5062 u14 14) u78 78) u96 96)⟩,⟨⟨(R Z1329 u28 28),(R (R (R Z7511 u24 24) u64 64) u88 88),(R Z1329 u28 28),(R Z1329 u28 28)⟩,(R u45 Z2337 45),Z3503,(R (R Z5153 u14 14) u78 78)⟩,⟨Z1753,(R u49 Z2576 49),Z3874,(R (R Z5644 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5828 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1818,(R Z2651 u20 20),(R (R Z4124 u14 14) u78 78)⟩,⟨⟨Z308,Z6656,Z308,Z308⟩,Z2001,Z2869,(R Z4644 u103 103)⟩,⟨⟨(R Z960 u20 20),Z7014,(R Z960 u20 20),(R Z960 u20 20)⟩,Z2229,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z5099 u14 14) u78 78) u124 124)⟩,⟨⟨(R u93 Z1497 93),(R (R Z7656 u24 24) u88 88),(R u93 Z1497 93),(R u93 Z1497 93)⟩,Z2435,Z3639,(R (R Z5178 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6046,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u44 Z1836 44),Z2731,(R (R (R Z4158 u14 14) u78 78) u103 103)⟩,⟨⟨Z354,(R (R (R Z6794 u24 24) u68 68) u88 88),Z354,Z354⟩,Z2046,(R u113 Z2933 113),(R (R Z4766 u14 14) u78 78)⟩,⟨⟨Z1114,(R (R (R Z7229 u24 24) u74 74) u88 88),Z1114,Z1114⟩,(R u44 (R Z2264 u12 12) 44),Z3335,(R (R (R (R Z5119 u14 14) u78 78) u90 90) u103 103)⟩,⟨⟨(R u29 Z1564 29),Z7735,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2512 113),Z3733,(R Z5253 u91 91)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z6292 u64 64) u75 75),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u109 Z1906 109),Z2778,(R (R (R Z4180 u14 14) u78 78) u124 124)⟩,⟨⟨Z531,(R (R Z6847 u64 64) u68 68),Z531,Z531⟩,(R Z2077 u103 103),(R (R Z2995 u90 90) u124 124),(R Z4873 u124 124)⟩,⟨⟨(R Z1195 u88 88),(R (R Z7376 u64 64) u75 75),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u109 Z2321 109),Z3460,(R (R (R Z5139 u14 14) u78 78) u96 96)⟩,⟨⟨(R u49 (R u1 Z1678 1) 49),(R Z7807 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2531 49),Z3823,Z5547⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z6476 u24 24) u88 88),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1968,Z2810,Z4382⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z6883 u64 64) u68 68),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u44 Z2151 44),(R u44 Z3055 44),(R (R Z5066 u14 14) u78 78)⟩,⟨⟨(R Z1383 u28 28),(R (R Z7570 u24 24) u88 88),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u109 Z2360 109),Z3540,(R (R Z5158 u14 14) u78 78)⟩,⟨Z1761,(R u49 Z2586 49),Z3880,(R Z5710 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5844 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1824,Z2660,(R (R Z4135 u14 14) u78 78)⟩,⟨⟨Z317,(R Z6712 u64 64),Z317,Z317⟩,Z2034,Z2878,(R (R Z4753 u14 14) u78 78)⟩,⟨⟨(R u92 (R u84 Z1017 84) 92),(R (R Z7109 u24 24) u88 88),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,(R (R Z2238 u75 75) u108 108),(R (R (R Z3312 u96 96) u124 124) u127 127),(R (R Z5106 u14 14) u78 78)⟩,⟨⟨(R u29 Z1501 29),(R (R Z7662 u24 24) u88 88),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u80 Z2476 80),Z3647,(R (R Z5183 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6118,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1847,Z2755,(R (R Z4163 u14 14) u78 78)⟩,⟨⟨(R u80 Z381 80),(R (R (R Z6820 u24 24) u68 68) u88 88),(R u80 Z381 80),(R u80 Z381 80)⟩,Z2050,Z2947,Z4782⟩,⟨⟨Z1141,(R (R Z7271 u64 64) u74 74),Z1141,Z1141⟩,(R u45 Z2297 45),Z3355,(R (R (R Z5123 u14 14) u78 78) u90 90)⟩,⟨⟨(R u63 (R u29 Z1568 29) 63),Z7745,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u113 Z2516 113),Z3759,Z5296⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z6402 u24 24) u88 88),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1937,Z2782,(R Z4206 u91 91)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z6855 u64 64) u68 68),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,(R Z2081 u103 103),Z3003,(R Z4881 u103 103)⟩,⟨⟨(R Z1199 u88 88),(R (R Z7502 u24 24) u88 88),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u109 Z2325 109),Z3488,(R (R (R Z5143 u14 14) u78 78) u96 96)⟩,⟨⟨(R u113 (R u65 Z1704 65) 113),(R Z7842 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2551 113),Z3847,(R (R Z5601 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z6484 u24 24) u88 88),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1973,(R Z2835 u127 127),(R Z4534 u96 96)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6924 u75 75),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2179,(R u109 (R u93 Z3150 93) 109),(R (R (R Z5070 u14 14) u78 78) u124 124)⟩,⟨⟨(R u29 Z1477 29),(R Z7611 u64 64),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u45 Z2384 45),Z3564,(R (R Z5163 u14 14) u78 78)⟩,⟨Z1770,(R u49 Z2590 49),Z3884,(R Z5736 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5982 u24 24) u68 68) u88 88),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1828,(R u84 Z2670 84),(R (R (R Z4146 u14 14) u78 78) u96 96)⟩,⟨⟨Z340,(R (R (R Z6736 u24 24) u68 68) u88 88),Z340,Z340⟩,Z2038,(R Z2889 u88 88),(R (R Z4758 u14 14) u78 78)⟩,⟨⟨(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R (R Z7117 u24 24) u64 64) u88 88),(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R u84 (R Z1038 u68 68) 84) u88 88)⟩,(R u44 Z2243 44),(R (R Z3316 u96 96) u124 124),(R (R Z5110 u14 14) u78 78)⟩,⟨⟨(R u29 Z1507 29),(R (R (R Z7666 u24 24) u64 64) u88 88),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2490 49),Z3684,(R (R Z5188 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6156,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1866 u68 68) u108 108),Z2769,(R (R Z4170 u14 14) u78 78)⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R (R (R Z6826 u24 24) u68 68) u88 88),(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,Z2069,Z2961,Z4822⟩,⟨⟨(R Z1145 u88 88),(R (R (R Z7320 u24 24) u75 75) u88 88),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u109 Z2313 109),Z3385,(R (R (R Z5129 u14 14) u78 78) u91 91)⟩,⟨⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R Z7762 u64 64),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,(R u113 Z2521 113),Z3765,(R Z5441 u90 90)⟩⟩,⟨⟨⟨Z148,(R (R Z6456 u24 24) u88 88),Z148,Z148⟩,Z1951,Z2786,Z4232⟩,⟨⟨(R Z747 u16 16),(R Z6860 u68 68),(R Z747 u16 16),(R Z747 u16 16)⟩,(R u109 Z2110 109),(R u63 Z3012 63),(R (R Z5058 u14 14) u78 78)⟩,⟨⟨(R u29 Z1267 29),(R (R Z7507 u24 24) u88 88),(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R u45 Z2331 45),Z3496,(R (R Z5148 u14 14) u78 78)⟩,⟨Z1735,(R u113 Z2555 113),Z3861,(R (R Z5614 u90 90) u124 124)⟩⟩,⟨⟨⟨Z292,(R (R (R Z6492 u24 24) u64 64) u88 88),Z292,Z292⟩,Z1983,(R (R Z2839 u103 103) u127 127),Z4566⟩,⟨⟨Z901,(R (R Z6973 u24 24) u88 88),Z901,Z901⟩,(R (R Z2186 u74 74) u108 108),(R (R Z3182 u61 61) u64 64),(R (R (R Z5091 u14 14) u78 78) u96 96)⟩,⟨⟨(R u93 Z1486 93),(R (R Z7644 u24 24) u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u63 (R u45 Z2394 45) 63),Z3613,(R (R (R Z5168 u14 14) u78 78) u103 103)⟩,⟨Z1791,(R u113 Z2604 113),(R (R Z3979 u14 14) u78 78),(R Z5764 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15721 ok15721)
