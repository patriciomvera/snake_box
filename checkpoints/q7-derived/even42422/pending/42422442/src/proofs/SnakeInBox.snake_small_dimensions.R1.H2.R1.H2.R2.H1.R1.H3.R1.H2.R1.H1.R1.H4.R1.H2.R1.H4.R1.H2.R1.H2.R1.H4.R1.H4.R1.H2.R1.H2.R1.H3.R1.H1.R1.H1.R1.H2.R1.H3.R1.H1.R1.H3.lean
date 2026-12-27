import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s38317 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 936830093601931284) (lf 57349)) (node (lf 7046766629) (lf 918841536971112478) (lf 7046766629) (lf 7046766629)) (node (lf 1646665) (lf 1134992876326158364) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 1130522263121756172) (lf 1876069) (lf 1876069))) (node (node (lf 13355835527) (lf 3277113) (lf 134151559610406) (lf 13355835527)) (node (lf 11216124835161132335144) (lf 878307492667850806) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 112713566560397) (lf 918828887084204072) (lf 112713566560397) (lf 112713566560397)) (node (lf 1117024664621465800) (lf 1071946881670430756) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1712271) (lf 3342697) (lf 1712271) (lf 1712271)) (node (lf 9076653869361651925142) (lf 112160655638556) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 117112149942421) (lf 9298023798844391161900) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727597867123) (lf 1044949473161969744) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10551960965571011592206) (lf 12215148598) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12684992669) (lf 136351522422836) (lf 12684992669) (lf 12684992669)) (node (lf 2056395) (lf 8855392028460266979400) (lf 2056395) (lf 2056395)) (node (lf 66528306077785) (lf 91268592222216) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 1204359) (lf 3178773) (lf 118757322850326) (lf 1204359)) (node (lf 8633859947400709554314) (lf 112163272884264) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259970569) (lf 9150485866255372320796) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 828747553117241358) (lf 15369543845) (lf 15369543845))) (node (node (lf 5033271307) (lf 3342661) (lf 7674737355146901635140) (lf 5033271307)) (node (lf 64325255864371) (lf 954873085252239432) (lf 64325255864371) (lf 64325255864371)) (node (lf 12322848423588385046542) (lf 1080962874132037672) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 110016382146554406048989228) (lf 1098969578946330662) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 29139004465171) (lf 3162487) (lf 29139004465171) (lf 29139004465171)) (node (lf 11511308769138242388008) (lf 123155906297886) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 16577667271) (lf 8855337970971087274030) (lf 16577667271) (lf 16577667271)) (node (lf 139104664576213) (lf 1130537661385048152) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 319523) (lf 14228414548) (lf 319523) (lf 319523)) (node (lf 17114341567) (lf 131954281152576) (lf 17114341567) (lf 17114341567)) (node (lf 8523620447) (lf 9298276037806919712880) (lf 8523620447) (lf 8523620447)) (node (lf 136905641238713) (lf 8560262102494514708488) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 4630618117) (lf 3440927) (lf 7305793448880598712356) (lf 4630618117)) (node (lf 103365704237196) (lf 900827139401121836) (lf 103365704237196) (lf 103365704237196)) (node (lf 119311039013061) (lf 7084324430306089467934) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257831) (lf 10403037198) (lf 15638257831) (lf 15638257831))) (node (node (lf 112710479093899) (lf 3293523) (lf 114362497499206) (lf 112710479093899)) (node (lf 103916265447589) (lf 1008922877850550356) (lf 103916265447589) (lf 103916265447589)) (node (lf 14027432137) (lf 1008916274136809512) (lf 14027432137) (lf 14027432137)) (node (lf 140203773485231) (lf 891820488761327684) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 954862087049461892) (lf 3506557) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548459) (lf 16912449576) (lf 1548459) (lf 1548459)) (node (lf 66526963769429) (lf 8855301945472603127860) (lf 66526963769429) (lf 66526963769429)) (node (lf 9150688575524852891828) (lf 2056300) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 810742502000967812) (lf 16913031292) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1614019) (lf 139651667968076) (lf 1614019) (lf 1614019)) (node (lf 15101321433) (lf 891797947497889800) (lf 15101321433) (lf 15101321433)) (node (lf 2072701) (lf 7969876222341210996748) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1006706695) (lf 3162411) (lf 7674674288259443916838) (lf 1006706695)) (node (lf 855780147877691534) (lf 878307492130979886) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 630859) (lf 7822284265248361283614) (lf 630859) (lf 630859)) (node (lf 108807751488355205487820840) (lf 1130512368188047382) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 2080497671) (lf 3408225) (lf 127557845188696) (lf 2080497671)) (node (lf 65424767508531) (lf 1135039060579942512) (lf 65424767508531) (lf 65424767508531)) (node (lf 1990867) (lf 1135039055815114792) (lf 1990867) (lf 1990867)) (node (lf 7584194641) (lf 16845930564) (lf 7584194641) (lf 7584194641))) (node (node (lf 237595) (lf 13087522846) (lf 237595) (lf 237595)) (node (lf 4362575917) (lf 105564793733166) (lf 4362575917) (lf 4362575917)) (node (lf 778323) (lf 9150593966940080570422) (lf 778323) (lf 778323)) (node (lf 136905775440055) (lf 675614718144200712) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1035927981531652258) (lf 1080953531236483100) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 112713432342661) (lf 711654505716105244) (lf 112713432342661) (lf 112713432342661)) (node (lf 106994141370981130044981282) (lf 1130481581190922252) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1148555360443678910) (lf 108861181181966) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 90119) (lf 3211529) (lf 118757188632596) (lf 90119)) (node (lf 3825541129) (lf 1134993975838007326) (lf 3825541129) (lf 3825541129)) (node (lf 40136939708425) (lf 9297933718055750565916) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258149) (lf 137998105411596) (lf 7047258149) (lf 7047258149))) (node (node (lf 1122313) (lf 3350935) (lf 107764488110136) (lf 1122313)) (node (lf 1369155863667114024) (lf 900825483422728227) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 8117504253868195217548) (lf 1135001672419213352) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943787) (lf 1130504672680280102) (lf 16040943787) (lf 16040943787))) (node (node (lf 1712265) (lf 3260781) (lf 1712265) (lf 1712265)) (node (lf 1515577) (lf 136349911810076) (lf 1515577) (lf 1515577)) (node (lf 134705007206597) (lf 8265060173910305767468) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727597867061) (lf 1071971070926241872) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 8191210140077751713934) (lf 12886237248) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592311) (lf 109963377180726) (lf 4362592311) (lf 4362592311)) (node (lf 15101305037) (lf 9372062992111659581512) (lf 15101305037) (lf 15101305037)) (node (lf 13872496543863466164280) (lf 8560117987306438590472) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1335435) (lf 3162391) (lf 6789149506826970382372) (lf 1335435)) (node (lf 7315234859) (lf 131954482479144) (lf 7315234859) (lf 7315234859)) (node (lf 57730333745161) (lf 8855446047466539712540) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986815079) (lf 891797947900542990) (lf 7986815079) (lf 7986815079))) (node (node (lf 7453250302387237781643) (lf 3293511) (lf 114362363281476) (lf 7453250302387237781643)) (node (lf 64325255864341) (lf 1144024269602144328) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436448841) (lf 864791188308672552) (lf 5436448841) (lf 5436448841)) (node (lf 8523751535) (lf 882806692436803640) (lf 8523751535) (lf 8523751535))) (node (node (lf 46732801187861) (lf 3309943) (lf 46732801187861) (lf 46732801187861)) (node (lf 136902151184565) (lf 139648580960286) (lf 136902151184565) (lf 136902151184565)) (node (lf 14161600663) (lf 9298113871936450363438) (lf 14161600663) (lf 14161600663)) (node (lf 139104933028053) (lf 16846094424) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1368227) (lf 15033172035) (lf 1368227) (lf 1368227)) (node (lf 12819226783) (lf 112163608428616) (lf 12819226783) (lf 12819226783)) (node (lf 8523603999) (lf 698134917183275016) (lf 8523603999) (lf 8523603999)) (node (lf 1121531563521933496) (lf 1098953083654602760) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 9463472261) (lf 3178789) (lf 108862657576996) (lf 9463472261)) (node (lf 3154468903) (lf 954857689941966892) (lf 3154468903) (lf 3154468903)) (node (lf 119310502109321) (lf 6641611579735509680158) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781959) (lf 1130504671472320532) (lf 16577781959) (lf 16577781959))) (node (node (lf 11611119757) (lf 3539285) (lf 13288439878) (lf 11611119757)) (node (lf 134702591025317) (lf 1135023662652096579) (lf 134702591025317) (lf 134702591025317)) (node (lf 132506252353737) (lf 1144024264971190312) (lf 132506252353737) (lf 132506252353737)) (node (lf 1144046262788374702) (lf 1130522266879852612) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 30238650327059) (lf 3408255) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564843) (lf 100067101294636) (lf 1564843) (lf 1564843)) (node (lf 12691900407449987481672) (lf 8265096207105371308084) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 69827109511283) (lf 16846274670) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 8412526040113556504708) (lf 17047249022) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 138552693194836) (lf 1613893) (lf 1613893)) (node (lf 15101272273) (lf 1130522262853320712) (lf 15101272273) (lf 15101272273)) (node (lf 139105000128732) (lf 114358605185036) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 1543626759) (lf 3211569) (lf 7305793449980110340134) (lf 1543626759)) (node (lf 1071961176664227982) (lf 1135002771931029550) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1053954476615417994) (lf 9298077834343338311710) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 108807751488355205353373736) (lf 1130534358420930582) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11745222795) (lf 3539297) (lf 134154915053656) (lf 11745222795)) (node (lf 30239992635415) (lf 1135043458626453624) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327135158341) (lf 7527055302971760164908) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507124957392) (lf 1044943975603830854) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1269907) (lf 11544059948) (lf 1269907) (lf 1269907)) (node (lf 4094074909) (lf 123156980039726) (lf 4094074909) (lf 4094074909)) (node (lf 1827037) (lf 7822320312737077985344) (lf 1827037) (lf 1827037)) (node (lf 17114783975) (lf 7231862342004387381256) (lf 17114783975) (lf 17114783975))) (node (node (lf 2751782949) (lf 1144003926019784732) (lf 2751782949) (lf 2751782949)) (node (lf 125907840311429) (lf 8264852999531353325596) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876163) (lf 1130485979237498892) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 127552879132686) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 286739) (lf 3326217) (lf 134150351650836) (lf 286739)) (node (lf 1400875) (lf 107213926793256) (lf 1400875) (lf 1400875)) (node (lf 57730333745223) (lf 8264952078723155656732) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852564549) (lf 1130537656284774412) (lf 7852564549) (lf 7852564549))) (node (node (lf 9740205152082650513412) (lf 3506497) (lf 114361557975096) (lf 9740205152082650513412)) (node (lf 12282405043) (lf 954868679756505152) (lf 12282405043) (lf 12282405043)) (node (lf 990906280989720716) (lf 918829986595848232) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 68726792478765) (lf 936839992360697894) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 3422724115) (lf 3285391) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558569) (lf 94568603549726) (lf 35737953558569) (lf 35737953558569)) (node (lf 8117540287063797563540) (lf 9298113870836938735660) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 112434676557187077582389332) (lf 1130538760359821392) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1581215) (lf 13423108168) (lf 1581215) (lf 1581215)) (node (lf 4228309039) (lf 131953610063926) (lf 4228309039) (lf 4228309039)) (node (lf 16980353237) (lf 9298167931624653324364) (lf 16980353237) (lf 16980353237)) (node (lf 13872496542763149099064) (lf 8781532959386884407304) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 7158066364012550996100) (lf 3375389) (lf 91270471270436) (lf 7158066364012550996100)) (node (lf 7315234853) (lf 138551552344104) (lf 7315234853) (lf 7315234853)) (node (lf 128106595147973) (lf 819741997224230942) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927751) (lf 1044920335231418382) (lf 7449927751) (lf 7449927751))) (node (node (lf 42333143932933) (lf 3391821) (lf 1044942872938086468) (lf 42333143932933)) (node (lf 93091568025198314593337364) (lf 1008918479804039244) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7583965257) (lf 1116992771199516712) (lf 7583965257) (lf 7583965257)) (node (lf 8523735143) (lf 1130531062167699512) (lf 8523735143) (lf 8523735143))) (node (node (lf 117110136283283) (lf 3506553) (lf 117110136283283) (lf 117110136283283)) (node (lf 136352328261814) (lf 12214255656) (lf 136352328261814) (lf 136352328261814)) (node (lf 1108007568621060294) (lf 9371954891426951331886) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 136905641074869) (lf 1130537662458789992) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 29140078370853) (lf 16107724912) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441187619047702584) (lf 136352864600136) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1826975) (lf 1130485978969063432) (lf 1826975) (lf 1826975)) (node (lf 1121530463204868280) (lf 135249057988616) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 10000375941) (lf 3309861) (lf 9002983975657512042532) (lf 10000375941)) (node (lf 7449468967) (lf 1080971124496269356) (lf 7449468967) (lf 7449468967)) (node (lf 128107132035209) (lf 9150368773764572102686) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 1130531059751780372) (lf 1908841) (lf 1908841))) (node (node (lf 112710479093893) (lf 3342681) (lf 118761215164496) (lf 112710479093893)) (node (lf 6936804533563976614036) (lf 1080987066810892384) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1080987069898653896) (lf 1135019264605519912) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856946281) (lf 138001863508036) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671546515) (lf 3539327) (lf 10671546515) (lf 10671546515)) (node (lf 1466523) (lf 116559775957036) (lf 1466523) (lf 1466523)) (node (lf 15101272265) (lf 9371900851529957670964) (lf 15101272265) (lf 15101272265)) (node (lf 13798705064518622167094) (lf 16510050422) (lf 13798705064518622167094) (lf 13798705064518622167094))) (node (node (lf 88859811120685952419553314) (lf 774708756574732316) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 46734412128261) (lf 138553498501216) (lf 46734412128261) (lf 46734412128261)) (node (lf 827459) (lf 137997836976136) (lf 827459) (lf 827459)) (node (lf 1139548161054572732) (lf 127552744914956) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 4764917767) (lf 3195187) (lf 114360350015526) (lf 4764917767)) (node (lf 4362461225) (lf 900827139937992756) (lf 4362461225) (lf 4362461225)) (node (lf 59928820162629) (lf 9150666011339979096094) (lf 59928820162629) (lf 59928820162629)) (node (lf 136905372803301) (lf 747687708499165220) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 96217938911371) (lf 3260771) (lf 16375513196) (lf 96217938911371)) (node (lf 93696104730989123407855638) (lf 86871887822876) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48933972254741) (lf 7084360466799689891884) (lf 48933972254741) (lf 48933972254741)) (node (lf 1990771) (lf 1071965573368102982) (lf 1990771) (lf 1990771))) (node (node (lf 1279055281468424204) (lf 11678277678) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 8389107741) (lf 139649654702126) (lf 8389107741) (lf 8389107741)) (node (lf 1810587) (lf 9371846814931498893376) (lf 1810587) (lf 1810587)) (node (lf 9372063017957968363702) (lf 90169080578056) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 3825541159) (lf 783713201077731358) (lf 3825541159) (lf 3825541159)) (node (lf 8412670170696942895236) (lf 9371657643955939688476) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892547) (lf 828747552983023628) (lf 1892547) (lf 1892547)) (node (lf 3260675) (lf 91269397528596) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204357) (lf 3293453) (lf 108861718052886) (lf 1204357)) (node (lf 11611234443) (lf 100066497314856) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874309) (lf 7379562406379015110684) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241477) (lf 1130485979371716622) (lf 15638241477) (lf 15638241477))) (node (node (lf 13490004101) (lf 3195205) (lf 127555697705016) (lf 13490004101)) (node (lf 16308953267) (lf 1135014321366990912) (lf 16308953267) (lf 16308953267)) (node (lf 7449747471) (lf 864790088797028392) (lf 7449747471) (lf 7449747471)) (node (lf 68726792429645) (lf 91269867864102) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 12013707411) (lf 3228021) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023605) (lf 105563719991326) (lf 66524816023605) (lf 66524816023605)) (node (lf 9003002018649834291348) (lf 9372080991117006307372) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 112434676557187076642734132) (lf 16846028880) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 15101075613) (lf 13691543628) (lf 15101075613) (lf 15101075613)) (node (lf 8523341871) (lf 109964048269376) (lf 8523341871) (lf 8523341871)) (node (lf 16980353181) (lf 9150666041026793046100) (lf 16980353181) (lf 16980353181)) (node (lf 136905775456473) (lf 108860778528776) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 2483101701) (lf 3490077) (lf 8560118002699601379364) (lf 2483101701)) (node (lf 103915460010125) (lf 878297596391964716) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912455614601) (lf 1116979577059868702) (lf 114912455614601) (lf 114912455614601)) (node (lf 6912794663) (lf 1071941932995690510) (lf 6912794663) (lf 6912794663))) (node (node (lf 10537246859) (lf 3408207) (lf 134153572876356) (lf 10537246859)) (node (lf 134702591025331) (lf 1135019269370642508) (lf 134702591025331) (lf 134702591025331)) (node (lf 62128917192781) (lf 1135012667535654952) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192090799) (lf 1130537659237564472) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117110136283269) (lf 3391869) (lf 117110136283269) (lf 117110136283269)) (node (lf 417835) (lf 14227767336) (lf 417835) (lf 417835)) (node (lf 1108007568620961942) (lf 9150404814656219037748) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 134705544077493) (lf 130852286480492) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 88255274414894044026257412) (lf 16644595832) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 565315) (lf 123158993305676) (lf 565315) (lf 565315)) (node (lf 1585320401457315920) (lf 828747552714588168) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2072827) (lf 6789140486433576091660) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13221666949) (lf 3227943) (lf 11006738468) (lf 13221666949)) (node (lf 61026049777679) (lf 1135014320024813612) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560226109437932765320) (lf 8264961087021922041886) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642281) (lf 1130494776001740822) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1171471) (lf 3490139) (lf 130855843250256) (lf 1171471)) (node (lf 9002857884217955877012) (lf 1117024657037197347) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12470512450370236071954) (lf 1080987063388209192) (lf 12470512450370236071954) (lf 12470512450370236071954)) (node (lf 7584211049) (lf 1130538759554515012) (lf 7584211049) (lf 7584211049))) (node (node (lf 12282224791) (lf 13087506460) (lf 12282224791) (lf 12282224791)) (node (lf 2056347) (lf 138550008840236) (lf 2056347) (lf 2056347)) (node (lf 136904298930389) (lf 9298276004821570879540) (lf 136904298930389) (lf 136904298930389)) (node (lf 140204444672231) (lf 6789041405042750504968) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 100617059360903) (lf 878307490923020316) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681115941660810297348) (lf 139654083887216) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942187) (lf 1130538755527983112) (lf 942187) (lf 942187)) (node (lf 14093884496544902398014) (lf 90169483231246) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 11208302727) (lf 3359031) (lf 1044926380263669798) (lf 11208302727)) (node (lf 7583670313) (lf 1080971125033140276) (lf 7583670313) (lf 7583670313)) (node (lf 12249124497688531386436) (lf 9372080983420424912926) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9150666052579048063176) (lf 891802896575283236) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1171597) (lf 3211625) (lf 1171597) (lf 1171597)) (node (lf 135802102669463) (lf 98966515908636) (lf 135802102669463) (lf 135802102669463)) (node (lf 12544308436063486623764) (lf 7527136367765052981292) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16577896691) (lf 13288824902) (lf 16577896691) (lf 16577896691))) (node (node (lf 103914386137229) (lf 12080930868) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980123837) (lf 112162266251316) (lf 16980123837) (lf 16980123837)) (node (lf 1826971) (lf 9150593972437638709312) (lf 1826971) (lf 1826971)) (node (lf 66528440393785) (lf 7674593206973476683784) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 57728185999399) (lf 878307491057238046) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503794375) (lf 900805692213231644) (lf 15503794375) (lf 15503794375)) (node (lf 1925283) (lf 891797947766325260) (lf 1925283) (lf 1925283)) (node (lf 3326211) (lf 101165002326036) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 114359142055956) (lf 155653)) (node (lf 31338833158153) (lf 954870333990141982) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120453701) (lf 1144000075715117084) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315726437) (lf 1044920335097200652) (lf 7315726437) (lf 7315726437))) (node (node (lf 11208417415) (lf 3359035) (lf 7305793459875714990136) (lf 11208417415)) (node (lf 1369155862459154472) (lf 900819991971561526) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 114912724033677) (lf 954857684640038952) (lf 114912724033677) (lf 114912724033677)) (node (lf 1117024664621449416) (lf 11007123492) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1155209) (lf 3178861) (lf 1155209) (lf 1155209)) (node (lf 9076626847213796245654) (lf 116558702215196) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704738771141) (lf 7527172396562072010796) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727329415253) (lf 1130531063778312272) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10551960982613777399830) (lf 12214362166) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16980091053) (lf 138550545711156) (lf 16980091053) (lf 16980091053)) (node (lf 1663131) (lf 9150593976835685220424) (lf 1663131) (lf 1663131)) (node (lf 66528306077753) (lf 7231952413996934955016) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1335431) (lf 3195157) (lf 1044917584170647574) (lf 1335431)) (node (lf 1417261) (lf 116561319460904) (lf 1417261) (lf 1417261)) (node (lf 57730333810761) (lf 9298059818845317169180) (lf 57730333810761) (lf 57730333810761)) (node (lf 1099005867796758692) (lf 1130504671069667342) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 2885804043) (lf 3162439) (lf 108864805060676) (lf 2885804043)) (node (lf 64324987412501) (lf 1080973874818842696) (lf 64324987412501) (lf 64324987412501)) (node (lf 12322920488879407054862) (lf 1116991671687872552) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 1957999) (lf 1130537658029604902) (lf 1957999) (lf 1957999))) (node (node (lf 46731190509587) (lf 3211639) (lf 46731190509587) (lf 46731190509587)) (node (lf 106115288719541) (lf 131951999451166) (lf 106115288719541) (lf 106115288719541)) (node (lf 14564253847) (lf 8855355985369596788782) (lf 14564253847) (lf 14564253847)) (node (lf 139104664576181) (lf 1130538760896692312) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 352291) (lf 14227767363) (lf 352291) (lf 352291)) (node (lf 12819292335) (lf 136352327729216) (lf 12819292335) (lf 12819292335)) (node (lf 6510338079) (lf 85221278965768) (lf 6510338079) (lf 6510338079)) (node (lf 136905641107641) (lf 118756383326216) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 2483200005) (lf 3473695) (lf 7969876235535350530084) (lf 2483200005)) (node (lf 846771849111306380) (lf 918828887084204067) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107132035269) (lf 7527046288075924013086) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577847527) (lf 16845488142) (lf 16577847527) (lf 16577847527))) (node (node (lf 10537246853) (lf 3342675) (lf 118760544075846) (lf 10537246853)) (node (lf 103916265447573) (lf 1080980471888609364) (lf 103916265447573) (lf 103916265447573)) (node (lf 132506252353741) (lf 1080973869248479272) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203773452463) (lf 1130512371275055172) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7822230220957683957892) (lf 3539325) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1548443) (lf 17046683688) (lf 1548443) (lf 1548443)) (node (lf 66526426865737) (lf 8855337974269622157364) (lf 66526426865737) (lf 66526426865737)) (node (lf 9298262528114529304756) (lf 1130537662861443182) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1026919682631049378) (lf 17046683683) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1630403) (lf 123159530176596) (lf 1630403) (lf 1630403)) (node (lf 15101321425) (lf 1130512367248523272) (lf 15101321425) (lf 15101321425)) (node (lf 14020088513050675347516) (lf 107761535320076) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1543577607) (lf 3244331) (lf 8560118003799113007142) (lf 1543577607)) (node (lf 1071961176664260774) (lf 1116988376039227438) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 876619) (lf 9150449838557864919070) (lf 876619) (lf 876619)) (node (lf 108807456308923179341512744) (lf 1130522263792844822) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 3154370575) (lf 3440993) (lf 1098997064119713880) (lf 3154370575)) (node (lf 31339772698647) (lf 1144046259834699888) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728659) (lf 1144046255204073512) (lf 1728659) (lf 1728659)) (node (lf 7584161873) (lf 936857584546742342) (lf 7584161873) (lf 7584161873))) (node (node (lf 253979) (lf 1335336) (lf 253979) (lf 253979)) (node (lf 4362575901) (lf 109962840309806) (lf 4362575901) (lf 4362575901)) (node (lf 778315) (lf 9371954895824997842998) (lf 778315) (lf 778315)) (node (lf 16712130743) (lf 82472499068936) (lf 16712130743) (lf 16712130743))) (node (node (lf 1035923583015338118) (lf 1080971123422527516) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125908377215173) (lf 6346391615862070296604) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892581) (lf 698139315498287116) (lf 1892581) (lf 1892581)) (node (lf 1148555360443547838) (lf 114358739402766) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 155655) (lf 3227913) (lf 1044916484659019796) (lf 155655)) (node (lf 7046897705) (lf 1135014319085289502) (lf 7046897705) (lf 7046897705)) (node (lf 48933703852103) (lf 6641611578635998052380) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852630117) (lf 1071941932861472780) (lf 7852630117) (lf 7852630117))) (node (node (lf 1188972292462395396) (lf 3375425) (lf 7674737348549831868472) (lf 1188972292462395396)) (node (lf 1466419) (lf 900825483422752832) (lf 1466419) (lf 1466419)) (node (lf 936861435992506508) (lf 1144008871808172072) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1126030764498567338) (lf 882796796832153638) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 114358739894408) (lf 3309933) (lf 114358739894408) (lf 114358739894408)) (node (lf 35737953558581) (lf 138548935098396) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510330671253) (lf 8855355984270085161004) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528305913909) (lf 1130534362313244752) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1302685) (lf 12885450816) (lf 1302685) (lf 1302685)) (node (lf 4362592303) (lf 112162400469046) (lf 4362592303) (lf 4362592303)) (node (lf 16980386013) (lf 8855392030659290234956) (lf 16980386013) (lf 16980386013)) (node (lf 13872496543863466033208) (lf 101164197019656) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1597579) (lf 3211543) (lf 7969741127546529169444) (lf 1597579)) (node (lf 24741897609229) (lf 136350381572136) (lf 24741897609229) (lf 24741897609229)) (node (lf 99135754491495030974873608) (lf 9150593952646429409308) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7047274567) (lf 1130512367651176462) (lf 7047274567) (lf 7047274567))) (node (node (lf 1155085) (lf 3342663) (lf 972885278900027460) (lf 1155085)) (node (lf 64324987297813) (lf 954875282128011340) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510223437) (lf 900819985864507432) (lf 6510223437) (lf 6510223437)) (node (lf 69826572574767) (lf 1130511270958104632) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10182981059645083369476) (lf 3342711) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105565532897460) (lf 11543085096) (lf 105565532897460) (lf 105565532897460)) (node (lf 16577618071) (lf 9371900848231422787630) (lf 16577618071) (lf 16577618071)) (node (lf 139104933028021) (lf 138004279427176) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1400995) (lf 15033983072) (lf 1400995) (lf 1400995)) (node (lf 17114325167) (lf 116561655005256) (lf 17114325167) (lf 17114325167)) (node (lf 1843423) (lf 1130480481410842632) (lf 1843423) (lf 1843423)) (node (lf 1121531563521802424) (lf 9127690248) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 10000343173) (lf 3195173) (lf 114360215797796) (lf 10000343173)) (node (lf 3154468879) (lf 954870334929666092) (lf 3154468879) (lf 3154468879)) (node (lf 128106595131529) (lf 7379481342685233922078) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 1130511268542185492) (lf 16577781927) (lf 16577781927))) (node (node (lf 13758603405) (lf 3211609) (lf 130855172161606) (lf 13758603405)) (node (lf 134702591025301) (lf 1135023667417153620) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101206729) (lf 954875276826345512) (lf 15101206729) (lf 15101206729)) (node (lf 1144046262788341934) (lf 1044942876092203076) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 30238650327047) (lf 3441023) (lf 30238650327047) (lf 30238650327047)) (node (lf 1564827) (lf 105564659515436) (lf 1564827) (lf 1564827)) (node (lf 15101272277) (lf 8855392017465150701620) (lf 15101272277) (lf 15101272277)) (node (lf 69827109511223) (lf 1130538762775740532) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1368103) (lf 711654507528044572) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 139652204838996) (lf 46734412161093) (lf 46734412161093)) (node (lf 1013431976714764496) (lf 1044920334828765192) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 139105000128700) (lf 972854492574449676) (lf 139105000128700) (lf 139105000128700)))) (node (node (node (lf 2617368583) (lf 3244337) (lf 107763280150566) (lf 2617368583)) (node (lf 3154485289) (lf 1135014320159031342) (lf 3154485289) (lf 3154485289)) (node (lf 1679437) (lf 9371900839435329765406) (lf 1679437) (lf 1679437)) (node (lf 136905372803303) (lf 1130537656955863062) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10671480967) (lf 3162467) (lf 135254426697816) (lf 10671480967)) (node (lf 65424633258007) (lf 1144052854756982908) (lf 65424633258007) (lf 65424633258007)) (node (lf 46734814781461) (lf 7822203208151649861676) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175186128) (lf 1130531063107223622) (lf 16175186128) (lf 16175186128))) (node (node (lf 1269899) (lf 11543273516) (lf 1269899) (lf 1269899)) (node (lf 8389107765) (lf 131953073193006) (lf 8389107765) (lf 8389107765)) (node (lf 1810643) (lf 8265042170506912530496) (lf 1810643) (lf 1810643)) (node (lf 140204310323383) (lf 7305649318299359805448) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 31338833174565) (lf 1144021518205829148) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412670172896167502018) (lf 8855148809891132719132) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876131) (lf 738675560435449868) (lf 1876131) (lf 1876131)) (node (lf 3187075) (lf 6789140490831622602772) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178765) (lf 90170020102166) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 98959536488483) (lf 3154485291) (lf 3154485291)) (node (lf 48933166964745) (lf 9297969746852769595420) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852564517) (lf 1130538755796418572) (lf 7852564517) (lf 7852564517))) (node (node (lf 1188989886728839174) (lf 3522881) (lf 972878681830260792) (lf 1188989886728839174)) (node (lf 12148170899) (lf 954870336271843392) (lf 12148170899) (lf 12148170899)) (node (lf 7449747531) (lf 1008901980485435432) (lf 7449747531) (lf 7449747531)) (node (lf 68727060930637) (lf 1130522264866586662) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5570207763) (lf 3482023) (lf 5570207763) (lf 5570207763)) (node (lf 66524816023607) (lf 95668115193886) (lf 66524816023607) (lf 66524816023607)) (node (lf 9003002018649834406036) (lf 8855446056262632734764) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 112434676557187077582389300) (lf 13959299099) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1843359) (lf 13422362691) (lf 1843359) (lf 1843359)) (node (lf 4228309023) (lf 136351656640566) (lf 4228309023) (lf 4228309023)) (node (lf 14832803997) (lf 9298239989218691383372) (lf 14832803997) (lf 14832803997)) (node (lf 136905775554793) (lf 107761266884616) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1089541) (lf 3391773) (lf 7231952429390097743908) (lf 1089541)) (node (lf 7315234829) (lf 139648916504616) (lf 7315234829) (lf 7315234829)) (node (lf 110514274869385) (lf 864777994169024542) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927719) (lf 1130531059349127182) (lf 7449927719) (lf 7449927719))) (node (node (lf 42334217674757) (lf 3457357) (lf 127556503011396) (lf 42334217674757)) (node (lf 93091568025198314593222676) (lf 1080976073842098252) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7584096337) (lf 900825483422728232) (lf 7584096337) (lf 7584096337)) (node (lf 8523735087) (lf 138001058201656) (lf 8523735087) (lf 8523735087))) (node (node (lf 99516339626117) (lf 3187075) (lf 99516339626117) (lf 99516339626117)) (node (lf 136352328261812) (lf 12885426216) (lf 136352328261812) (lf 136352328261812)) (node (lf 999917878626533526) (lf 7379517383576880857140) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 139104664461525) (lf 1130538761970434152) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 88255274414894044227608610) (lf 16643981347) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953559225) (lf 138551887888456) (lf 12953559225) (lf 12953559225)) (node (lf 17114587295) (lf 738675560167014408) (lf 17114587295) (lf 17114587295)) (node (lf 2056315) (lf 78074720927756) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11074117765) (lf 3326245) (lf 118758262374436) (lf 11074117765)) (node (lf 7449468943) (lf 1116987276527599660) (lf 7449468943) (lf 7449468943)) (node (lf 128107668906121) (lf 9297942726354516951070) (lf 128107668906121) (lf 128107668906121)) (node (lf 66527500738633) (lf 137998642282516) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 112711552835717) (lf 3359067) (lf 1044949470007853136) (lf 112711552835717)) (node (lf 9002857885867424759972) (lf 1080987068958376032) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728595) (lf 1144026463994478632) (lf 1728595) (lf 1728595)) (node (lf 62129856946257) (lf 1071964473856475204) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12282159251) (lf 10469269532) (lf 12282159251) (lf 12282159251)) (node (lf 2056371) (lf 123156845821996) (lf 2056371) (lf 2056371)) (node (lf 16711950553) (lf 8855446060660679245876) (lf 16711950553) (lf 16711950553)) (node (lf 140204444672243) (lf 16846340214) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 88859811084653856798556166) (lf 878296495806578716) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115943860034904130) (lf 139653010145376) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 876647) (lf 1071941932593037320) (lf 876647) (lf 876647)) (node (lf 2089087) (lf 9396125708) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4765048839) (lf 3309875) (lf 8560262118987189125158) (lf 4765048839)) (node (lf 7583686697) (lf 918841538447507508) (lf 7583686697) (lf 7583686697)) (node (lf 44535388872717) (lf 9372026940224896368670) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789388489) (lf 1130494776941264932) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 96217938911367) (lf 3309923) (lf 16509747308) (lf 96217938911367)) (node (lf 101717107957927) (lf 10469310492) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327403610133) (lf 7379508371979579588652) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986913395) (lf 1130534361642156102) (lf 7986913395) (lf 7986913395))) (node (node (lf 10478020865789331144716) (lf 11677491246) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953559221) (lf 100067638165556) (lf 12953559221) (lf 12953559221)) (node (lf 1827027) (lf 8855355995265201438784) (lf 1827027) (lf 1827027)) (node (lf 2039929) (lf 6789149491433807593480) (lf 2039929) (lf 2039929))) (node (node (lf 2751782921) (lf 878297595452440606) (lf 2751782921) (lf 2751782921)) (node (lf 8412670172895966150788) (lf 774704900767809564) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892515) (lf 1130504670935449612) (lf 1892515) (lf 1892515)) (node (lf 3285391) (lf 7231952420594004721684) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335429) (lf 3162383) (lf 936831193113559062) (lf 1335429)) (node (lf 15772000427) (lf 109962102112296) (lf 15772000427) (lf 15772000427)) (node (lf 44535120437257) (lf 9298023790048298139676) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241445) (lf 738675560569667598) (lf 15638241445) (lf 15638241445))) (node (node (lf 109960357789828) (lf 3227973) (lf 12348915768) (lf 109960357789828)) (node (lf 8929043885775664726162) (lf 1144021520621748288) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7449698319) (lf 900818886352863272) (lf 7449698319) (lf 7449698319)) (node (lf 68726792429613) (lf 137999850242086) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14161191059) (lf 3277173) (lf 14161191059) (lf 14161191059)) (node (lf 66524279119913) (lf 109961766567966) (lf 66524279119913) (lf 66524279119913)) (node (lf 14564352199) (lf 9371765740242601426990) (lf 14564352199) (lf 14564352199)) (node (lf 139104933028083) (lf 1130531064315183192) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1843393) (lf 13690830915) (lf 1843393) (lf 1843393)) (node (lf 8523341855) (lf 112163071557696) (lf 8523341855) (lf 8523341855)) (node (lf 9298167940976408625308) (lf 9298240000213807661152) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 136905775456441) (lf 8560226073697495678984) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 4630585349) (lf 3522845) (lf 828752498637864996) (lf 4630585349)) (node (lf 846771849111306380) (lf 810742501865848876) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107668906183) (lf 1134993975837786142) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040927463) (lf 1130534357884059662) (lf 16040927463) (lf 16040927463))) (node (node (lf 11610988683) (lf 3457359) (lf 135253084520516) (lf 11610988683)) (node (lf 99517816152213) (lf 1144026466477916236) (lf 99517816152213) (lf 99517816152213)) (node (lf 12396716473473078755400) (lf 1144019866924613672) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 140203907735783) (lf 1130538758749208632) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 810733704834072708) (lf 3416479) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 94905178124558540946620442) (lf 15033172008) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1108007568218308758) (lf 9297978767246163886132) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 9298276040563618513108) (lf 138004682096748) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 99517413499013) (lf 16912449571) (lf 99517413499013) (lf 99517413499013)) (node (lf 581699) (lf 131955086458956) (lf 581699) (lf 581699)) (node (lf 193520556818520) (lf 1130504670667014152) (lf 193520556818520) (lf 193520556818520)) (node (lf 2089211) (lf 738667311950757900) (lf 2089211) (lf 2089211)))) (node (node (node (lf 13221798021) (lf 3260711) (lf 130852890460196) (lf 13221798021)) (node (lf 96218744414351) (lf 1144008874291871788) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560262138234951729288) (lf 8855256897381701435422) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129453998121) (lf 1130504671606538262) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 25840603750411) (lf 3539291) (lf 134154378182736) (lf 25840603750411)) (node (lf 9002857885867424645268) (lf 1117024662070427760) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1745107) (lf 1117015860944044072) (lf 1745107) (lf 1745107)) (node (lf 7584211025) (lf 13153894427) (lf 7584211025) (lf 7584211025))) (node (node (lf 12282159239) (lf 10603487262) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150015983770) (lf 139649520484396) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 136903762026697) (lf 7379562420672666271798) (lf 136903762026697) (lf 136903762026697)) (node (lf 17114800375) (lf 78074452492296) (lf 17114800375) (lf 17114800375))) (node (node (lf 127005875364007) (lf 900827138327379996) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115943859833552900) (lf 138555109113976) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876611) (lf 10402988040) (lf 876611) (lf 876611)) (node (lf 14093884496544365527102) (lf 91268994875406) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13355786375) (lf 3424567) (lf 127554489745446) (lf 13355786375)) (node (lf 7583834157) (lf 1116991674574110772) (lf 7583834157) (lf 7583834157)) (node (lf 12248998395249496195084) (lf 783720896249823272) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1117024664621465828) (lf 1130512369127571492) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 14026924173) (lf 3228009) (lf 14026924173) (lf 14026924173)) (node (lf 135801968320663) (lf 100066027552796) (lf 135801968320663) (lf 135801968320663)) (node (lf 12544308434414017740820) (lf 7822284272944942678060) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577880275) (lf 13288562758) (lf 16577880275) (lf 16577880275))) (node (node (lf 8117414155484147122316) (lf 12080144436) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058221) (lf 116560312827956) (lf 12685058221) (lf 12685058221)) (node (lf 1728715) (lf 9371954901322555981888) (lf 1728715) (lf 1728715)) (node (lf 66528440295513) (lf 7969741112153366380552) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 57727112241161) (lf 900806791725080606) (lf 57727112241161) (lf 57727112241161)) (node (lf 13490512007) (lf 1008892084880736284) (lf 13490512007) (lf 13490512007)) (node (lf 1990851) (lf 1130512367516958732) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 7969876226739257507860) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 286725) (lf 3547567) (lf 972858890620960788) (lf 286725)) (node (lf 57728185999397) (lf 1080971123556745246) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933166964805) (lf 7527046286976412385308) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852597349) (lf 1130531059214909452) (lf 7852597349) (lf 7852597349))) (node (node (lf 13355901063) (lf 3391803) (lf 7674728341350577111096) (lf 13355901063)) (node (lf 1369155863667130412) (lf 1080971125167358006) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 121509793800333) (lf 1008900880973791272) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449976939) (lf 16845668388) (lf 7449976939) (lf 7449976939))) (node (node (lf 14026907785) (lf 3195245) (lf 14026907785) (lf 14026907785)) (node (lf 9076653869361651826838) (lf 123155772080156) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311307415701) (lf 8855337969871575646252) (lf 119311307415701) (lf 119311307415701)) (node (lf 68727329415221) (lf 114359612047440) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10551960982613777399822) (lf 13087719478) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16980091037) (lf 139650057355316) (lf 16980091037) (lf 16980091037)) (node (lf 9224371956932425629850) (lf 9150666034429723279432) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 66528305946681) (lf 7305739390291907379208) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 1597575) (lf 3277077) (lf 127553416003606) (lf 1597575)) (node (lf 3020251173) (lf 123156241842216) (lf 3020251173) (lf 3020251173)) (node (lf 48933703852041) (lf 8265060165114212745244) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892455) (lf 882790748645785614) (lf 1892455) (lf 1892455))) (node (node (lf 9597722763) (lf 3211591) (lf 8560226106682844512324) (lf 9597722763)) (node (lf 31339638464533) (lf 1117002671837872200) (lf 31339638464533) (lf 31339638464533)) (node (lf 12322920488879004368910) (lf 1135006070465789992) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 69826572574827) (lf 1130538757541249062) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 29139004465157) (lf 3252619) (lf 29139004465157) (lf 29139004465157)) (node (lf 136901614297269) (lf 136350046027806) (lf 136901614297269) (lf 136901614297269)) (node (lf 16577667223) (lf 8265096203806836424750) (lf 16577667223) (lf 16577667223)) (node (lf 134706483601589) (lf 14496784472) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 417827) (lf 14228676692) (lf 417827) (lf 417827)) (node (lf 12819292319) (lf 138551351017536) (lf 12819292319) (lf 12819292319)) (node (lf 1040479) (lf 108862054031430) (lf 1040479) (lf 1040479)) (node (lf 136904835801273) (lf 1044909887589253128) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 4630683653) (lf 3490079) (lf 107763145932836) (lf 4630683653)) (node (lf 103365704188044) (lf 918828892922937388) (lf 103365704188044) (lf 103365704188044)) (node (lf 114912455598217) (lf 9150359766565317345310) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911047) (lf 747682760227078164) (lf 16040911047) (lf 16040911047))) (node (node (lf 11610988677) (lf 3391829) (lf 1044943972449714246) (lf 11610988677)) (node (lf 134702859493557) (lf 1117009266760155220) (lf 134702859493557) (lf 134702859493557)) (node (lf 15101206733) (lf 1117002666804314152) (lf 15101206733) (lf 15101206733)) (node (lf 1144046262788374758) (lf 936856485035114564) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 954862087519248516) (lf 3359103) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 2056381) (lf 95669054717996) (lf 2056381) (lf 2056381)) (node (lf 66526963769417) (lf 9150485879449511854132) (lf 66526963769417) (lf 66526963769417)) (node (lf 9298276040562678857908) (lf 1130538762373087342) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1026915284114751620) (lf 17046986878) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663171) (lf 131955623329876) (lf 1663171) (lf 1663171)) (node (lf 15101305049) (lf 936833943771676680) (lf 15101305049) (lf 15101305049)) (node (lf 1711436586065756220) (lf 108861046964236) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 2617319431) (lf 3326251) (lf 828753598149492774) (lf 2617319431)) (node (lf 1071952929991475342) (lf 1116999921649516590) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15772262603) (lf 9371810767442782191646) (lf 15772262603) (lf 15772262603)) (node (lf 108807751456828358694338600) (lf 1130531059885998102) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9961448981879698046982) (lf 3490145) (lf 14496399448) (lf 9961448981879698046982)) (node (lf 65424767508519) (lf 1135043456478969976) (lf 65424767508519) (lf 65424767508519)) (node (lf 1744981) (lf 1135043453861691432) (lf 1744981) (lf 1744981)) (node (lf 132507192074449) (lf 1130517868967493702) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1286299) (lf 1597480) (lf 1286299) (lf 1286299)) (node (lf 8389140541) (lf 112161863598126) (lf 8389140541) (lf 8389140541)) (node (lf 778267) (lf 9372026953419035902006) (lf 778267) (lf 778267)) (node (lf 17114783987) (lf 6125057697579801018376) (lf 17114783987) (lf 17114783987))) (node (node (lf 1035927981061849222) (lf 1116999920441557020) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125908377247941) (lf 6420178592157042720796) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 1130484879725854732) (lf 1925349) (lf 1925349)) (node (lf 1148555359906676926) (lf 972855592086077454) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 548871) (lf 3260681) (lf 127553281785876) (lf 548871)) (node (lf 7046766601) (lf 1144021518340046878) (lf 7046766601) (lf 7046766601)) (node (lf 57729796874311) (lf 9150368772665060474908) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693637) (lf 1130534357749841932) (lf 7315693637) (lf 7315693637))) (node (node (lf 1188989884648439812) (lf 3408193) (lf 108863999754296) (lf 1188989884648439812)) (node (lf 3691421747) (lf 900827140743299136) (lf 3691421747) (lf 3691421747)) (node (lf 990906280989769868) (lf 819750793317302312) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 68727060930667) (lf 1130511269750145062) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1204243) (lf 3342701) (lf 1204243) (lf 1204243)) (node (lf 31339772813353) (lf 139648446742556) (lf 31339772813353) (lf 31339772813353)) (node (lf 134704470204565) (lf 9371864818334892130348) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329300533) (lf 1130537660848177232) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12953313437) (lf 13087801408) (lf 12953313437) (lf 12953313437)) (node (lf 4362592287) (lf 116560447045686) (lf 4362592287) (lf 4362592287)) (node (lf 15101304989) (lf 9150539935839179931724) (lf 15101304989) (lf 15101304989)) (node (lf 113643491687329514818043960) (lf 7674728314962298044424) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1335443) (lf 3277079) (lf 8560036937906308562980) (lf 1335443)) (node (lf 59926403964941) (lf 136352529055784) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912455614661) (lf 9150666010240467468316) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274535) (lf 936833944174329870) (lf 7047274535) (lf 7047274535))) (node (node (lf 24740957888523) (lf 3375433) (lf 9002983993249698086980) (lf 24740957888523)) (node (lf 93089501971846011145191444) (lf 954875284275494988) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7583965261) (lf 1008906378532012072) (lf 7583965261) (lf 7583965261)) (node (lf 7584210991) (lf 1130512370469748792) (lf 7584210991) (lf 7584210991))) (node (node (lf 99516339626131) (lf 3424633) (lf 99516339626131) (lf 99516339626131)) (node (lf 1116998273120780468) (lf 11677319208) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16577716423) (lf 8855446057362144362542) (lf 16577716423) (lf 16577716423)) (node (lf 136905641205973) (lf 1071984265065775208) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1466531) (lf 16107462768) (lf 1466531) (lf 1466531)) (node (lf 17114325151) (lf 123158724870216) (lf 17114325151) (lf 17114325151)) (node (lf 17114603743) (lf 1130481580922486792) (lf 17114603743) (lf 17114603743)) (node (lf 9187586568371679461560) (lf 130851011411976) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 11074084997) (lf 3227941) (lf 8560262117887677497380) (lf 11074084997)) (node (lf 7449468971) (lf 1008900885470511148) (lf 7449468971) (lf 7449468971)) (node (lf 128107668971721) (lf 8264925058224903012382) (lf 128107668971721) (lf 128107668971721)) (node (lf 15503777959) (lf 1130512368053829652) (lf 15503777959) (lf 15503777959))) (node (node (lf 13758734477) (lf 3277145) (lf 134153707094086) (lf 13758734477)) (node (lf 103915996881045) (lf 1144030862041055299) (lf 103915996881045) (lf 103915996881045)) (node (lf 16174948553) (lf 1080976068271767592) (lf 16174948553) (lf 16174948553)) (node (lf 1144045712696983726) (lf 1130531062973005892) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1252030384766599174) (lf 3473791) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 2056383) (lf 109962706092076) (lf 2056383) (lf 2056383)) (node (lf 14564368585) (lf 9150539922645040398388) (lf 14564368585) (lf 14564368585)) (node (lf 69826975260727) (lf 16375832692) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 30239724216359) (lf 878288799225069596) (lf 30239724216359) (lf 30239724216359)) (node (lf 46734143692805) (lf 131956428636256) (lf 46734143692805) (lf 46734143692805)) (node (lf 843877) (lf 1130531058946473992) (lf 843877) (lf 843877)) (node (lf 1139548161054572732) (lf 118756651761676) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 4764852231) (lf 3309873) (lf 108862791794726) (lf 4764852231)) (node (lf 4362461229) (lf 1144021519413788718) (lf 4362461229) (lf 4362461229)) (node (lf 59928551710789) (lf 8855446048566051340318) (lf 59928551710789) (lf 59928551710789)) (node (lf 132506789404873) (lf 1130538756467507222) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11745222791) (lf 3195235) (lf 15570141288) (lf 11745222791)) (node (lf 65424633159703) (lf 1144052852273938499) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135158293) (lf 8264925065921484406828) (lf 64327135158293) (lf 64327135158293)) (node (lf 132507124957392) (lf 108862053908550) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1286173) (lf 13087637548) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 136351119769646) (lf 4094009373) (lf 4094009373)) (node (lf 1810635) (lf 8855337980866691924032) (lf 1810635) (lf 1810635)) (node (lf 17114783927) (lf 7969732104954111623176) (lf 17114783927) (lf 17114783927))) (node (node (lf 22542605918217) (lf 774708756708950046) (lf 22542605918217) (lf 22542605918217)) (node (lf 7822338331541218279556) (lf 9150296715071022415900) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925351) (lf 747682759690207244) (lf 1925351) (lf 1925351)) (node (lf 3195139) (lf 738671709997269012) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1106053) (lf 3195149) (lf 101165136543766) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 98966985670696) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259986953) (lf 7084369465202851627036) (lf 57729259986953) (lf 57729259986953)) (node (lf 6778560549) (lf 10403020812) (lf 6778560549) (lf 6778560549))) (node (node (lf 1188989886728839172) (lf 3547567) (lf 9002983986652628320312) (lf 1188989886728839172)) (node (lf 16308936883) (lf 1080971125838446656) (lf 16308936883) (lf 16308936883)) (node (lf 7449747527) (lf 1080959575597105192) (lf 7449747527) (lf 7449747527)) (node (lf 68727060930605) (lf 1044926383417786406) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3422740499) (lf 3178869) (lf 3422740499) (lf 3422740499)) (node (lf 66524279136297) (lf 98966650126366) (lf 66524279136297) (lf 66524279136297)) (node (lf 9002984002601856041108) (lf 9298167914032467279916) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 112434676557187077582258228) (lf 13959913552) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1581213) (lf 13423370312) (lf 1581213) (lf 1581213)) (node (lf 8523341879) (lf 138550679928886) (lf 8523341879) (lf 8523341879)) (node (lf 16980353229) (lf 9150593983432754987092) (lf 16980353229) (lf 16980353229)) (node (lf 136905775554777) (lf 7674737322161552801800) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 872488965) (lf 3440925) (lf 7305739405685070168100) (lf 872488965)) (node (lf 59926403915789) (lf 139651063988264) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311039013063) (lf 900806791724859422) (lf 119311039013063) (lf 119311039013063)) (node (lf 7986798663) (lf 85221681496078) (lf 7986798663) (lf 7986798663))) (node (node (lf 42334217805837) (lf 3490125) (lf 13154222148) (lf 42334217805837)) (node (lf 101716973740197) (lf 1117004870861127756) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750395977) (lf 1008911876090232872) (lf 53331750395977) (lf 53331750395977)) (node (lf 110621361578709332567834670) (lf 1071957876786708536) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 117108525670533) (lf 3219847) (lf 117108525670533) (lf 117108525670533)) (node (lf 516157) (lf 13422362664) (lf 516157) (lf 516157)) (node (lf 1108007568621060246) (lf 7822239241346715402292) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 139104664461493) (lf 15570526312) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 88255274378863047984037892) (lf 16644333688) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115624304824) (lf 139651399532616) (lf 106115624304824) (lf 106115624304824)) (node (lf 1843297) (lf 747682759421771784) (lf 1843297) (lf 1843297)) (node (lf 1024123) (lf 81373255860236) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13221601413) (lf 3162407) (lf 1044925280752042020) (lf 13221601413)) (node (lf 61026049810471) (lf 1116999921515298860) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560262142083443769540) (lf 9371756724247253647390) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 57731139051561) (lf 1130534358286712852) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 112711552966797) (lf 3391835) (lf 127557308317776) (lf 112711552966797)) (node (lf 9002857885867424759956) (lf 1135030259721961539) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7718215763) (lf 1080980466318344232) (lf 7718215763) (lf 7718215763)) (node (lf 7584211053) (lf 1130534361507938372) (lf 7584211053) (lf 7584211053))) (node (node (lf 100615985488007) (lf 10940022812) (lf 100615985488007) (lf 100615985488007)) (node (lf 1400987) (lf 131952938975276) (lf 1400987) (lf 1400987)) (node (lf 16711885001) (lf 9150593965840568942644) (lf 16711885001) (lf 16711885001)) (node (lf 16712130803) (lf 630578721870413832) (lf 16712130803) (lf 16712130803))) (node (node (lf 88859811120682653817520134) (lf 878297595318222876) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926090784102505085681668) (lf 136355548954736) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 942183) (lf 1130534357481406472) (lf 942183) (lf 942183)) (node (lf 14093884496544902529118) (lf 6125057700878335901710) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 9597689991) (lf 3391797) (lf 972868786225610790) (lf 9597689991)) (node (lf 7583834159) (lf 954862087988478004) (lf 7583834159) (lf 7583834159)) (node (lf 59928820162573) (lf 9298275992726942973982) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835899593) (lf 828752501791981604) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 783713206178758790) (lf 3342691) (lf 134156391448686) (lf 783713206178758790)) (node (lf 101717107859607) (lf 94568469331996) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135043605) (lf 9297969755648862617644) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679251) (lf 1130537660177088582) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537312397) (lf 13087653934) (lf 10537312397) (lf 10537312397)) (node (lf 12953559213) (lf 105565196386356) (lf 12953559213) (lf 12953559213)) (node (lf 1827019) (lf 8855392024062220468288) (lf 1827019) (lf 1827019)) (node (lf 66528440393833) (lf 7231871349203642138632) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7046766631) (lf 878300893987373086) (lf 7046766631) (lf 7046766631)) (node (lf 1630279) (lf 783712100156768284) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 882790748511567884) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 7674674278363839266836) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597573) (lf 3211535) (lf 114359276273686) (lf 1597573)) (node (lf 11745452171) (lf 109964249595944) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745221) (lf 8265042150715703230492) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547845) (lf 747682759824424974) (lf 16443547845) (lf 16443547845))) (node (node (lf 1006739467) (lf 3260741) (lf 130854232637496) (lf 1006739467)) (node (lf 1482805) (lf 918844280247222339) (lf 1482805) (lf 1482805)) (node (lf 7449665551) (lf 954862082686615592) (lf 7449665551) (lf 7449665551)) (node (lf 68726792233005) (lf 1071947981182058534) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7748434236364146507923) (lf 3309941) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023593) (lf 112160789856286) (lf 66524816023593) (lf 66524816023593)) (node (lf 16577667283) (lf 8265006131814288850990) (lf 16577667283) (lf 16577667283)) (node (lf 136905641320661) (lf 138003205685336) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 123158188507292) (lf 13691805772) (lf 123158188507292) (lf 123158188507292)) (node (lf 12953575607) (lf 116561118134336) (lf 12953575607) (lf 12953575607)) (node (lf 1826911) (lf 9372026976508780085344) (lf 1826911) (lf 1826911)) (node (lf 136905775325369) (lf 936823496532164616) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1409392645) (lf 3359007) (lf 9002839860469435924516) (lf 1409392645)) (node (lf 103365704237220) (lf 878300894926897196) (lf 103365704237220) (lf 103365704237220)) (node (lf 119310502125705) (lf 1144001175226744862) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577798375) (lf 1130537656418992142) (lf 16577798375) (lf 16577798375))) (node (node (lf 13758472331) (lf 3244369) (lf 8560226107782356140102) (lf 13758472331)) (node (lf 134702322573477) (lf 1144026463994478659) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085556937) (lf 918844280247222312) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192058031) (lf 12349300792) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 954848892909928580) (lf 3441021) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564861) (lf 16107044904) (lf 1564861) (lf 1564861)) (node (lf 1777753) (lf 7379562419573154644020) (lf 1777753) (lf 1777753)) (node (lf 9298276040563618513076) (lf 138005084799084) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 125906229502117) (lf 16912769148) (lf 125906229502117) (lf 125906229502117)) (node (lf 614467) (lf 136353133035596) (lf 614467) (lf 614467)) (node (lf 193520556818512) (lf 882790748243132424) (lf 193520556818512) (lf 193520556818512)) (node (lf 2056435) (lf 90169349013516) (lf 2056435) (lf 2056435)))) (node (node (node (lf 7231862348606289805445) (lf 3309863) (lf 134151425392676) (lf 7231862348606289805445)) (node (lf 131403384971431) (lf 1144021519279570988) (lf 131403384971431) (lf 131403384971431)) (node (lf 8560262142083443769480) (lf 9150404802561591132190) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66527500509225) (lf 882790749182656534) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 2080497675) (lf 3318163) (lf 135253889826896) (lf 2080497675)) (node (lf 1499191) (lf 1135039058432458864) (lf 1499191) (lf 1499191)) (node (lf 16309199059) (lf 1144037459110920232) (lf 16309199059) (lf 16309199059)) (node (lf 62129722695761) (lf 13154607172) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 819742003734659206) (lf 10940039198) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1548349) (lf 98967723868206) (lf 1548349) (lf 1548349)) (node (lf 136904298930377) (lf 8265006136212335362102) (lf 136904298930377) (lf 136904298930377)) (node (lf 140204444672183) (lf 6051198663690790535176) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 127005875298439) (lf 918841536836894748) (lf 127005875298439) (lf 127005875298439)) (node (lf 117111747322053) (lf 139654620758136) (lf 117111747322053) (lf 117111747322053)) (node (lf 942147) (lf 16845438984) (lf 942147) (lf 942147)) (node (lf 115457101795695841518534718) (lf 101164599672846) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 10134610055) (lf 3178809) (lf 11140956198) (lf 10134610055)) (node (lf 7583834153) (lf 1135006073083625524) (lf 7583834153) (lf 7583834153)) (node (lf 12249124497688531386380) (lf 810742494416699432) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1080992019110461640) (lf 1044925283906158628) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1171593) (lf 3260777) (lf 1171593) (lf 1171593)) (node (lf 7010591510958326464662) (lf 105563585773596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12544308436063486509076) (lf 8265006130714777223212) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 9224480056519836713138) (lf 16845946950) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1302559) (lf 13087703092) (lf 1302559) (lf 1302559)) (node (lf 12685058205) (lf 123157382692916) (lf 12685058205) (lf 12685058205)) (node (lf 2056403) (lf 7822338331533634011208) (lf 2056403) (lf 2056403)) (node (lf 66528440295481) (lf 8560036922513145774088) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3825541157) (lf 900827138461597726) (lf 3825541157) (lf 3825541157)) (node (lf 15503777927) (lf 1080949679992406044) (lf 15503777927) (lf 15503777927)) (node (lf 1990819) (lf 936833944040112140) (lf 1990819) (lf 1990819)) (node (lf 3416479) (lf 107762072190996) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 548869) (lf 3178761) (lf 9002983966861419020308) (lf 548869)) (node (lf 57727112224777) (lf 1116999920575774750) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259987013) (lf 9150359765465805717532) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258181) (lf 85221547278348) (lf 7047258181) (lf 7047258181))) (node (node (lf 13356032135) (lf 3522875) (lf 7969876246530466807864) (lf 13356032135)) (node (lf 1369155863667130408) (lf 1144014371850010678) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 990906280989769924) (lf 1080958476085461032) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16040943819) (lf 828753601303609382) (lf 16040943819) (lf 16040943819))) (node (node (lf 1712269) (lf 3244397) (lf 1712269) (lf 1712269)) (node (lf 9076653868811560468630) (lf 131951865233436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704738771093) (lf 7822338316140471222316) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727597867093) (lf 138002668814416) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10671546511) (lf 12885426211) (lf 10671546511) (lf 10671546511)) (node (lf 1564735) (lf 105565330604086) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 9298276015816687157320) (lf 15101305045) (lf 15101305045)) (node (lf 66527500640313) (lf 7674674271766769500168) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1204363) (lf 3293461) (lf 10067214358) (lf 1204363)) (node (lf 3020251149) (lf 131948911853603) (lf 3020251149) (lf 3020251149)) (node (lf 57729796874249) (lf 8265096193911231774748) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 1130511268139532302) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624270987) (lf 3260743) (lf 936856481880997956) (lf 13624270987)) (node (lf 64325255864357) (lf 1135017070347386952) (lf 64325255864357) (lf 64325255864357)) (node (lf 1712209) (lf 1144013269854748712) (lf 1712209) (lf 1712209)) (node (lf 69826572574823) (lf 16845684774) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 46731190509573) (lf 3277175) (lf 46731190509573) (lf 46731190509573)) (node (lf 136902151184567) (lf 138549069316126) (lf 136902151184567) (lf 136902151184567)) (node (lf 16577618119) (lf 8855392014166615818286) (lf 16577618119) (lf 16577618119)) (node (lf 139104933028069) (lf 14496522328) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1351843) (lf 15033172003) (lf 1351843) (lf 1351843)) (node (lf 17114325175) (lf 139650862661696) (lf 17114325175) (lf 17114325175)) (node (lf 778271) (lf 2056219) (lf 778271) (lf 778271)) (node (lf 1121531563521933528) (lf 127552476479496) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 4630814725) (lf 3522847) (lf 7969885242734605287460) (lf 4630814725)) (node (lf 1433647) (lf 918841537910636588) (lf 1433647) (lf 1433647)) (node (lf 128107668906181) (lf 9297933719155262193694) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911015) (lf 1130494775867523092) (lf 16040911015) (lf 16040911015))) (node (node (lf 13758472325) (lf 3424597) (lf 127556637229126) (lf 13758472325)) (node (lf 101716973625493) (lf 1135023665269669972) (lf 101716973625493) (lf 101716973625493)) (node (lf 16174948557) (lf 1135017065582231592) (lf 16174948557) (lf 16174948557)) (node (lf 1080995317913796782) (lf 1130517868833275972) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1237015) (lf 3383707) (lf 1237015) (lf 1237015)) (node (lf 1564851) (lf 98967589650476) (lf 1564851) (lf 1564851)) (node (lf 1549304248486494280) (lf 8855355988668131672116) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 2023543) (lf 15973179502) (lf 2023543) (lf 2023543))) (node (node (lf 1026919682161262724) (lf 17046683715) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1728707) (lf 136353669906516) (lf 1728707) (lf 1728707)) (node (lf 15101305041) (lf 1130517864806744072) (lf 15101305041) (lf 15101305041)) (node (lf 1711436586065690684) (lf 7969930265536739541004) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 4764803079) (lf 3178801) (lf 101166210285606) (lf 4764803079)) (node (lf 1071961176664260750) (lf 1135002774548742190) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 13758980235) (lf 9150485867354883948574) (lf 13758980235) (lf 13758980235)) (node (lf 108807751488355205487591464) (lf 137998776500246) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10671480971) (lf 3514795) (lf 130856380121176) (lf 10671480971)) (node (lf 65424767508503) (lf 1135043453861691459) (lf 65424767508503) (lf 65424767508503)) (node (lf 48933972369429) (lf 1144052852273938472) (lf 48933972369429) (lf 48933972369429)) (node (lf 16175186152) (lf 1130522267014070342) (lf 16175186152) (lf 16175186152))) (node (node (lf 1302683) (lf 11543085091) (lf 1302683) (lf 1302683)) (node (lf 4094074925) (lf 116559910174766) (lf 4094074925) (lf 4094074925)) (node (lf 12765696389844098957338) (lf 7527172407557188288576) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 140204310421687) (lf 6789140484234552836104) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 8486322024707295297670) (lf 1135014318951071772) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111747289221) (lf 7526983236581629083676) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 698140415009931276) (lf 1990885) (lf 1990885)) (node (lf 9408965512754617893054) (lf 118756785979406) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 548875) (lf 3293449) (lf 9932996628) (lf 548875)) (node (lf 57728185999369) (lf 94568939094056) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120453641) (lf 9297942725255005323292) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693605) (lf 1098963530625744908) (lf 7315693605) (lf 7315693605))) (node (node (lf 9740205152082650513412) (lf 3440961) (lf 936849884811231288) (lf 9740205152082650513412)) (node (lf 92487031301390908245950482) (lf 918841539252813888) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 990904631520952460) (lf 900815587817930792) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68726792478797) (lf 1130512369261789222) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1543675923) (lf 3162479) (lf 1543675923) (lf 1543675923)) (node (lf 66524279136309) (lf 10603528222) (lf 66524279136309) (lf 66524279136309)) (node (lf 9003002018649834406084) (lf 8855392013067104190508) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727329169461) (lf 1107999867945271376) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 15100797085) (lf 13422362659) (lf 15100797085) (lf 15100797085)) (node (lf 8523358271) (lf 123157516910646) (lf 8523358271) (lf 8523358271)) (node (lf 14832804045) (lf 8855446073854818779212) (lf 14832804045) (lf 14832804045)) (node (lf 13872496543862660726840) (lf 882780301003620360) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1597587) (lf 3326231) (lf 747687705345048612) (lf 1597587)) (node (lf 3020201997) (lf 138549404860456) (lf 3020201997) (lf 3020201997)) (node (lf 119310502125765) (lf 810734797835272222) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986864231) (lf 1130522263255973902) (lf 7986864231) (lf 7986864231))) (node (node (lf 42333143932939) (lf 3375437) (lf 118760409858116) (lf 42333143932939)) (node (lf 93091568025198314593337380) (lf 1008918477656555596) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510223433) (lf 1080963973643681832) (lf 6510223433) (lf 6510223433)) (node (lf 8523735147) (lf 1130522266074546232) (lf 8523735147) (lf 8523735147))) (node (node (lf 117108525670547) (lf 3449251) (lf 117108525670547) (lf 117108525670547)) (node (lf 136351858475188) (lf 12080021544) (lf 136351858475188) (lf 136351858475188)) (node (lf 16577519767) (lf 9150593962542034059310) (lf 16577519767) (lf 16577519767)) (node (lf 136905641205941) (lf 1130534363923857512) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1351717) (lf 16107044931) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 131954818023496) (lf 1581121) (lf 1581121)) (node (lf 2089183) (lf 1130484879457419272) (lf 2089183) (lf 2089183)) (node (lf 1121531562716496056) (lf 134149546344456) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 13221568645) (lf 3260709) (lf 972867686713983012) (lf 13221568645)) (node (lf 3154436111) (lf 1080958479508570156) (lf 3154436111) (lf 3154436111)) (node (lf 119311039013001) (lf 8855220868584682405918) (lf 119311039013001) (lf 119311039013001)) (node (lf 9076870068535266164902) (lf 1130522263658627092) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95118293049477) (lf 3293529) (lf 972891875969794128) (lf 95118293049477)) (node (lf 134702322458773) (lf 1144030866671910996) (lf 134702322458773) (lf 134702322458773)) (node (lf 16175079633) (lf 1117004865827602472) (lf 16175079633) (lf 16175079633)) (node (lf 1974385) (lf 107762542280772) (lf 1974385) (lf 1974385))) (node (node (lf 100615985488019) (lf 3506559) (lf 100615985488019) (lf 100615985488019)) (node (lf 1466539) (lf 112161729380396) (lf 1466539) (lf 1466539)) (node (lf 16711885013) (lf 9298113875234985246772) (lf 16711885013) (lf 16711885013)) (node (lf 69826975162423) (lf 16846323828) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 88858040197222780681601030) (lf 107212853018652) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 55531042086981) (lf 136354475212896) (lf 55531042086981) (lf 55531042086981)) (node (lf 942181) (lf 85221278842888) (lf 942181) (lf 942181)) (node (lf 139104999932092) (lf 1044912086612508684) (lf 139104999932092) (lf 139104999932092)))) (node (node (node (lf 2617434119) (lf 3326257) (lf 936839989206581286) (lf 2617434119)) (node (lf 7583686701) (lf 900818892459933748) (lf 7583686701) (lf 7583686701)) (node (lf 59928551710733) (lf 9150593953745941037086) (lf 59928551710733) (lf 59928551710733)) (node (lf 136904835915977) (lf 16845553686) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11745353871) (lf 3228003) (lf 135255500439656) (lf 11745353871)) (node (lf 93696104730989123407855654) (lf 1144052856904466556) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327403610181) (lf 8855220876281263800364) (lf 64327403610181) (lf 64327403610181)) (node (lf 16175136976) (lf 138001997725766) (lf 16175136976) (lf 16175136976))) (node (node (lf 1279055281468424212) (lf 11677319203) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 8389107757) (lf 138550143057966) (lf 8389107757) (lf 8389107757)) (node (lf 2056413) (lf 9298059838636526469184) (lf 2056413) (lf 2056413)) (node (lf 16577781943) (lf 738665112927502344) (lf 16577781943) (lf 16577781943))) (node (node (lf 57727112241189) (lf 878296495940796446) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412634141899923931268) (lf 9297870667660967264284) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990887) (lf 1130494775330652172) (lf 1990887) (lf 1990887)) (node (lf 3219847) (lf 90169885884436) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 3244301) (lf 107762206408726) (lf 1138821)) (node (lf 11745468587) (lf 98960543219752) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852101) (lf 9297978754052024352796) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443580645) (lf 16845471756) (lf 16443580645) (lf 16443580645))) (node (node (lf 13490004103) (lf 3178821) (lf 118759604551736) (lf 13490004103)) (node (lf 12282388627) (lf 1135012667535679552) (lf 12282388627) (lf 12282388627)) (node (lf 5436399631) (lf 819754091852234792) (lf 5436399631) (lf 5436399631)) (node (lf 62129722466349) (lf 1130531060959739942) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10134659219) (lf 3195253) (lf 10134659219) (lf 10134659219)) (node (lf 35737953542185) (lf 100066161770526) (lf 35737953542185) (lf 35737953542185)) (node (lf 9003002017000365523092) (lf 9298239971626505338924) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 112434528969722038816768052) (lf 13959651408) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1843357) (lf 13690830883) (lf 1843357) (lf 1843357)) (node (lf 4228243487) (lf 139650191573046) (lf 4228243487) (lf 4228243487)) (node (lf 14832738461) (lf 9298167936022699835476) (lf 14832738461) (lf 14832738461)) (node (lf 136905775554745) (lf 891787500258377736) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 1409359877) (lf 3473693) (lf 7969822192339821985828) (lf 1409359877)) (node (lf 95119232770189) (lf 783720904101576748) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035271) (lf 1080950779504033822) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986798631) (lf 137998239629326) (lf 7986798631) (lf 7986798631))) (node (node (lf 9887797121270128132100) (lf 3359055) (lf 130855037943876) (lf 9887797121270128132100)) (node (lf 101716973740181) (lf 1135019264605519939) (lf 101716973740181) (lf 101716973740181)) (node (lf 62127843418185) (lf 1080969471201902632) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735787) (lf 1130534360702631992) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117110136348821) (lf 3375485) (lf 117110136348821) (lf 117110136348821)) (node (lf 516147) (lf 13690830888) (lf 516147) (lf 516147)) (node (lf 1108004269683425430) (lf 8264961099116549947444) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 139104664330421) (lf 16846225512) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 88255274414891845003001860) (lf 16643981379) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1597507) (lf 116561923440716) (lf 1597507) (lf 1597507)) (node (lf 1585320401457315920) (lf 1130494775062216712) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1040507) (lf 82472767504396) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11074183301) (lf 3211559) (lf 127554355527716) (lf 11074183301)) (node (lf 61026049810447) (lf 1135001675037114412) (lf 61026049810447) (lf 61026049810447)) (node (lf 7969930299079227113608) (lf 7084369466302363254814) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642313) (lf 16845537300) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7527046286980775231620) (lf 3440987) (lf 13959528528) (lf 7527046286980775231620)) (node (lf 9002839869819446395028) (lf 1135030264486920288) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5704933395) (lf 1135023662652096552) (lf 5704933395) (lf 5704933395)) (node (lf 62129856913489) (lf 1130537660042870852) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10671546503) (lf 10469531676) (lf 10671546503) (lf 10671546503)) (node (lf 2056363) (lf 136350985551916) (lf 2056363) (lf 2056363)) (node (lf 123709622493385) (lf 9298167918430513791028) (lf 123709622493385) (lf 123709622493385)) (node (lf 136905775538359) (lf 76974940848136) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 88859811120685952352403462) (lf 878300893853155356) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681079912863791333380) (lf 138554572243056) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843843) (lf 1130537656016338952) (lf 843843) (lf 843843)) (node (lf 14093884496544902529086) (lf 6789140487533087719438) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 10134560903) (lf 3424565) (lf 118758396592166) (lf 10134560903)) (node (lf 4362444841) (lf 954870335466537012) (lf 4362444841) (lf 4362444841)) (node (lf 59928551661581) (lf 9372062969021915398174) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905372803273) (lf 882795697320525860) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9597722761) (lf 3178857) (lf 9597722761) (lf 9597722761)) (node (lf 135802102669479) (lf 95667980976156) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544308436063486623812) (lf 7379562415175108132908) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7986896979) (lf 1130538759688732742) (lf 7986896979) (lf 7986896979))) (node (node (lf 14832345237) (lf 12080021539) (lf 14832345237) (lf 14832345237)) (node (lf 12953559197) (lf 109963242962996) (lf 12953559197) (lf 12953559197)) (node (lf 2056415) (lf 8855446067257749012544) (lf 2056415) (lf 2056415)) (node (lf 66528440393817) (lf 7305658325498614562824) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 31338833174537) (lf 878301993499017246) (lf 31338833174537) (lf 31338833174537)) (node (lf 12027736542807803314182) (lf 810733698323644444) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1925315) (lf 1130511268005314572) (lf 1925315) (lf 1925315)) (node (lf 3318163) (lf 7969822183543728963604) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3244303) (lf 972859990132588566) (lf 1138823)) (node (lf 15772016811) (lf 112155286634531) (lf 15772016811) (lf 15772016811)) (node (lf 48933166948361) (lf 8855337961075482624028) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547813) (lf 1130494775464869902) (lf 16443547813) (lf 16443547813))) (node (node (lf 2885787659) (lf 3293509) (lf 134152767569976) (lf 2885787659)) (node (lf 31339638579221) (lf 918844288233209928) (lf 31339638579221) (lf 31339638579221)) (node (lf 12322920488879407054918) (lf 1008905279020367912) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 110016824881924623630630988) (lf 1130534359494672422) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1220629) (lf 3342709) (lf 1220629) (lf 1220629)) (node (lf 11511308765289750364200) (lf 116558836432926) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 14564352151) (lf 8265042160611307880494) (lf 14564352151) (lf 14564352151)) (node (lf 136905641320629) (lf 1130534362850115672) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 303139) (lf 14227767331) (lf 303139) (lf 303139)) (node (lf 12953575599) (lf 123158187999296) (lf 12953575599) (lf 12953575599)) (node (lf 794719) (lf 9298276029010826690656) (lf 794719) (lf 794719)) (node (lf 136905641238745) (lf 114358336749576) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 2483134469) (lf 3408159) (lf 101166076067876) (lf 2483134469)) (node (lf 95119165653132) (lf 878307491996762156) (lf 95119165653132) (lf 95119165653132)) (node (lf 128106595147913) (lf 6641602572536254922782) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 1130538755930636302) (lf 15638257863) (lf 15638257863))) (node (node (lf 95118293049483) (lf 3162451) (lf 936857581392625734) (lf 95118293049483)) (node (lf 134702322573461) (lf 1144026468625399884) (lf 134702322573461) (lf 134702322573461)) (node (lf 132505178579145) (lf 954873077803057192) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203907735727) (lf 16845832248) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 954862087519248530) (lf 3473789) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1548467) (lf 16643981352) (lf 1548467) (lf 1548467)) (node (lf 53332287332425) (lf 8265006135112823734324) (lf 53332287332425) (lf 53332287332425)) (node (lf 9298276040563618382004) (lf 1269868) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 125906229436549) (lf 16912449603) (lf 125906229436549) (lf 125906229436549)) (node (lf 680003) (lf 138552156323916) (lf 680003) (lf 680003)) (node (lf 193520556769360) (lf 1130511267736879112) (lf 193520556769360) (lf 193520556769360)) (node (lf 2056427) (lf 101164465455116) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1105927) (lf 3326247) (lf 7231952430489609371686) (lf 1105927)) (node (lf 131403384938639) (lf 819750800632234030) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560262142083443753096) (lf 9371765731446508404766) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807751488355205487820872) (lf 1130511268676403222) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 25840603750407) (lf 3375457) (lf 1044953868054364248) (lf 25840603750407)) (node (lf 31339772796951) (lf 1135039055815114819) (lf 31339772796951) (lf 31339772796951)) (node (lf 14295916691) (lf 1117024657037197352) (lf 14295916691) (lf 14295916691)) (node (lf 7584194665) (lf 13154345028) (lf 7584194665) (lf 7584194665))) (node (node (lf 1269787) (lf 10603749406) (lf 1269787) (lf 1269787)) (node (lf 4362575925) (lf 100067235512366) (lf 4362575925) (lf 4362575925)) (node (lf 1117015867454554312) (lf 8855337975369133785142) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 16712130791) (lf 81372987424776) (lf 16712130791) (lf 16712130791))) (node (node (lf 819750800901554310) (lf 954870333855924252) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 125907840344261) (lf 139654889193596) (lf 125907840344261) (lf 125907840344261)) (node (lf 548899) (lf 698136016963354636) (lf 548899) (lf 548899)) (node (lf 1148555360443678942) (lf 107761669537806) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 11208351879) (lf 3211577) (lf 130853024677926) (lf 11208351879)) (node (lf 1369129474180087848) (lf 1144013272338382900) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 114912724082885) (lf 900814488306286632) (lf 114912724082885) (lf 114912724082885)) (node (lf 1117020816129425608) (lf 90170356236324) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14026924169) (lf 3309929) (lf 14026924169) (lf 14026924169)) (node (lf 9076653869361651925158) (lf 109961632350236) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704470319301) (lf 8855301941074556616748) (lf 134704470319301) (lf 134704470319301)) (node (lf 2007157) (lf 1130522267685158992) (lf 2007157) (lf 2007157))) (node (node (lf 10551816850382935736334) (lf 12214255651) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 16980091061) (lf 131953475846196) (lf 16980091061) (lf 16980091061)) (node (lf 1728667) (lf 8855355999663247949896) (lf 1728667) (lf 1728667)) (node (lf 66528440164409) (lf 747672312182259720) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 2751766537) (lf 918821190502998046) (lf 2751766537) (lf 2751766537)) (node (lf 1035937878814244998) (lf 1116978477548240924) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8929278100447367282850) (lf 972862741059141644) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3449251) (lf 108861583835156) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p38317 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4822049c0930002025293ac2f703c949ce1dc803b07b149961e09264a4e320cc41f526f843e0d6a8fed1fd1131050e0bc8142a4db00ec8f2526b834218dc17681d4a4cb01649325269834218e40ea52678c82469a932c44707e1498e12380f4a48f0eec9235261853a0c7a92fc015004a187428183f0a4bb237442e52559152495432f525b8aea121a92cc6030cc9495e2fa86cca4ab237447f5253a3be23da928c25103a547961dc861109de0f622b9c7710d8217fa29cc3c30866479229bc5370ae614e28bcc08722f1493e26d8534a49b1be430e85fea49713c41ec52498c3a140c8f351138782444a91bc2ed246d491e31a83f6a48b488c033924391fe0244920c8dd101d0c1603b809a86070c0c1a38304a47f185c3cf867ea47b185c3d0867ea3ab067c8ea5237834248da91dc1a105ca07e40ea91f50ccd207e0728859124a207a91cc019002a057291bc62d00de075291ac91110590b6e04083fe85af0b6c19f82d6a467058c3db85a107361f648838182a2bf021c8af4cf586ca0d7c1b08cf4a4631d743fb522f862e48a2916c1a700a60702915c30d062e2e1a914cb81063a2dd23a2c11702751cfe3a285e70e7d489e1a2833d0fc9489625e85890921488e31586648a0314042c252218df21cf290fc6f9243b187439e4901911224020dac19f007e08d40da521b822e050290cc13705a9485e08b80a50061485637c874083cf192c0f35213873e45da908c951110f0cec44a888690f724bc43d520f8ee20bec29944dd89ba1bf2906c8a5122f24d448b520b83560864018520985ca0752903c0230bfd48161dd807307ed480e427891b9222246a900c1a90c8e17fa8ffc6cb100d212e047884b23fb24d440451fb91f621ae492886aa3f3198c8fbc1d323eb1b2c47b51f39266219a8f8c8a31266201a8f7c427081a370a8f6c21704c147ae3838c9ca3d313dc49e88c7925e231a8f3c3c10892479602783f08df717fc3de86fb0b09478e31d867a9273067c8a881b88ffb24e43fe88e10b7547861b183b0925b24f43c587ff8ffe24b21ebc3b907ad477e49988a2a3bb0b9465551db833e06d23e1c7b50f8547661dc860708320f5a8ebc817109947561528609008606da8e9c607083a19928e8c31f10aa24cc43e47cd8e6e1f328e7c11702794736230847aa39716cc1d687e4a393163c1ee8488a38f1eec2d7876d0fc547163f082f704d1470e0b1839701c606128e0c677097e1bba8dfc7330e4217fa8dec36f0d3a1f1a8ddc8e511ce22428dcc7b90b221ca43e851b78f760e843f2416f82c216ec279816e8f9f16543e751b58966051635490d8827f04fc00c8144a367069c026861f0592071a3f7c05907d91fb600987ef0fd946c62de87db235f251446f51ad87561f9a8d5c61907d546a630d867ca34f06a417a81e4a34b1b643138666a34718240da4827965a1acc5a147f7874e1f82284c7f7104d13fe27f85090b09468632081e4a33f163c246519d8e621eb28cdc29105fd466602c8140a32f462443f48cd926623da3f9c7f3119a151a3f3c7bb0fcd22064888880a32b0f040d3805b0061464e26d8584904710c4429400b80160004411490f9266243a48ec7f71239464671d8e390b09463e8c488f8a31b188402d83eea317237444f48238256208c2a35189926a212a8c3c30b165d461621b88538c7e460208cc11906b51fee3fd8852815305ac05451559222233241ed155107946061e183fea2f30f0c8c0494da2f220f2421c6a304cd128625088019002210a45dc94d1175460e3dd81e70c8e192c3f351818c9a0ffa8bfc64b03c945f60d481e6a2f7045c0ae48b7916e45e64a388de826b04d40978030a2ef085c13351758b1e14428b9d1570b7945c60d4864d03cd45be2c484bd091145b626d8516a2d7226c40bc925102d45a64a388b6904b24444124907924a241a8a5c6f90e75208e8a58822a2cf162c8b2c37f22c71ee43e75161926a22628afc64d03c9457600680010c1a1a841eb8907124a226a8adc83311c1200640088baa2b3237c2de5157a21e23828aac947126d454e1bc83b4a2a3227c46e8850a29f1654247514d86ea44c28a5c9351195452643b892f10691f863dd87e0a28f226449a88f88f8b1c241b587c4a28b21dc497893ca287085c13146838bc61dc2340c6810bc61a0a8a0c5ef0bea1b1289fc5e30bca1b1289ec803128144ee0559130a273190c3b8511f86da447a89bc945126d44d63db85a50d521f52894c369225144ce0d581ad06b544c610b8240a25f21544998896a25b1ee41c187d0a2571ed43e251298f6a1c243e242f187120bc2893d117076121864468833927620ca3f5c7eb10c2085243ac93b10e944961e283c70b09448e08f86ff0a2544861e18645010a0ffa88fc6950f8d4476148911a98470d941b18c22a237085c1bd835aa23305840b75117a21e223288ac31916ed0bc614682f0a22718741f8489390921b2e49988548d931b242f686ca900b201444948eb8fd623ac2f0494d92262532888c4db0a25443e49d8938a2131edc884510d9116442e4a3883ca213169c0b186a907361f6c0c29107929e21164738844928b251c4a2510581560902881c37b047920e64a289471115200e4018838a20312cc87fc59f0b7943f60b0836302dd43ee0b185a3071a060a87cc465090d43de34583550b09) (ReplayFast.packedGroup 6 0x4bd645f8830a5e7161c28852f18c0e1b8c33188f70d96483a977c175027d4bb62c48486a5d7181c3c381d4a5d304c408e52e78c0a1e0c33251cd80824732972c61107b14b8e28283f0a5c3093c0e952df9102004a96ec33d060d4b6e027861907dd4b5603c809aa57b1b2c0e7503980f6026a816d02d207207d48144d7d89ea35f2958c58f0cd314442bd84888ccf22f444d45cd8cd2173433352a5813a1fb2950c8f70cbd4a4e2869112a3071df48c152818b660622926c467015139ee73c8e7b0b09492e23983d6a48b1e7c28b523ba28e47e2917d1f90c0e011447c916107b1483e035824f0c5a074a8fcc6070cc547de92e9268a3a3089c14f833aa39b11cc8ec51c58f621be43d751bd8c0a1e0c33440b9817200c2816c20b03e240b2823c64703c5410682090470806410a820c41708164102412c825002515ce3218572a347192c90751838c5a48ea88fc415248943de1d391c4928f18b48fc48a38c06228a49dc62d23ed24d631692bc9267111c950492f80ca4742493c1a9230524963df90f692270f0496a491188224ac247ac065254923ce36a928091e30f0492648ef80e64a4a473c3af245d23960cf91a291bb1ed48de47cd8f721f3246dc4ab239905fe0b1817e830b058c0c241b3833e06ca0dcc19f037106de0cf81b682e305840b8417382c205ca1e9c3b907a50f561dc83d487b70ee41ed42f186160bc20c1c163030506060b1818083af06840eb41cf8342073a0e9c1a103a507460d081d08faf1edc3eb47dd8f6e1f723ecc7b70fb11f563db87d491b31ed488f47c58f6a1f123e3c7b50f8d1f6e3db87da912b10749254847912a211a41dc895107522164738884916b239c472488991ce22d23f8c8890fe11fe644487f890df2224437481191122042432c8dd10c91fd646e87f4919f237446748a991ba22a240cc8dd103122ce48988b290ef24bc43b4873927621ca19dc93b067522c649d88b0917f251c45f4879928e21e246bc911124d08564928214917b249445e4863926a218a40ac935102921c649988708fd324cc3f445e191ea178246ac8f30bc1234e47885e0918723bc2f0456791b6159a460c8d70acd22fe4698566910b23642b3487391aa159a26cc8c309b121c645f84d890cb230426c433b910a0cea147c873051d218e438828e842b218c10a47f190ca0852009c7f100251fa63f480128feb1fd400947f98ff2004a934c07324d1489e209927c85b70f0c16d44dd8f7a13720dac60f036947562d692268f9f1ee43e751c38b4e470a102c20523a91fbe1e087eea3570f048d551a98c8246a208ec16902391bf63de86fc844306ac11047df8f761f7a3f1c7bb0fc51f963dd87e483c706a40f141e183520782234c3c508d105ee0b2817a8393069c0e441c7834e071a0e1c1a7038507160d381c483bf06a40ef43ed87820fb21f9c3c107e51a2e3df868a8f971ee43e547c98f721f2214dc1ad053507060d381c08313059c0c447d18f721f4296cc37122550fbe1e083ee87d70f041f5517f810645fa933c08324cd4b5e1d391c6a3971eec8e55171810e45c28c6c3c1231944b62ca912ca5ab120c1f752bf869e0d2417f52bb8d9e1b1240dc0e51036225a122c41d257d075631681a12576075211fc23f06820912969c7630f594b46368865ea59f19248c052cd809e10cc04d52cb80f64602925c045249547e60fa91f8a59301ec466c64523010fde31583f7119a488a88ec3a322394b1e14e8140a54f01e493a485f9112217a451c20b254d0fde1dd88a307ed47de0fa81a1234a09448fb51f98342094436c91f8a58b47d433152c3809e112418252c18b5e46b295fc04523a6451c92552bd83f21df404a92bba3ea19928bfc1a905f645fa95cc2f70f3a0cc295bc1a905ee192c0f05275835249d2462c93b1189492e1dc860724954ad601d80908a170eec1fb45018a1614021ecc3b907b14ace0d081d483cf020c0d482fb03cd4ac6302878124454ab60d492aca55f00dc0485251834249428afc1a905ee457a956c2f522bd4aae30386270db2198a93ac64b24e9240640889010cc54aa64808810a54f1b7c33151b1a3fe022a293c52d0a4d203e0458233101e0a0c46e886c9257163c28948ed8b4246c2417c53f178d004631786850ea2248c4958935111223b441785e100220532952c2a90ef24742482c93512094a8e30884f50e2d47460fb82e523a20252950c04f0135206e499881aa50308cc306847725014a7e42a8282a53b091c14151f3834247ca94dc04b0135499630c9264a53308cc23b80b6a4cb14149324883928e220c19d482d905a2444406529786f60b6294ac4f519394a4e171926887ff0f0c1ff5291878618fc1ffc43f07fd4a3e0d4915ea4f71d4493d885ea3431d8c18145198352468228ac5150ad614621f8c3c107e14a362bd85750a614a2e33d85ff043e1ae4133528988ee08cc5a751f383a60a1c42ad1f310a94a1e30b867ea50b0d041305283808a13c408783d9029a225c414c93310510ade16182b706b502560d08094a5031a14350527f821e053292ed25d1151226644c893510120242242c48509021612293c5270b091d4e3a985fea4fb019c923527b911224aa48ec93511da17820f2c1a903c9227e48e889e924324cc49052798c7e10c493bc6190cfd009e01380d6a413068403280958c6e)) (q (ReplayFast.packedGroup 6 0x3a64703816b02ce0f041e18ecf1dda010431c8073291239fc117861503d2476c42486cb25c2074c9318e34a91f05a40b581a90062523c79f5493845e2842a47c5710b060f04247948f0ae2160c1e0848f0462291c70a83c1292311dc76e548f8bd20f04a478233148e11dc0e28e76a91f07146f54a398c564db251bc16902d628e451b8030a91b08c46f5548b835205a40b5948d041a36a4026948aa91b05ac0b486270352521ca45c031291317a40e2548782d605a48ca8df5009a36a42109485a6de198a3e6c59106fe1f323f9c7f3248d070e16481c2a90702d40b854818d7a46029e1c4ab016a05c49e1847ca8ff16c43b181590a6951f643d888ea8f71efca3cc6870b0951de0d581a904c151d609c87310a2951ce25f83e108bd51c60a88157006151be25f859509b615341ee945d0a1e43e48df546d8b421edc0b08872a8d7136c2a68510a8d30874133546787820f1424354658e461cd42ff54638b424f248d785baa8c317bc2f18740a7930e549e4545fa2b616f2a2ec66d07f21152068c0d102f5516e2bd85750a6951660c290a5929a16ea7cdd0a51f36102485e54578806106c7c254118f6a5042a2ac3850fa150be2cc942ea05f3dbc82a81fb205d514e1d594518eb609a62d787e284cb09a41a48264a89f4fb446e544d8d7e5122a08d4110f8d512e2d6944987561f920f0c64b03c1511e271811ca88b0de48b1544380fe077aa20c6ab287f0e6c2d487daa87b16bc8db543b86ce06c418d82b2a7e7047c9f952118f6e1d2c14692110fb150e611282aca86f24b496c484381b2210aa1ac75d0fc550ce4a293caa86315042db53c98b424f22a17c38522c550b64a293f8a8571c3c8a254298d7e48c223ec46108f9509e39587d0a84b0e3c3ec53f98b4a4fe2a11c94327a950861b5870f2255507e1c19400a82f0314a0b541d842e0eac133541b8b4e0e6c9fc54198d561f6aa0bc0bb0061505614882d4a82715d42465411910a2502a07c5a927955036289940b8af61232a04c69308c21f1c444c88908f1501e2308478a80b0a348a2540383960bba8a2c36b228a44aaa00c58b22c54ffe32381e0a7fb25143ed53fb83b203b413048c9907623229fcc6a90fb54fde26d8532a7eb1504385878aa7e71bfc16a53f188c2128a9f7c07f00614fb64a088b50b6d4fae0668240a7d320042514c4b87320e6c62553e787361f649f2d107030922ee45d849ea7c71acc3ed5145a28a0ac29f0c94927bf443c3e253dd869e08f29edc4db0a1d4f661a4823c82e702ac0b953d78e0e44aa9eac70725b14f4e89b912aa7a322144a753cf918e13da9e6c39f04cd4f2e1ca93c98e961f629e3c28d11054f160778266a78722cc41b4889911225029e0c61f03854efe38390e2a77b141c39f53bb80ae07029dcc1470e8e0c029dbc61b03854ed603284130c7247c604891f10a154ece30a9346a763186c9d7c04d03894eb60fe9346a32f4d741539196a757018404553a9823600c29d3c63903a54e964259346a7474dbc2e6531b80fe4c6a9d0c6e30cc54e7e1d685b30fc54e762d687e2a737020446653998dca19f2972c4f525c94e5e20a8b34a72b18842208912a08f01fc8235393853a06da995c037083e4caa9c8c05303894dd63109374a71707fc30982ab27154d9e02b9366a58f1854963414380a2050a9c7c62100b64c8a8d3c083234d4e3602b82cd03820e043a2538b836e4d8e9b18850a713015c30f82cf038d4e1e2558bcca70b01541f652e3885e4b8a9c1c609268d4e06310805b07e54dfe4358282a6fb18ac20a80390c124db29bdc5f50bca1d02998c6090c4e1b649989346a6f300d4030808ea6ef045c1638140a6eb016c1f85373806a189c36b936ca6e310b4489536f91fe4904049536da486198a949c44125254dae30c844312254da602c929292270154489534f8c324d3a928c63324a14d9e30d9365858e071a411c08710454d76153935ca6c749040455361810a214a9afc61507ad10de31f8436a6bb184c0db524b8c2a492a9adc4650d154d661488300a32f465c18f53578c7e10c491e5355811e47fc0e953538f4a11343404437886e0b6a9a8c63f0f4a10ec33f534f88620fba9a6c64d03c54d2e371840d0cc54d263f48813016d4d1e01f822f23b54d16229804d06094d0e03782e325654d0630f81c6a31f011c20381b7231e488a99fc29107460c028fdc28323f6173299ec5690a694cee2f19180a673013404d533786f644c299ac0cd09154c96026807926494cce30d81c4a663462447c8662a65f22843fd81b6a65b01cc31c9250a65713c41ec5329a32e0c82993c06b049e18b48f953258c82186c991c1e503c6071c88e81c4a64318840e352918c420712453c07b25211fce3f988a6a63f01ec42952c7808e0f640db84e5258d4bc631692f0a63b18b40fd81d2892301940fd92ae8917122c2b68490a637097c323917ca08f097c823523ba476473298cc0710a15227637991e50ea2235c44e531791be16ea98ac39d07694c4e2dd887311c14c4614882d0a61f192c0f148fd8cbe1d4446b88fca61b087c2ff530ba28e1732984d1470cbd4c1e0f888eea60b1cc4287516b8c1a02740208233016e45ac1eb53038b6a0672980d13f23c54bfe23891d8a5fb0e9c1ad52fb8b161f2292ac6030dba495297cc6030dba197a97bc8390fb5) (q (ReplayFast.packedGroup 6 0x243440c918b10de0f6c1eb80a1080246046d24db99d9611dc68581010dd1290e5218ecb0c1a23cc23b84091a1b242c8c583d6948718c41dd82330d0a19046868e751d52186c30688f308ee17fc4818a430de223aa686d26724ea34326d4c5ff1b47070c37e4d0d8af20fd42bf853a99d3006c00e83510afe016c73e8e750c82186493a85ff0dfa48f49ab84431cf212548254c7b901e0d541a58a3704c615c42bc85830afe24944f6801b003a0d0c120835118f634346d183c919d208040fe8dcb1b72190430c92750bfe1bf491e93570886370424a8dc49b4734346d482331b460d0c1aa824113da0d2c51b826718f61b54019858302be05942b88167091e36f430688f308ee242c4868c05188620648c5886f07b6028606c8247016e0a14050838d06c6169c0c2883f106621cc27591189a1b0d541a58a3701fa099a63dc5830ae2382c6e98233009e3872407c355146e091c4f683430482203c0198c7b0daa34346d4804f009a37d4a468deb0c1a0a0c8ed8db3a31221a2686c6d504660a0c4348905231223cc0da8ce999d2016c0278db299d336f40268e7698f7160c2b88e0b1ba608cc027848f1c723b4a407c355069628dc1318267048e27b4019880f291a31ec30791db109a21ac14186d51e8d203e1aa834b146e098c13389ed068609042c181690ae205ac8ca848f00ae05ac0b49195048e00cc6748d0d0daa378c4078df50812381a6f1c6d502d605a48ca808f1012202c8b0886b050608cc6fa8de30c1a4cac97283d71bfe383c6fe948b1c061904226923e9a1b382c76982331c7133a60b58169232a002467480931012202c8b0881510d6343470592991da5343603180670daa343414182331bea378c6fc860d2656148c6ff4d0d8daa1a146f38e5d046611dc8ae4ce980ce10047038d0d19d23bc2703c40119d237e2686c6d504660a0c434890511e63b04674c64d05b531ee01985830af215c42bf948d1d021b5470d828310da4904049808b0802019c73f4a37946e33a46868e4106860d5412089ed1c0e523463d4e998b46516273fc2db1cf5386e312864d0c8239e473e80670c0610549b64c7b82d6059c63d825301ea386a720cdb31b6a08340f186411cf934366748a371a1a36d40ff820103c619046e54d0d9a1a0d0c1aa824113da28dc703948d0daa06d4426886b1c6a05ac0b380f51c813436674834306aa09044f68a371c0e52346f58da903fe34326f6c06524a1377e031927e9a1b0d0c1aa824102d6059ca4c8c7a99d30d0c1aa824113da28dc703948d19d237ac686820103d2380c6e78dec9a1b183c02786d50d0a00cc8ed884d120e21ac3508dfd01fe38d46ef4ce98ae2160c4f6804f091e0d0c1aa8241146e381c36a8685291a33a4686860f036a2134483886b11e61a846fe8e3501fe389271ac253050534360278e391ced33a60278e351cee11dc67482511a1a39c271ac04f040207a45a784771d96373c7454e07a91a160c2b88e0b1d0238d46e9804f091e3b4c23b8c81040207a47034e359c1600cc0ff81b5109a214440b8e349c7311dc6404e35a48238d408093ab1c7138d670585830ae2123478484750b0615e42b8857f02d6059c6748c43016e036c07a91909c3b123c7698477169d28de1a183550482160c0b4857102d646542478a371da64a247054e079d3a3cb46e7c64103c528de2b8858302d605a48ca848f13da0134019834306aa090436a8dcf1bea36a43068a371bda078c31286411c060834a434a3783e628da6e7c16b02ce08cc6e7847719d2343407a8e1c9a1b33a42bc834b03c6192c3f386b31a19373e11986d51b7a373c74581e30c9a19047608ecb00ce1054301820d26e631fc64384cd1d89373e12881f318f529162908300946f05ac0b382510c6601940e9885d248203d49d58dde93db0d0c1aa82411c6a27b41a18355048205a41a5816b1dda52345228a3704ce098c0d48031078252541e08e071cfe3b3c2398f0501fe524c0ff8dce946f52340b4816b146e522479c82511d3206a401885f103c5522651b816b02ce03d40b4816b1c3a06a401883c12911526612980f51bbd5236a4c948d1c0d3bb64f6834306aa09042c18169069615c40b5848f078200c40d48263292e387451b94991dda381aa4cc22f046639fa70ece1d04a6093c74e4e1d8b0615e42b8857f1c3a09448c8549782d6059c07a4eed9bda377c6f5824f046228da71ac16902d63bb24f6ce3506860d54120816902d627b411882331dda37aaa47c16b02ce03d412393549ddb07140d385e9006127b61a183550482523c71a8eed0ae2160c24789ed148a52560808dfca4c70e341d84a4582d205ac5228a47006137f66fe847508e237d26fecdfd08ee3b124f6c35502d20d2c0b5816704c228dca44803113da498c522548982ce291c4f7926381c6389423b8dde9ddb0d0c1aa8241291e05a40b583c1232a00c47768a0f24c6112c6dad48903d207fc6da54899ce207cc6d95263a4c608040fa8e70a4c739f40f48e949ddb0d0c1aa824102d605a41e080310bd6523c2c1857107de12349318eed0be617ac10081e927323a52931c16b02d24654738810102d605a41e08031232a0d2ca3b8e1b049e28da776c16b02d20f0450780309c6b0d0c1aa8241291e05a40b58e071d3238d401881a71cfe08bc0f48a0e9c6b0d0c1aa8241291e) (ReplayFast.packedGroup 6 0x16a49034f3986fe3ce2972c37102e14b8e023935ea5b701cc9d341c38c3e070a936c41f24d94b4602292e4a527016494952c780b24b8a907c1f5241d4b160389246a523016c94852a38b32515294fc44b25b54a2e1cd910b128a4a2a94cd41b235e4402945c5a9240e060c3a381470a694a2625c85bca5030ec44309482a4ff16a449b910b128a061492ec253287d481e1cd87d8a3e30dc4419910f22324fcc96c51db8b5a0e9c3f151d78b12130c2e551a98b52442c4a2818305ce1f628cac5a10b75464635f91ca9bff38046ff8584904b027401e8824a2e7168c3db85bd11da237c351910b242603640c2516b8b7645768d787d8a21b11842b34f47a37616f279cc72b0f9502961318267014a4fba796c37b27ba0b4a784c36527ad3c161d586bf0fc11d4e3ac87529e030eb42d991cb0fc61aec3a94ef1875a4a0235ac03b0c5647c20bcc6850d69050e01c8609223d009e0288179004e050a776c06526393ba6303926d0f024c22771d16123124b1a769c60325a13b3e225931e9d9701e44994ec58c823b06263867c9d6b18f43cc867e9d5307e49754ea1a63249749a14e9d80f2192c9c74e958c8a1b12748c6290eea1992745c2ab036d3a1e00a91809d0713d41558c9c9d03497c8c04e7fa58a074a73ec75b0d8939ee17181d49cf301f407a4e458c2a391273bc615008e39da722c0471c8939de97282ab265d39d6023861523b5397601292069c8b0f5c8a891da9c8303e40044e3980ca251a718c60707ad38b68b987c6913f227c9514e2982060022712c6430d8d38863bf87f29c3b07cc12782e3275647fc0e744418c3a1102449c89323b5386e30a80471097212c8ed4e15841e024a707c5a90309382e33383d69c0f180c0fd866286970d2c3f24e0386e21f1a6fed1c31bf344341d84df5810e4d326f8d2750a6937ae128929f24a1379e0f88de385c63232412c8250255376e11986df0505374e23b80a09b971d6c2984dc58db22a8a6e0c0470c2a4ecc8a883d69b7b290c9bf884c9b7308bc8254da98c8246a433d87a508ad369601a808c9b47018c087808d100e20a40a64d07811e47fc9284c4380ca46c492844418882310a674c7a10cf532268eb80b699032904546827b154531ee31d86c49887140c1f54c0580e6251a521c201270528e602c8744946f019c28549ed841a024a492c6290ef61992480c06710df080c048486d83ee02422fac4470f4a19fa1a8c93907ad00260048f3e82bf018c04540a1813a02da004c34306aa09044f680091bb638542c18571009e123c084804f046637f45a740099c2a02844f6803306860d54120800902be0d4403385f5103238c4a4b824704be3a540f9863903a6523c42b840923123b2c0da805b1cf9206603386df0c06083420a8a388beb019c019857f0bea3b2c02d8e7d03fe4d8c0da45f58812203a2bfc6df0c06083420a862b12024de21a8c03306a208cc77486df041a15fc40488690506091ca4b93ab1c5115fe301858302d215e42b8857f02d645848c481b51cf64654760847708420f5a1a8c5830ae219148c08401085a123c1a881010be90d46119880f06a23b2c12386df041a0a0c9bc924110d917d61198e251c6211dc36f84cd1a150d46030880f1d960d44106824f263a47fc9bc435183c63a2a0afc009046627b4019815f08ea37f4780805b0dbe08348259383109a214443592410506091ca4b93ab1c59057e0af85830ae212340048089014227b4019834306aa09040b5816702160d447808ee3041a4e6c20080f504be3a44032862d291d0d4611985f482bf160c2b8848d001208cc4f6834306aa09040af83510beb1b843778d0a86a3019c1fa808902d205ac78086df041a4df420a904b1a06465422c415f80ce11d46fe8f0100b61b7c106937d2095002605089ed0066057c30781ff268e214492088190bea07fc307934710a249044268817046600cc43784010116002403080b708ea0d42437c1ff0c1e4d1c4289241109a205c11993a526f2002405b84751bfa38b47718431273520660af89ed230a07fc307934710a249040198ef90beb019c04543519c5a4e6c771415f82be3a0c11980a113da0d0c1aa82410b0605a42b8857f02d6465402b861b091e0d442fa81c30fa2145c40c81f31d163914750847709ea341a40ccc81191237f434986e5190d17d61198e871d5207cc71c4351846608241a8415f84660d0c1aa82410b0605a42b8816b02be08247419195091e0d46a488c8082bf028431d89ed003600741a18355048205a41a5816b208e078c0f28351232a186c9db815f0bea1ae494591a9064a10047108ea9101f11dc8b54351a08e02242bc857f1cea499c93a810b0dca4d4c29a415fa08e18ec00e816906860d440b5919500ae186c9db920102be388475482d508ee1c7c8b584010cfd057e1a8857f24ea368a050c9ed003600741a183550482160c2bc834b0ae20d442bf8925146e098c4078c7b03fe0834104881901423a04796815f1d6920661a8857f1bd6380c6f8815f8c36190493a8da8814315c42c189ed0af215fc4928355069628dc131880f18f607fc106820919d2123c36a82670066006c00e8343048208cc5218db9014211dc6fe84371d81028632085790afe028473b8ea91d82186c956927526a214d2050c23302ce310c0b28c050daa057c30688f31216)))) (q (q (ReplayFast.packedGroup 6 0x4e48ba55958b1e123c2bd8516ab27013c245557daafa0134168559188024b8aac7d3b9111556365e78bc30a862eb2a5ad4b5173d53cea798b9e9b1f1a746c7558b892e3f72060c21d01824932ac4c61b0c2e0b5aac3c6a301b20992ac2c54d09b6560e1ee9174ab0304cc0df82d6a9cb53943ed557f835606a4131539186fa506409b9390a7cb50fc1cd85a927c955f61689569038955ee89f81c4aaf30a44397871f26f149be3df926eaaa30e7caa8557789b615342c783dd0a1d548e4a295230f6e0e4c0b1910b128a383c17580d911060844133415582aa053c0185575aae2020c13055738b1e5562175c3950b52481c1758182aa2f545c4185433926e1694a1954938f7a524aab8c26704c2191c0f2542786fe509a8c9c58f232503462cb837d01a11a0e37c86830e7555be2718584a9f30a441d294f8a9f70e94a7d4aaf955e2ac401855678e62164cab35391aad24e44168556d84421232ab5c9370f8d4ee62d4839b221625149dc5435874e50d2ab4c2d10c3e0b529c5c2912715559e09b9558aacb08b419d556386de4f5aab0c94f0fb9557e2ca87d0aabb2514903555b82b2546212ac391128a21e412a8882aab3153c88855578b620622aaad11725b1554e1b9952eaaa30dcc1da554f8b1e121aaa6c5b102b20622aa5c6490ee155260a3876d26b1551e401894eaa8b1aec3f055438d6e4d6aaa0c57d0ade1442a9fc5b32249545631d9514aa7b21841d8553b8cda1ba2a9cc90711f554de03a807904c154d61a782bd047952bea578b9ea7b34f641da54838f720deca41823d0ae20b243e85533873e0ed2a98c5f10bee1b12a97c3a1076954b600e802f027954ae1bd95298e6a1f2aa93c6410cf55496104820d03e6418a7bac1f11ee9548e351943eaa430dc488c551f89c21d5438f94aca9bb0e6c2d494dd287d54767d382011ee150b61ca942c9f2b101c7ca54ff873653faa8dcf8103ea3e9aa8cc29105f9545e2d293fca9eb0dc4a7a55078156541aa6ac37129a9545631e87e6a9d353a47c055139d7e3cdc1078ddcaa2319ec8f1863d0fc1543e08f82d0aa1b18f43b8542386e2446441d9422aa170aec1ad5509a0ce3e041019030aa0f200c97254ff842e09848a180d90d4653fc7074f2d837a3cb2a82d3ff03c21f82a81c26704c2191ca80c07903c953fe883943ea9470eaca5154fd89de4222a7dc76329f3056418054198b265062a7bc4750f8d4a8647592a083bf07848b881df010614daa74cf7103de3e9aa66c291299a44743de94e8a9eb446496c949d823e5272a06c58f281953ce5c783111675079e2d983ad03cd53c61b2912aa9df1db43f354afa95e2f3aa76c72b254553ae0a381828acb15943ec47d78e8e481a12ac2550fad53a6148911d07461efc9bc54e78d8646b2a51c6c30d82528a780d1cb0d6e3c0298dc6570f21079e0f3931b28a94f8e2d293e2a9cb4edc4a854e3a2f214daa70d28f0a6d537e1fd8536a9bb441c0c153b9a40e4ee40c154db835a529aa6cc21707561afc782949b0c96450aa63c38f298d210ea1f88431c1d535e23b9084a9ab1f1c89e92e4a9a715a4a0954d1868e0b42a67c7bf04360d6aa66c37b037a1cbc16954cb8d461ba2a64c347067a0b52a63c9371286527e8d493b686730354a4f42558672095417754c582d20a4c88d54c186e2530488c40f38cea1cbc3d640f181e603c2a61d071203a0b8c84840d182660342a60d13d25b152fe25f86e8a97b144ca5dc6ff225552e60968133006152de39d82d6a96b2f3c1898b8ea9670f7424554b18dfe48661be9218a95f0c7459d4c4d87160e3462641e783ce249c03f8ef0a6374c6c493808303114c361a7834106aa4c32078c0f1006152b614a86fc913f227c96854ab85a60b54569c05703892b465688ad30bfd342634a8d08a9531d6c96054a7852600c2a52c72f0f51528e1bd911b22660a542ff54a18b1e0f749c1850ea93f165c0bd549d8dfe0b629f3c76b27cd526e131949704cd0886232846704414c36899930d06b531661c6838918b152660299332a92f01fc0f254958cee1bb2a49c29506b54dce9b982d8a9230d6c899948f843617faa41c37b290552360de823ea91701e40ef548987ba121aa43c1bb047d520e11e82b5856a0d6aa2ac5b3075a1f9aa0cc13702f54fce1bd859701aa05ec163823ea7df1b0c2ff53e78ece17fa9eec21b26b54f0e1c49126a76f20141d853aba5b2047c37f8514a74f0e340c253a587020354120538f8d824d6a9c5c3a506b54e0e2bd8486a6ff1a4c3e3537da5220714026845ea6f317fc3b081db05fd4dce1a78242a6db0aec12153638e0624723b0c7570ec217fa9afc37b037a4d5e10b823ca6a71ae435e85fea69b010c9c548ed8f6e23b235ac4070d693ba62148ee89d8b11447624ea18c723a82621c1f3188538760328e1c9c0f18b4703534b86da4f0a436c06510d924062098900a31f18548c7532783ea4c9a998c62b269548ee20c923aa5e310649784ea9883a3aa2997c39928313b4e3138ed29d2318147484e8b8c263a2a674c64119d14cae255847c82bf00dc0af45f58c3217d298ec5a927cd12462148490a6130804998524b807e492a970c06b25c121961df886490e30efc43844d9877e1362147c1a5051d218e0d288628fe3068c3f847eb83461faa10ac1a304294bae1b69482a40f) (q (ReplayFast.packedGroup 6 0xe448052f183ea4bc2680c3631a011c9e1c18726a71f087c9c753e387324f8a745c0431d1533a630b8ce886ab0d541a18240ad0f00e48254da3806e368a1fbc07307ed45ce1cd9172814b55fc052541186ca504244ec77711394a0e1dc9282ad0b2e6429f8b9caa7b0d8ca9e4f2d8c2e3cb29fec39913e549fe1c5927ea75316849fe85baa60b1cc4ad29475260a4ea428a4d1b871e0e2c1c48d1aad072ce4b40c53f166920be2a2882eacff0b4c9b482d0acfb0dbc895567b86da05c2b3cc5a10b4630f2b3bd4c711b934061b68d00aa7b54f40b856578c32595a82fc9df13ce1c1c4f24f759eea417c0f98f829eeb08247ba513da27a2372b3ac83325ca02ac1bd8241069e47c2b39d1f125ca0d3c88251e1871a4782b38c2531c1d59be47085bca09b41342de566d8c9a17fab35cbdd0a8a2ed2b34c53f096a2edab33d17f0a61188e3978622a6e74dcc1f64623837a188ab32c57b0ada144ab31c36d22315986b15894ea2bb45742de53fda7fa237ab2fc5a1284959761a3833d05a5596e08d813c9ef307a40ff8f78aca7069cb29565988b20f041ef85feac6f0e3c476530f80fe4c3a680c3711a0150661be94188527137c1494295852a58da9c5c16727154a061b69280a3e709448f9565780aa0fc2b2ac36302e1594e0d5823caca34dd4245564f80aa1232b26c1470a6d4c3ea21930f26b1592e0ff8f86ac93185c30d82d2a3e718cc8f955358c320fc2603c36306c2301a9b9c05b26e554961bd9534a2d70dfca3287d09f1316848b54f73aa4a3e240fa820b1ee53e26a928f7d03e23e22b23c595090d59162cb8486ac871e0c88f564187de006c2ff52e9818e00c2149c29325d158fe1a783412af958f602783eeac770b2428b5639858e145ab1bc72509b958d69488511059e143ab19c37b05a952461bd9490a9af0cf43f3508fa9ae423a97ec83325d542961a3833d05b1317602582d898af315c62e8c39062630c2681c4771a0541ce1b283b098130d8c1b08365181141364a68182a057168c85281828583150458142b585820ad27d0c7bb05224bf27bdcb31167e0c4c5994f6d9f423db40f782071ef53db67b681fb20553e868268fa103da41cab18cb350a8a2cfa9b9c37b00aa01649b9562f869e0d0416c562da612412aa8cc07d00fe5462a53d133294e0d6ab15c8b50b7958a62f785e30e75589e5928541163d58967848365224d588e2a08b38ac43168c1c6961f8b7a25340c24c5d863a0c4462e561d9bf2061262bcc3318c60c5462b561b973a15045d1561984ee09b459654598b460e34a2c4843916a16fa396c9452216085c1d188428e3b1c7439655d78b22575aa1cc161025250e4ade5617810614ca916d291245a122ab0ac5712889584e2c891bf0fa1584641992e5015608fa8a4c70b2291583e997913726fd583689b87c685631bfc1584d9786b60bcc1304d578c3e1cf26a4cd491b2e355a6a4c7091a91582e30f8742ac130eb4a2855118c365442b03c5af0fc91c9e39387caa89316bca244be982c2058c5f4433987020ce243dc36910f558161ba8d14ac0716c492756018746571a689ccd90362344a6a4c7071a914f069e087caabff0de468a51b986f246e22b2c057047509564a287b70aca0952af5c3650f8d495e2388d7e855b21d415646fb8c921bea6cdcd91107d358e1c9839b1ac53646109836706751f0e1b587c29b1f17bc92b42b1823e0ac268ac39d2bd534266848d911a2a1a5c6cd4d099b1e1a4c6844d8f9b1e344aaf3c3830f9d0bbe14683892b7251f417755df87060d6aae2d5af107d45261b491492b79029e0538468a78f1d6caf34d978e16365a6bcc391278d3586028813a9abb569c3e54d3f873e0dd4ae24d379aba34fcaef8d369abb3574aef8d609abb35e41878d5c855b047c15655fd851a0abaa72c38f29c957eeaf787daabf3442c4a28842abef0d7caf144fd879613f2ae9d11925b2047cae955f586d64dfaaf9d5bd227a5082af7c3712bdd57c6a9c86a0abdf25244a895edab5e4edaaf5c327076945260949148abd318b495955e78a9e493aaf2c93710620da488c82a325b1578e1c795e186320ec243dc74b10f5577e18583131aa9358618c8d60a80708b444152118b2a577243dc395061e0a340b185a9240e4c74908894b01b2084443d940304c1577639387c8a9df0e9ca7755db9292481aaecc63f0bfd575e39487c8aa9b0e94aa655d582522f0aae9c6ff2ab156be1b895aea87320c441a888310ee50e2ae8c1d904c1573e14b835aab9b08f402995cb8c36071aae4c71d09b9571e885894527720d3c42155c5842e44ec4a4883f1085570e30d823ea96712fca5955c1ab0615ec8e45433a86644a2adfd119207e0aac96c55bd86d204a488c542b825250aaaddc88d2b730e241d8513b906644ea421c39b108556de49b87c4a27744ec97253e1a7c2503aadac39527f156ce4199118a643016c99055b1906a21dc15655af9066443c88c95ad85524b62ad5c6170e7956a61088882a2934524158472d8e5a17faad3c241047a4d060299340ab4b0f1c1e0850eaabb014c02882d08e33557444547158e32173c38a55a3871e4fe29f7c6c127dd568600a813cab3f0dfc3e8559d85aa015c16948418ffe2102acdd523106146a61ca91a9106156662d4839b0305565e1cd91a89c1f0e6c707517587ce) (ReplayFast.packedGroup 6 0x428c297928f20d64d0c80b43cda40606da1a8c3511f56107c85a43518ee60d44209841f2112428c85c90450a5e00e480b919705ba0b8c947906a86a31a543498f711f5e3e4c2778e75008e454208dc0270c32186c3cd863d0f320f3408d96b12d02107c2028f710ec607aca848f99010e079208dc799023635041e6411b879a186430d811b03fa411208dc11b183e306434a8693079a009c30c861b0cea18043cd87930c7a1e6420b840512721d8ca8096b5210240c4297807b020a10dc46683511f7a3f64809806f20b6010417182590c660f6c89781d69833186c3cd863d20fa01e4353c76303c90f36643802682371a9c08d83cd17492a2e33a931e9513011c0dc4351a08a417427790528237009c60f83cd0c32186c3cd87930f323ce4aeb872724221f242c5827d04f233c467d8cfd19f214fc1e590ad210e0a9c8214027983e0f3430d86750f26046c1a88d6f196650bc79c95d70e4e1f2c9088c191a7a35a467b8d67025206c405a86971fda009c7dd43518236307c30c86750f261e643538cc72bae1c9c9088cbf18fe0d4465e46a784fa307a1a8c6972d49046e60f83cd0c3219c430d86750c021e6c3c9863d0f32357c08d87630d4e326c1a883111a651a9e3b187990c7a1e4c3cd86750c3619c430c83cd183e357c08d86a719560c2c844909b207e1a4c34a8e448d4f307c3cc863d0f261e6c33a861b0ce218641e68d5f04fa046e69e811b0eba179430086a71ae244fc354905b054e43d2353cd7115162a24844909f213640fc38286930d1a4b8c44b88eb0d4e1b1484e411b996634f46ad830d212e427c84d903f19fe1a4c34a82ab1ad2359c67b8ff92d5e163c287848f023603546b04d5f97320a7430083511abe1d8c5c44d5f86222cd21a8d089213640fc3498695008e0d426a9ccff212d350630d92569a1f430c297928f20420b8c83b4c1f8ce22cf433883cd183e2e841888763172134261888b3c983f321c3c9879b0c321e6433a8671079a425c6b68c1f1b0233fea7e909e990f1e6c33a86190f32343a60fc7990c3233fca3a87930f36186c16b81370cea19c41e68c871a12425c844836505ae047c6a08c1f1aa656e443095209aa71d8c6af4d41880a107c84690391f1533fe3388b7f0cea19c467f8bae9a271684b30942499ff19c41e68ba10f321e6c33a861919fe0c5c687d0970c7a32dc8444cff8ce22cf265bc405083e3e2c965908c990f50bc79c95d70e4e1f2c90887c90b16321c6bb8d731a8233fc6b68cb71aea0f2c0d8853f2085321e6438cc3183e350c6c08d051afe0c5c09481b1016a3fac0138fb8990f343c5fe8ca119aa321c6668cd90a7e04a405a83cb1ff6009c7e04d0f9a1e0c5c6a98d4b27b25a8a687d0371a1e4ca4689853f1a95343e81e903309de09dc6875037a10e40dc9ec81b11a1e0f2c68553d99a960f2c6a34d139a26354a994c1b11a2614fc6874d098ce22f5a641c5870a1d0f363c9879b0c3619c41e68c8327b25a64684827916b13426b4c8bd699070f34338861b0cea1e6c3cc8c831a1213940cd96a92651495e0fe90529a135aac64183cd0c3219c430d86750f361e4c3cc965d178a4f64b4c93db24ae066c68452578a2a047cb5796812d725ac4b5d84a72a9e105c92b56b1ad623e4ab5dc5bd11c220cca908195160d5ae62d181911645597664186190ce2186c33a879b0f261e645e285150096026c010804b032a597409d56af8af615b428756a5ad4a43c2b2ec3732cba0ed2b54cbc5179a14fc5d74c83879a186430d879b2d5e320cb548fab02125ade081848aa103011c0f596b721022144277969da3160f6a641c7992d5e1e4c33a861b0c32320cb4e56b7837207ac1539080ad6b5a6c83681eb211945762d0915c99071a54b538c83169a2d4c29f93db16a15ace2c7850ead6341141019088ad5f186c3cd96ab0d2a1a4c9ec8b4e9273412c85490db2d5a011c277893907b55ab682590db054e4242b55c3cd0c361e6cb55507da13641640f5907cad57426c0fe9058ad534164101909aad3f1d8c947569d879a186c3cd879926515a0684b905304063e8a994d05303fa425a1e6c6190ce2186c3cd87930f325a7c99483ccab430084ad05329ad56320e262969c879b1e643c9879b0cea186c33886192d3e5aac1d786010ee60f3499496a90d2a5ab4b408773075e5aa434a8c8327b30dd49ec4c83a7b6320ab56cc852d4f033411f532988d642bc87496af215e1c3c84b9053075e011c99481b6879b1e643c9879b0cea186c33886192d3e5aac1d786010ee6330c66c96ad215e5ac466a83cd20a643a484b870f2d4d5ac66618cd92d5a42bc23584e52d5f414c8749097008e4d748a8d15107b55ab629f93db19a95aae59e8b370d260ebc3b996a9a1e2426c82c90b5054e011cb53d32926b95a9687284ef21695a8e29f90ae8e2b480c38a56a1a2b616e2b4fc7932d322d02b4ec58924b6172a9edc58f27b55a6e824840520895a661bc87caa223161c2a59110ad2f16dc8ab92d8ad2b02ac2455271aa4249c40c156938b420d941c785bd11be23844748945221e2014a12912b07621d1c37f83090f595a461b291951f122384474910f100a5a3ea788779076124b649694f0ad1b0de43e755e186be5782b45c0e327d15a261b491189b9f01fc6e74f6d9eda287235ac0670d69050e10381429203))) (q (ReplayFast.packedGroup 6 0x543cc83ff101a46044144003804e18f4200867d0f32000c0e784310dca1dcc3c983210d4e1e6c4068829086e208cb4f852f04ca213c85b906b202e3dd412982e30ec63232427c41f007641dc70e90209053428c20f90c290473f9c20f8fde901b009c31e867d0dca0c847cc84371f5a3d6c129852f1ec645e43b18f8104ca379a218c4311f263e8c20b8f9e886310c4212841f215110c6857841b21a1073e3b987990c7a1e4c013832100061a9c200867d101a3e8c86188230a5e41dc8108431094e0b8c03281f70dd64e6c7f3824f1c3a073c01c885b20a6220493095ca901b100401387730f3218f43c9832100061a9c40684250863009c1f7863d0cfa0c843cd87930ee6131c31e867d218210c4375852f104608249cd901d298641c418f8fe300c621f412792bc901b3e64411802707e20fbc2c78f81064207c42978f6305c601bc013863d0cfa1b3c7d586f127361b947ad8cf7049e073c42c886b0506088c11894991ee11bc626386ea8d4f100433e86cf07fe0f041f883ef09ca11ac353840b08263ebc7cf936b0dca3d5c7d58fad0466182c34286a11212243448d87fb275a3dc40d395cb038a0a741bd871704821bc4a4746a79f46103c26390d087ff0ffc7d18409215d0ffe20284131f25000e3cc800307fe042408d428180e6094492888550501046e08d90af0806434208dc3f50816046a296d69b20a51206065848a87ff040c00180270c7a100433e87930f320ffc85190c3219a3f14308841709de010408d86e52192432c47984772d3a242a1ffc63d08024b2a001c0270c7a100433e83c107e20fbc0018103090240e41ff4481898e163c013863d091a1bac11f8465034e14b21ffc793219a009c31e867d07de131c1f8832127620ffc0fe82a70c263f1401f858f09ca1dcc9ae884f12361c5c378809b1cba119424643ff9d9e4122001c1030f3218f40138321080219f41f780031f9a0ffc353879921a2100401383ef07e2163c1e0863d0cfa12342ba846523ae1202353cf251e5207c40fe9077264a414a240c0270c7a1202296c7532b964cdc3664481895e28943aa85fe87ff1b3c76286e521ca41dc87381f1046601cc6f540038802102c182879b0c7a0ffc00182dd2a02530a001c7930f36009c218901d21b63c5478c83210ee6000c0fe904b1d3a07c4838400380e23c5478c831f10fe21f48c486cb105223bc0a6907100064c949ae904a88630a740e396ac87ff009c1f7863d1d810c86013879b0c7a1e6484b832107fe100433e843107de12047c58ecf211a102c2639090890318f4200867d084a104c848908d26e21b944118fbf213a419c01a8c428863425c00a804f1f1610942099091230a42321ffc79b06420ffc7c58ecf211a009c225929f009e18f433e809b00ea3f74263849721210ffe3cd83ff202a018c2408fbf006a02343cc879b212e0ffc80a8431211a0c843c9909f004e1dcc403880d23be455438993190a8e419c3188c87213a110c49c909089031e6c218908d06424dac848958b0f3610c4846863d0902419c03f86a689031c4c455881103e6024a218c79b06421e4c1ff9015086232dc9a7846b00c6009c240909126e210dc7df909b1fba00d404e808d10122054280c233016d12063c9879b004e0c842188cb7269e129c67883f11d7a3afc67c84810a5a140267cc321004e10c43c9879b196e0fc49a7858f19ef009c31e848d10a611943aa8e5c99e332dcab983f0996f427c02c805b05ae3fe481f82ab16ed321e27284f307e201647fc43ff8f360ffc297908c87ff1e6c8bf906706421e6c1ff8c1f900e30668ef871287ff019c1ff909126d63efc228c03508a10ffe03384971fba03e46d28fbe86431e6c8448799212e1e4c84f83ff1f1649b4450881100760c845459067011a018c8bf901495170194228c1f3011d0ffe190879b0f26427c84486110f32425c67f863d08a242440818fbf08e60f4c44b91df1516423403d83fe9517125484e871320ce24e6823958a8e2718e4902445186421e6c3c9909f21121844013863d08a219f4372909b213a1c4c38ac477008234344794713820a3efa190c79b21121e6484b863d080232da08dd0a9080a4302013c11b0c32186c3cd8793004e21fc8c483212136416485a893921e10c8631e87930f36180430d8619183e046c013887f231219c42f28c19208a422485c82a7046206ca013c713004e18645458321216a1014864432195161c4c1a8811b004e307c30c861b0c021e6c3c9863d0ee65a6c1908405008e4234866935d0e2a13bc42886932d390c86851908921720a9c11881b310921b2c190831f04ea0b7496d950120d530662ea8e7d0daa416a545c63d06a219d4965471386a22a2c389879921851c4e3cc861b0c32009c1a890af0e26213440b90e520a6100c023823121a2041407f8fcd1ba63f9a389c7990f261e6c30d8619023642bc389904f2126438c49cc04726b91c4e82985d5846239d21a8c6190f320d44857879906a23e8c3cc879b004e0d4484b811b0c361e4c01d84090ee6414c874919705ba343a1a8c11b004e307c30c861b0c021e6c3c9877306a217543898faf1ee23e2c38ac04709de0a9c38a935c8e271e4c3cd86010c36186460f802702360d447c985d58826107c82290b921121dcc01c82a7036e465c424884f05ba1b2c48d87130baa) (q (ReplayFast.packedGroup 6 0x19142bb856f0b020d6437d8dd91b920d341a985231b620c1c1768c8d9baa36dc1ab834d04c607d464650818db207d40358deaa0fb40e420e84210802416630f85e30c0e0ee416d933b00be0214043807b1b6236dc6e48dd11bae36b43168f4b1baa1a1412c90590a42376282cc1a10de60bb42f0885f03ad40e681e90391b9a1004821c07b267140f60d3861b1ca940e620f840106ae0d3478d85211e66148c7329039251e3a5c1768f4b1e5e098c0f98c8d84a2323281cc521069a0d4c81bd179060d2916522928ea043018c74a50159de63ab47758ef70db21df49d14e5f8dba198c47c88ff22c249048098e4b02be397a809c03b25fd40263df87bd078659b270aceb31c2a3cf27fdceab1d9a3b5c70ac7831c2a173234fc90526c61a7a7fcc68f000a2472687d2591a1d385647f92411c2931f663e91471f713fb602b93769d4b10847fc8e931aae3a8c2908ea51d2223e447f916124823ee42728fec9ff30f0c21087bf0b020d642bb856f034e3fe475286fb0c3e3a6c75186df24da1e049854ff98842181c01d87bd0f7218a43bd8925048a23e47239161058e3ee48f284e52c163a8a7f6c03b25a2391c02b82c70282045c72c8063011d374e2bb83c1034e18842b787bf0b020d6437d8ea5084e3fb47498d571ba63a8c7238e9111fe49040af85231cb13fb62138d410c8a3a7c2bb83c1034e18842b787bf0b020d6437d8ea50ef64dbc8d24feb8f7a1eecaa54fd9880e4b427abc7bd0f723d5a7e0cd410c420f040d38d711e153eee76b87811d913ee6303842124e53c2e785842727413c2e3df858106b215dc2b78ee51e1a1bec3228f111e161dd47bac6d90cc13c1e1ab83451e0d355e3de87b905921e8c6ab4f5b8cc64aa45454f578592355a683ce3b01f63832319ce9700ca3cbc928885d248211447028053115218cc0d383c10c424dc4775849d263238cc7328d0700fa00d401b8e05242e39427a5c7bf06ae0d343dd8645273609843664f07a72a0902683ce9700ca341c7974ecf8446350403286451e5e3cac762c6d51bd53a763de87bb0ee20b7474e4ec197120c4c5cc4e9da3ee1c4a72ac7bf0f7a0f0caec48f58f7e16041ac85770ade3b6476183c30df5226644c927290db350431083c10f7e16041ac85770ade069c37d864510da3d1436890f290db350432283c910da3cec74f860300ca24d4200842926ea3a746e985031caa23d47a1486d8c421b4436b8e9b1e0e48249b8842d10ba38249ba9241006a21b478e8dd30a06394c47a8f3c90db10a44364ebd8f721dcc3ba8d611d72140cb144ea180ca24d274ecee71d923c7c3228d409d2b108495a4e6d80ca0f0c3df87bd034e35042ff86010c3e3a547508e6d0a423a72736ce6d1e961e0c73d4e9d8c5a01943de85770f7615f429a87710ee639ec3328e5f1cd6398c74e88f89d433a547998ecd1e6200ec048852110123c6c74ed16124d93a5674a8f331d9a107c2908f1a9d2b10a42108ed90a423b2273fc6030da2198273ecf1b082a372273acefd1c8b3b842048ddc9c17382c6e48ee708123b22705ce0b1b7e104c7614e0b880a107c6e14de78a0e1cea6e9c621258d369675f877d1ea536063bd87871d7535d66ba840d08323b0a6bacee5080e3b1a489c913048135ce0848f189ae3180c3028f3c9adf0a0c433886b0d9623ec96d86610c0a3a8a6b3c7bf0f76359a6afc7bf06ae0d343dd86431abe1b326b4cead00e63a226b3c6450d9935863be877b1d5d357e07e82609ab7190c3664d418f7e1ef40d383c10c4217fa69ec60b09de11c41e94d33848e1b32687d1a51e7534363df87bb1a1a3a24755862d255647e475b86cf1d2934361e187bf0b021ef41ac85770ade069c68686fb0bfe18943228d0f1daa3b643be91a49a1f181c95586650efa3d12686c61f1a1a18b474d8ea30dbe46f2686c8a325ce3cf267fc62b0c5a3a3a67ec6cb241e3a7c24e8e8e99f73bac76684091b9933e630386051dad33de238860d1c1612ea678c1f500e624e265bc06b03ea093c49c4c9d865254ca643c4b90d2638b263ec607080e488a621c4ef0c221c5a512c62d0cc924e63168e7e923716a41cc91c30d662114ab0490da32a46ecadc4909871e5a42479c5412329220635588ec90ff0dbc34a8e2c90fb1eeca5148598b46587a42ac88d1122213e419910f116a212e0b792d890530c4cadc4823807618341ec480d846207fc425452d85924d020f5c1eb1d4110c61bd911b299e1b1a1ffc07725350b5e1ff88291f31073e0818fc880b71b6c6f540038802009c3c9863d0f3219f4001801d002a006c0e78059009e016cb4f81e303ca20343b086e5043e4d6c34596652355016e3cc83210006073c02c804f0f261e6c02d82d700aa00cc00a80270c7a100433e843710461b9411f84310a5a213c7d78fab054e08c463e484f909e104c03390e9269a4022427d06d1886432a411c2d7101a0fd43b18b2f16625ab468784251f5e0a9c7b8480d901a208c861840f21a1208e2098425218120367d18f9f08163e62296cf7120a6104c8244437aa1207dc0f58f70839f000c00a863d08021e640e791810237046c86090a3082e430a0e7c003039e0124200804d047e1e4c3cd804b05ae1e6428a8015064210c429681fd086e1a9e15282a7202110de64e8c7d04625a92218c63d2301073e31e84010006) (ReplayFast.packedGroup 6 0x1dd427a865f11ee477c51b8dae9d9328a4367893519e2355c31a83bb07fa15bc2be8e5920fa145c5d54e598c0e0ff42f191a70e22375c79e8ea324e6451c70347118c0e1bcc3ba865f11f2458448b8fb907b20f4c3888ff91ba124d62bb87470afa0fd429d477d913e2b3c1fe877d1e363abc266820b1e3635843a387af19891df65148ee1113e2b3c76486070d9e18d41fe8ebf0efa24d432f88f723be4b1472c95129d933afc1fe86350d9e47e447b91df258a181c49a88ff24823b2424e81011c8539666788e589d930ff47a48e6f1d4e33c48238ddd1e224ad272ccad91cb1398e17f81f723b924d603989349c9f013476486070c6a0ff42b7857d2366143c79087750cbe23e447b916123be3f649628e4f26ee398a788c06700e201b47178dad1c3233c6026844f0609227e44f8acf07fa1efc3dd8f371e923b843038f410dbe1b2436282470c8e33c47534aa383f63a9a44fca290db22b3c44f85e314523ca41fe8f112126355c5518d8519be113ca8950938c6a2b3c1fe8eff19f2361466f865f089e23e484995129e232b3c44f85e3145218d43a383fd0ee63c4467c87a90cbe23e4849d16120fa421e7a78ee11fb2395a83ec05726c93c463b98acf14523ca431a83fd2712355c7708e570c0e011432f88f922c20f5c7a084771c2e0414a89911f1bb937163b987751d9e3c826ccceb3041e374256cc04d089e4b52514cacf1e6d227e56787bf0f7a069c7ab8ad90bfe227c5148f3695471d1c6d24a299aae2b3c1fe8d99089e371244fc1a70f7a1efc2ff801d038e3974567889f14520ff436c8aa3089e3772514cacf1dfe3c4436c8a2915b607ec1928f7583ca3a9a788cacf01123666a8986d91451227e77f801d038e0a741fe8ecd1e621bcc44f8e51058e3c446e68d991e553c46227809a9b33022436a951314512b6656c86d5159e1b647954ad995b212740808e3695b31a145678f570c3e3bfc300863507760ff456c8555175d2b663dc8d8515b236842a68d991e6e3d3c38192a09dff3cdc3ba8f4e9ceb15dc7884acf9cea113426684c11dfe19bc79481a70f7a1efc30d85ff005639742b7801d2b964c143dd86c51eae3dd483e8acf158613bc7704acf8d522b3a83ec7b91daa3cec2778aad15861a4c5654f759ea61e4c7a74f5787ea15dc2be87470a613bfe73a844d0c36133433d863d1dfd3c462be85309e0f07cc74e4eff8afa15dc1fa85309dcf07dc9044ecf8f7a1ee49c495410e752b3e3dc87bb157e2bbc56786931da23c7427884ef1ca64e2479e4e7d9db243cc23b8e129ceb245473e861b12320ff43df83570f7a0d340d38ecf143a17fc32082631cea3a9a767cecf0c823b960f98ea69d9f186c1fe87bf0f7a069c4ca85fe9cfb186c48c8f489ceb0944647491582123772329c357068a24521fec4010ca60ff48c68e7c923318ec9cc43fd8ca60ff4200891926ea39d26e3c7a50abd35d62c0856f090d246632983fd1cea35d448c80570c36071432983fd06ae0d149328dc71c17120c1204dc79b8e370c77284251dcd35d648c861b080235d4340867f0c76382c767936b0dd5371e77f8dc70816372277fc40f08263bfa767c6531cfb0ff473a4e0b8b0215bc67d9291091d35d648c865307fa15bc2be8d75264249147054d75868a15bc1a9857d0e62144c3d282d499f70d5c1a282409233246432983fd19f637347758413081e39f475e8f0292330ff432989191aea370c20884071b923af46df4d7587fa194c48c8421082a10a47618ebd1dcd24668f78dc7082a3b9248ac1050481194e48a807507fa042401287bf0f7a069c7678d750ca63b947158eeb0c3617fc31d84991de5194e48a83fd02123b3c6ba865300ee009420087bf0f7a15dc2be81a71232186c2ff85e31d6a14ea767c4011d8f4a448c68357068a4faa71dc4951c753af6783929092333b342018f02922b100499c46538ca6245477384031dfd245620b84051dc9194e7618ec708163b221fec40107fa410c83e41c186ae0d1412081c087fb0ff481e86531d9a195681e81a70c42402474b929103e63b3a007c915123223ac40b800f016d194e1fe8401084e10a43298ebd041a195275ec7731eea4a446a08f110efa1dd475e8f571e1a3c1c7904f118aee0f0c0d3856f0f7e16041ac86210df64a447918f071e213dd67648d710a423b626b8c7730efa1dd47558f571dad19561e187bf0b020d642bb856f034e3b849488621264235048c693750446402437d829d0c4a191423584e50caa35c478f8f450a063d0c3798717122a1b2c91b85231cd135c66a086251eea46342359291044623e447b89050d9635c4733c6850da21a826b8c5770786069c2b787bf0b020d6431086fb21e63c7491b85231ccd195674d8e9f0d0a1b44af88e7e8ca70ff41e184010f7e16041ac85770ade069c30086550c06194c80486fb1d363b841a6835326424dd46b882c90e62140c17f8eaf1e4632c61728cb0a0fb40f46e6907d0c06374283ec1a707fa36fc31090091b6e35043228dd50aee0f0c2b787bf0b020d6437d8dd9080240f46e6907d2072371a83ec40126ea13946a0862526420a7421186d71b92140c6eb87750de61c5c48b88f903ea198281cd2910c420d5c1a2891287fb0f0c3df87bd034e41f42ff83fd207210840d3907d2012100420e93391b6e1ef43df83c30bfe))))) (q (q (q (ReplayFast.packedGroup 6 0x3d041fe86030e2a287c3289513255623e447b88ff22c21b2c9208179112a36ac01d90211c6237a4411824704a237d46f748238076189c1fe81a71dda37bc947900922fe148c16e861f1cfa380444e8e1082f30ff43289513255623dc48788f922c23c6450f86271e821b443518357069a15bc2be8823245e31f46d7938915b205e456784350a1d2b663738cd4912b0ff43289513255623dc48788f922c23c6450f86271e821b441ab834d15b231f40bc8acf086a372444a84ef1b5e4e246eb4c7d848e09446fa8db695b30ff495588ff24823c6450f86a3007603ea567c6a30d6645e41318c8e81f70d5c1a680fb1516023c13380611bea387a50fc3ff1df924568fe8a8a91df07cc032935491d745e47a5477d83ea08340848db68d6b355c56c43ff922a0ffc3df87bd034e1d3435a861b0c7617fc00e933306ae0d1412084971c86411c77280f71bb91ad677086b508e23cac3a68ee10d6a11cc47583ff092e287a35acf370d6a35d43be874d07fe0fd41fe8357068a1eec51088eb01560904477804d2af523be47784590dba35fa510c7bf06ae0d343dd86c50d92191c1304a1f8c560ff471b88990c8e08341058dad1c464a9c8d991a71c7e38f470c877524aa4b12475c3ff208e23ac50f820d01ee36da50fc1f507fd23ae0fa8dee913338cc0fa8e1e8e9b12547a443ff9dc21ad46ba83bb07fa1efc3de87b90f76069c1ff80451e8218343a6861b122a11c465e8cd11442287c66983d70bfe225c312866f0c7618f43368ccf199a1b4c3468f450e9223aa3a6cf4107fe011408f86b51aea0ff42b787b90afa1d3430f8517113218ac5678f0d09ea335c6658693245d2b3e97f914718f922667818f3108e213d4665474d9e8218341ff80450d6a35d41dd83fd0f7e1ef43dc87bb034e1df444c8f0308e233445108a1f19a60f5c666868d0bfe225c36986250d963cbc47592010c863a5c799874d24d122663be8f410d6a35d448a84710dba33323bec6b50ddd0ffe35a8d7507fa15bc2be8e5727121df4287891507fe11cc56743ff922a395c9c4857d0ade1df428784e50d6a35d41fe88991bc20ffc23883d322c223e479b8c7d8c561b748fc43ffa71222646f087bf0f760ffc83e82c70bc64eec79582230dc64cc447d886b092a3cec94e86cc87ff4e2479e88991bc2139463e83ff0ab6155c7598f2b0f06333c2558cda98fb3acc6e88f2b0f0631f26f0c6070c223cc244cc4e5271237846f988990c223cf26f9c3fd08a62cd244cc3fd1ba2019c01d88989bc30ff42388acf8a9a32f23bec77d122b1ad478c477d9cae1df42388473159e245267cc4951e752b3e02b93330c361efc3de81a71c12125479d863b0bfe00bc064813c922b11cc23883fd122a33e465f83cf07a20ffc9c48eb31e563cf4b218dd087ff4e241fe83ff020637cc7088e05159e37a267cc47108e61ad41fa8a2908b12b3e3c180711cf612545678def208e3832567c4971bc128a60818e08922b0b1c9dd8e09019204fa3bec6b51aea2cda35ac77d0a7a2454514862b0d6a4e246788773159e091472b4acf8d6a187c3be9389034e0ff456789151c96042429e83f508b636fc03392af100e477c74a92271db11ad6514862b122a1df429e83fd19f21ad47dd866511ee477c0848a371b7d1ad651489150efa1ad471084ef0212375a710c77d0a7a15f42b7850f122a2b3c1fa83fd197e36c6084845a922b2b3c48a8f3699e3187c7674ad9859255043a14915821208346ee48ef841a3742005c00b1c41227e0fa820b1d111df656783fd0efa227c4778a29122a3abc1058eaf1e4618ac37f83f50f7a15dc3dd857d25ce23dc8ef87131d261ec48d14a278d5e1aa4513936319a92456514889f159e3afc48a81f91cb2544a48aca2911de227c75f87830c0a18ac1fe866511ee477c72d891491df28a447786071dc123be44f83fd1c9e23e447b88ff22c21b2c8ef92411e5236c475c820b1cb6375c6788e6b11de2b647514e5b8c5628da6d8c77d07fa069c30f93891b62396c76c8e4b1d2a113c6df8067255d3a5636587bf0f7a1eec50e8cc90bfe192c3218e8d1daa1acc96d4e5ba712187c1fe87bd0f72396c39d84e507b23ee40198045038a194c6d74e5b8f2a3d4a727cf290c56227c1fe87bd0f723d3c30f93891b6219943b9873b09ca3b8475f8e57008a0f6444b88a10d9620447278ddd19e239bc4778e5995b23a9a727c0671d2936c69c4861f0c56227c3be83fd0f7a1ee41058ebb1d5639243ca80450e7613941ec889723be149498c8e5a913f3ca46ab8f4f0efa3d4c7948acf07fa1e7449a889f1d2e36c4728907d058e4eec2f186531d3a07cc6e64db19d9a24d474b92d11832225a44fc79d126a227c75349358f7a1eec32582f70ee1227e6ab83fd113e1c4c4529161210d227e3ce8acf07fa41f416393bb0bc60cbc17b8653113e37347838e96913f377475381fb1d391df656783f5113e1b3c3be89351b623c6c727845a9b6324d43be889f0d9e18d456783bb07fa355c2278ee11d9237346eb86070eea197c47c88f722c2477c7ec92c51b5e36c483e8fed09ca3962764c89f1dc22b3c79b80670c6a181c7fc88ff2482083474a49358efa227c7ab8ee11aae18d41fe893519e228a43038ec909ca3fb47888dd71ff223dc8ef927c9ff31b3c1fe820d0cc53c4630386cf0c6a) (ReplayFast.packedGroup 6 0xb1c97781c0800b0014000809307fa070c80988a1102227b20e1c093000a1b740d38a1f02f2402430f903d00020ff41068ffb0126000410680050dba069c50f8179201218046fa8247251e0ff495682f71db235c431491fb1cbe088c4114179800a287c81e800101260ff40bc86dd0c06070c74680650efa251c1238d671da9070e049800507fa000450f903d02f21b74809916111f2381c1068ea51a1905e67668e9700761834238891507ad001650f903d0002024c1fe8ed11e5600ec30380051d3602060fd862d0dc63d6a002c1a70f7a1efc50f83c301023cec32285ff0c3e3cf40008ed1007640f4795809307fa37d48238247000a38dc3718061011e2024405924122c221ac47f926d050e3a4478e83af21e64ae470a40819da2287c81e8f2b0c0e0ee40008093094e0ff43dc87bb034e1a8c36b862701023a6c804861f1e7a3ba478e80050dd247e46618ce319c223e42a68a2681033b4450f903d1e56181c00083fd1c71011612888ee800b287c81e8001041a3caa000c3ff000240f477e400187fe00046e1809307fe3b0c7758eef07fa00146fd80451d1e4bc407b8e2a808b0ffc1fe80931d863bac77780051bf6011477980f7093238aa022c093094e411c3778a20800b1b743038715101e001477990471c5500167478cff0d3d000600080051ba228a40e18ed1008a3c740d387bd0f7e0f0c79d86450bfe187c79e84ef02f202043038093094e35d43dd8473239a458447c92bb034e1ef43df83c30c8a17fc30f8f3d00f60ff432f862d07a63a6a34fc1f52475070e76883fd0c4e024c36b8607008a05e432f88f922c2473451441798ee633c478e87811e7902062b7857d2a824e24287404580f6013404040059e5600061fe8045000a000476680fd1c66040c4078e04800301ec02680011daa02040d387bd0f7e0f0c32285ff0c3e024c36e860307fa3eec0bc8e8d0c5a197c47d886b0dba180c65b81f51c4e359c07b82471bb637da0bcc1a70f7a1efc1e186450bfe187c7dd8ed701261b74301807b07fa37d4947824705ba05e493a8ed90c521bcc47e417981261b741fe8eab041647ec11981031bed00060268179034e0004804861f07fa070c7a190471c7a203c0818e108387069c00090090c3e15f42b7850f012611c436e84a71aea1a7c37481c31e3d1a7e03d83fd0b0215dc2b7857d208e0f4c2778e2f101e040c6ff43d3834e402430f928f19960f4c34f878125a6363234fc20b1d5d0f4e2bb857d255a37c2000c09308e21b741e184a71aea0ff43df87bd0ade15f40d383d30c8a17fc30f80011d461a7c749850f09de1bbc6c5469f9d4601ec2b7857d087a4a6c72385171af900060fa862d0c8a1b7430187bf0f76198c47c916125fe0004699893887a73a7c37481f5199905e603d8081887a026a002c0450786024c2538d7507fa1efc3de81a71b9a37546df86030dba19141dc84710bfe187c6eb805301024be447c88f722c2248497f8d3d07a600140008dc90d3e17640bc8db703ea24e421cc2471acd05e694782dd0a421d446ec40819b9a18b43148db71bb2021c93a95130dde3332029c7750f0237642908dc8808b024c0228dbf08e20ee46e686270c061b4c35183c3094e35d41fe8357069a1ee41a9857d18fa1c543748d231b5633346c9889904c6014ca898081255a49d405286b5023a37646eb82c70e221c3c6a3404581261b4c35184a71aea0ff40bc86030dd2227423887151afe10f444c80f7008a380430f84391c21226666686a306ae0d341338df51a46094c44c489d8c061b4c3518357069a227407b82671c4e37d465b8e8c913b0d5c1a282411bee11d41198d0a887310e469e4045809a0714111860301260ffc1fe81a7008a23d46fb8d7108ea3b4ca9c8e66808b01340e282230aee0f0c0d3856f0f7e16041ac86fb0c4e180c03d809307fa11c4733890b120a462c47c91cd25fe4be470980450ef637146f2843d253505e604986d31d9a11c476686a30126129c6ba83fd0ade15f43748d7f087a3c6c0bc861f1e62143c0e1c4ef1b1505e61fe8093094e35d46bf86a3069a069c804937d1d2e450c1288d228127024c50f40fb9d5a0d341a9863d0c823bdc7318e8e8127024c81e8f3681273b8478c809307fe3bf40e18ddc8127287c07d8f191e82180c04981791e911df60fd877c82f31efc3dd86450d9a1b1412386cf02f22a8c1fe8ea50efb019449c409381f63c647a08603012610d447584350ca20ff41a683531d6e083c2e68523148a0bf47348e9f19560b9c73645cd8c9a192474f8ea11e89024e1e180890ca23d041fe87bf0f7a069ca89877d0c4a17fc30f86df113a024c2e6489d9e5222563c087871d711df632880892a263d0430183fd0dbe198c049c8ff24820ff404946b58f7a1ee430f93890d6910e68b0878111f23b4a07dcf19143e03ec0e1c04d00f610e404d40fb8c4e3d04368860307fa03ec6df820d290905e62bb857d0c9a4a3c04392ad05ee460421a853481f73c6450f86271e821b4430183fd0e2a05e407d8dab0a5a375c0e1916111f24aac32f877d0ee61dd449a8dd883870ee431383fd25a236bc83e81c309de479438880011bb2251c8af8db68387372421a905881f70ff430187150d4600ec10692ab11f223fc8b0924101f60ff41ab83450482070c70892d11bca208e16393ba82f3)) (q (ReplayFast.packedGroup 6 0x4a6a02dc06300b503ee304866280b700e4437405786de1a543e3405388e63702022c2331d8900de3c191968017458ca17858b0339001602383d88003001478c80010c424a441ab83451226000402b932105923afc00084430016070c022400b8002014c216817901f600dc02280012642015c9c48d4125220ff41ab834500b60a742728731167e083c0fc8daf1b8636dc005864b1bb103ee00092910ca600dc000932100ae0b2414e8d410c420f041fe87bf0b020d642bb856f034e07dc07d903d20121bec6e68e97125e3cca07dcdc31dd6110c07d41f780024a441ab834500b600dc02280012642015c9c48d41053a0ff42728053088639446e6800b1e66190c3258e9703ee18ca01bc04500024c8402b82c91a820ff40bc8dbb006e3ac481e863d0c82110c07d8ebb1ad24dd427287f282f300043299290806f00049908057059218841fe81a71b7600dc7569009085a3a249ba81fb0e62331201bc0572712000499082c91c9236ec01b80450c420f041fe87bf0f7a019c0bc8ebb244e22ac454881111fe12440488e891b3248047698eb682f3019c02b800126420b246a083fd02f10a1e75f81c38f0e3cda022c0451e5107066108d831b12361c2d0969680af0004948804500ae188483e856f0afa144c9c0848319f5015e000929106ae0d1402b805b9c164e0202bc04500023504990829d07fa13940298445088610b402b8dbb1d623abc75c8ead0f021814033805b1d7605e6321864b1d6e24ec74440578002350402b864b0c86014c221844507fa544c0bc86331b9905e60008053088a110ca898d4100ae192c321842d008a18941fe81790382343c97388951e41070647b86cb03823a3c6f68ef283830d5c1a6826307fa23dc03388ff248233f40e08e9f08a2341a0e0c7bb104d05e66eb8dc31baa36dc3c180731275015e0008053085a011473a4053a0720002022c0051e323af4000400580024a441ab8345008a001422493eb231900160008d41000a192c321864900a60114948822301fa05e47158e8f21023bca002c057000a014c32880011a824c841fe85770afa46740e081c3198a0fe429841c39ac2360479141c18002014c02b8d410aee15f444f864d0a6102061b891271c05015e0028045000218842b7857d2366015a002c0450002350431085770afa14e48f380050c9614c2002c0012702188402291e726ea14e402986511a820d5c1a680050dc6098c32794bf01021ee43dd8ce3192a1acc3af8f1f2296337c3c08f428103000402980050c42011429c81f51d1e125474f40058002188402291e7000a3c740008621008a14e48f38d410c86014c32880050c4a0ff43de87b9010246cc3d7873a81033cf430287810dc6197c47b8eef1d3643cc8ef8073248d016e3799247241a1c5a029c045000a0004029844b1e55014e7638000808b000431081c100b641f402980810caa00046a0862507fa3bac726863b0c8200dc77980451d1d020602980010c42016c83e9321059207042538d410c4a4a4411183c107fa1efc3de81a703863bd47268605006e083437180811e163a3c47d88ff240221ac9208ef3050638d40af82471c56398417a94428387069c00086212012014c02d820d1ba600046a086e32642014c0d38621041a15dc1e0856f0f7e16041ac86fb00b60b240e08005094e18941fe8065050e023c92088ff1f81014e000932100b60b240e092910446350431083fd034e370c6eb903d201219146e68db70dc6375402981f518fa47ea02dc1c10002350431083c10f7e16041ac8577069a15bc1a981a700b6370c6dd903d20121bec3228dcd1b6e0bfc6ec82e51919016e0e080011a8218841e083fd0f7e1ef402d86410c9a480432595132029016e0e080012522088c6a081c30caa3bac7568e8f0c760824032805b1de5070e0e080050ca2544c0009291044635047778eb31d3619140e180651bd63cea0e1c20f10d907063df800107821ef431081c124021d320e0c1c1000a1b8c36d8f3b00020a246a041c1800235040e0800503860a2631d8f2a838307040e1c00519f1070600281c11d3600040338d410c86001414383fd03862a2a143c0010c420ff401b90f31ca6460c83e8eb283870ff460f41c180023504321932107fa36dc6ec81f500e6460c6dd82c91bae3a4460c88f6800b00146ee800125220d5c1a28103048105e624b8e3a800b00140bc84a7000235040e0903d0c8a1ba20e0c00125220d5c1a282411a82070c33681c0838700049488357068a090404484a708ba0706066918c82f3001404484a7000235040e086550dc2070c22e8178838718f473a41c1800a022425380012522088c6a0862107fa069c32886dd0c0605e422e90090c8a18941ab834d0f721eec106826319c633843318c9511f61acc1cc93e310d617344a88289100a41ca0bcc0010c420ff42c0856f0afa46349ba8cc3091a544c296907d1255015e83e8512800b000402b800525220d5c1a2824101f22882002c001000a111c25386ee81273d2424a8efc80af0004002842f094e111c9488357068a090437486e10126083402b409380024a440669381199a155c2558cd880af3bac24a8f2e800b00042c084a7231a4a442b780cd0919000650f8179251e0b7481e80010112024c25383fd069a0d4c002917908be148c290854d1cca0c046d18e5100ae) (q (ReplayFast.packedGroup 6 0x508229cc59d0b42168c29c44f186520ed21fed1af0b6d0f661fe88de828b065c0a2819b1319051644a81450992208c2d685cb0b0e54b4450889d0cee046c27883d91381208e1d788950782051444e86770bd217ec41188f5071e209c2b785710b16161c2c4873b2a5a13c41e98ae914622b2c55c831d1aa64a041988a59223a0cca278c5fb0bd21cec1e0905f13be42e487484f12021209e1c78145112a227433b882713ca273c18e85a51112254440283b106ca0d844f3941f13a522261e183c71111209e0a28895071e227433b83c3078e0f4c1b1882715d228c42d2831d0762222c4a28889a84a1d1c4444827828a225444e86770bd200bc00e85fb22c61f241bf87410276209a47ac9eb146a0f4c577941f04ee2972411c895028a132441188f5139e09c44ea48f587a628c41388a6a828b00941e283c7028a1ee42c585790b5616122bcc5791132172a477c7cd027522862c586d38b5a172a0a2c145113a17c42f486d30cf5227e0b2858d07fd171e79f9124828b228444f811b0b8e17dc2f886c511de2ae457784ad028923be1ec819b032e276413e89ce9143046c57083d9032e278a44fc11b0ca6171e012889f1132171a44fc00106ae0d140cd84cb047a320244ec3c1078622546d884549133041c004489582362652444c5ab0a6121be55383d313b51d0e3a187b090db21b4559869d14a121b63498695148d21ae4ec884387a62a6213fc22f04fe4eca405c39f23d9046e405811a904f0f041e392f29047162c410c5ab0b95046e1e083c30235202e084880a84ff36cc13f480f90862502406c5af0b0913be27789a490170f041e182d68da716bc36947f3859e08fa2e3c3c5078e171a3c3c5a307264132296c05713a50f4e29683d307f30fe41e183c5078e1e1c22285c10b8a100c77c8efd0b091e1e1fc83c30fe61e1c79284051df11fce1fc83c31e52101477e478787860f141e083c70236171e2e385c30b090fe61e183c107f2129c08d869f878217042e28ee11dba4492319cc89268d174e2108f9487a714b42008025003a026c2e9852d07a63e7c1e1863308063e62319c3c11f250f4e2e9852d07860f044d5863311c20f4c2df841b081e428a1e9c41f07a518ce1e088330c660f04313869f2151174e2e989aa8efb44f4975471191c216fa2e9c5d30e2214b420084d1020e129c3be88e121fd1df61e08833221e548496c811f0dfe56544d245d3898e1c4425381610f6a0f044d2899d0b3e11842de88df11c222fc419910f0ba6548497292d9007a044c37a877d02561e0643888208efb1f142a789b88e2b068c0d2833a8e23129c29689ab0a7e16fc47088332a42443c96c84ed11be57cc0b087b50b3e22fc23087150e211d361b98c9c8e2b129c2df88e1221e20cc97280ab12fa267499b84c712da015c4d8471192ea129c29689ab0a7e16fc47088332a42443c96c84ed11be1ed40b0859f117e11844a2910b23864f8c4ce85f70be2131c36389612396272236ec8891c0514b62b183d913550ff627588be87b30f641fe84458b9217042e28f151e3244921fec3d9132a132c86884450a5a0ff44d24445932a1b742ab84448dbb158c4d546d387860f1c6e5456387b243fc2b1899d132a0f04470883325ca02ac260848a8ac714b42b188e10d3f20cc88792e508ee380a2b1c3d921fd14e61e183c71b962832296c5390d3e0f641fc89950782158c36988e121fe14b22b1c7110dba14e41ec83f9132a158c56047118dba0f641fc8995078e1c4438a92d91282200c45a9521023e560c87f8ac08e2b1b7438886ff134a163cad24711932a1b7434f855b13491b7629c899509820f640b087b50dba167c2de88df11c220cc887952125ca4b6470184ed117e11bc4ce4563955a158c2668ac28dbb14e41ec83f90a5a265229cc3d90a711b4e2ad85d28d3f0f641e0869f2151158e1b88c8726fe1a4c2b188888d3f0f041e190a3132a17c42f484cd020e04240808fc31f263f7c85a857f0cf642ca2e6c54113490fe629c85c707f114e61e090a88a5b0dc42fb85f10bd200bc012801d0bf600ac26684c115a2502455743d9932a0f642e6852d0a7215744d545398a7226942e6852d0aae26aa29cc7c10bd217ec272873b13720f0438390b88a5b12ac34f84a70e210f664ca85cd0a72129c29686d307b21b744708711878220cc31946dd8a7a1ad2369c5cd094e155c3298aac87b32b041ec8ab08a5b14e44ca852d0d3f238434f85cd0a7a26ac35ac59f0b751a7e25386531339173625385cd0ca61a7c29c899c8d3f129c1e183c108ae198e85180fd092e3f7a32ac38f076117362e689aa8ca71624a33464f936212b44ce45cd894e0f042cf85cd11c220cc3138633a5ca02ac245899c8c5b26942a089b88c4f0dc4419910f29ee4b922e6c4a70b9a26941ec860d89562672301c4ab09662aca2ecc4ab1569174e419910f275654822e6c5bb094e0f041e184550a8226e42598677136114e6239847129a914b6419910f2a4213d496c444587820f1c2c384450a22114637f811f298111161e083c71905110e2e283ff8f7616b489243fd89de13c4a6043f987823b7477085c322490f661e283c12a9d0f4e1e183c1084a104c85043cd8c1e2032144c109020636e47e3420fa5c2174c35041f985ca09440e841f78bb21c5a0e1c613008e0f34621417980f2) (ReplayFast.packedGroup 6 0x3d44dc89b115a225842d18ad7131a0e841bc8aa30b7a238c3ff94450ad216443f185cd0e8e0ed4184878f0cb22592551c0f515452b5e07a89b104fa2592568cacb137203d44d887bb0bee17c40b385630b2a16444ce89a509721b1c2cf943103222384474898d106620141b195bd105205c444b897d223a2612567c36526fd2b2e54580f512ca26c413e898c95830f141e08ab18196165c2474aaf931a58844b04aa3896626c2550c37309e12a2e1d0945094e35a84ade4a6b87a6278a532c381148928a64ea83d314d5174e1e183c10ba63e6c20384151f19174e1e183c12142174c85e40f5945203d20f1c3af033903d60f1942f01e92536117896c81eb078c511899d14e21eec0f181650a2a15a42cf944d03c612ac07a85bd129a2992538c18b03c528b62008a2c93db0eac4f640f58b2612ac2cf80f50b7a238488789c11e122692520d1bb0761227697e88e08bb312ac2de456382ce29020f1c1e309dd0f664f283d315d1078e07a83af0b6a06740b38a410b2254b446481e3099a0f042b189e513ba277c2cf84610b9a12ac2dd90031e2e3c4c1ec90a88ac716442b1883311c217642e686b48bb3176487f456381ea0d8c0b8899d01560f04255889d21ad078e4ca85b502361c442af40f58f7616d401280f5099a28a40f18899132a046c2af85910a2b16bc89241e381ea009444c85af14e205f40f180f5098e26340ca8a290ac61eec2da91b7289a449435185150b3529c64c689f5832225820f1c98d032a06440f189f5131a50f435f86a301ea131c53841e38be226345148a77287a1afc01283732a5e078c0c8802f02ba03d43728109099a16d43e696990abe2a8c1648aa094e713344ca40f5931a03d40c8968d0b5e46dca2686a314e22582532ca072386299207ac98d032226340ca89f5004a00aca1e86bf01ea2a2a51ec373065254ba4ebca73147a4bac4eb4a8b931a06542b183b713aa038c7f149f59516273228ac59f0bd200bc00e85fb078204ec39e85150a7a16e4470910f14e227345038a0b225227d2556c3412a5d2a8e1e183c70a7a16bc2994aa182363db22b1c563131a2a660ca89588ac718344c6968d095e158c4e04a8b87a6282a53bc3232aa529c62d1899d12ea470c23080e309564fa2523d4d107692916064913094831eeca9f4a358ca21e42464c4c70b2a519a27cd5bd119213e2516c55f023528a6a2883ad078600bc01283c725ae16bc3ad815d0a75289e18c870906ca1f148a28943066e4eda511c3c50782165c26380cb091111f6256847c9443032ca0c4a1f8b2251124f6c6bf04cd274e88b9262928f165c065817a92770e140bd49398b32041c0bd492b86464c52494c595284d2486395837f05a924561e083c70e6e164428b4913878a0f04066914e92170f041e388fb8b22144247ac7b902ca1664892486190c244620bbd0b509ea05dc807444d833e1134388c71112b1227685484771f911a764ee89e7003a0f0401580d713a6237434e8941216a3f4c45a84730b7d1c462c883b68d230f4c55c801d078200ac06b8a59016a4bac7e18fd3106611c438846118cee1bba226c53d033e13bc226861110de16542c5801d078200ac06b869109ea3f0c4ac8897933a02d44b6469193be2b045508aad149612d4975915b0b7d18460cf8595005e007409e83c3078200ac7ff8ffd10de035c7da861113b62a7c05a8a40889b067c27785950b1600bc00e813d0a7a2564348844d10de400c1e08ffd003a00ac06b8fb508e62ac4523836d223220cc227c8e10d6911361e0802f003a04f427789590d223ff41e18fff089a113c8068f5f007620648074691833e16542c5853d133a26ac34884a70b7e238441992eb12da21be1c187ca8d23067c2c589ab0b2a26741e084ab215213d44d2418181b2060231ac3992751184620484031ebe0424801419f833e44941a187d102ca13be4ac83b787a627020dcc3f90aae21ba0cfc89709ca00bc00e83c11dc213d472b814109de0f0c77e8025033e155447d419f868a00041a9889709ca00bc00e83c11dc213d472b814105a62274277861107863bf43dc85f1004a0f1c47a840112162ba438189130a763d4c31a8915033e22943898f74833f0f0477080011d0a011c0cf83b7231224740dc86911e81245631a82dd05ea1d44753892911521c4a489c0011d0a24d475381e91459242e2a8834500020d4c272802f003a0f0477084f51cae0504169853d0f721eec2f885fb0e0e2b5c577890b0e8e1dc41918a99121f0e3c7c4490b8f720d14000835305a63a141e183c70a763d4c77f926708a63a9c6ee81ed146123d63dc890b154e1c1c552489789de0f04770861100020d141a988f5121e227453b82d312160f0477080011d0a0f0c77e85f1078e001444b91df0e263a9c49a91a70a75243e47a83c1078e145c48781370a9a1ee443783c31dfa0f04012801d01363912487c90f0a9a242c538490f8a9a1ee44858aa70e122a9247ac8f50ab62654485c3c31dfa0f0447ecee1080635cc72248fb8ee60004742834506a60a7416987a525363cdc6ee8207231d23d60008e85068a0d4c2f88025113a29dc16983250f4a3cdc51181e503de3a9a44ec0011d0a00bc00e829d0556050472b44ef87823b841e3850f09de3ca2444c3c5078e3d347a78584904f051c3a38536904712cc4f1459da21e)))) (q (q (ReplayFast.packedGroup 6 0xe6c4fb49db833626ac01584a7070e0e7447686a90bf514e62de85bf0a7a14e24a6c5bd140e168c50148f5933a25b4a2789c0913f25b44d8887f1381226681681fd040207a483148898cee1eba34fc15d28791a761d087e08bf72b8c56d93c91509171e4e493e312e900ae01585c712b20f4c4e0859528ce00aa2e6c15d0dd5171e251802a8a5b27ac55f92eb14b900ae2968195003a17a40e2904b0056035c4a68fc88ac728044e692eb13dd14b60cd860d1355110e1188f4087f31ff43e3419f86ae17320c7cf79209505762e389ab02ba06642b1818f0b8e26ac0ae858d02ca14b489284430f8205142f483c30bf60f040cf8ee11dfa3c64201869f1519063e2e389ab02ba063c34e852d08861f042e389ab02ba163444f81450bd217ec1fc8aa9033e1a7e2ab855d0e751a76221852d0b8e26ac0ae858d028a1a8c1fc819f0dfe53c449b8945287e15444fe452d8b8e26ac2e08144888727042e389ab02ba05142e088f4833f067c444415d82ba14b4221467983fe07a41008f7c8887110c2e3869c8ac7171c4d584cf02b9110e2218a8f0cf2171c4d581450952154454644438b8e26ac0a284450886171c4d58193028a1a8c1fc869f0aa22aa454f89db13fa11cc1b1943f2a8e05c2221c5630b8e26aca0f867913ba22640a284711e7e110a4eec9dd07a62ae244cc14507823b74221486ba05207cc7b345638b8e26ac00e802b01ae158c0a246798b8e26ac22281448b8f171c44c86a30cf258dc43546798b8e2264351867890d7171c44c86a311da0e6c1cc886b13f229844e7c0ef2a9924aea1f93fd0fb5242e25584af153d171e2e3860c91df379c168489982ba03d44e4486b871e0e54540482386e624aa33cc8ed073627d2329c2311f79193e82b81f5206117de1ca88ec8b8f171c511815c8b8f0574296c8c909dd11b67c9846d1f31121eb06943e82ef03bcab8415d878a0f040ae84a702ee591c24389ab02ba14b41e984b315c114b624389ab02ee0574253882309470f141e09644890f0574253865302ef193c0aec4a32a62057400e83c5078200ac0bb889f089a226406b84c525d911362c5890b0686458a0bbc44d0946057429e89ab02ee121c5288a3f04fa2842243c5bf11c2443c29685f710660f141e085c70cf216542478107090d171e1e283c113b2171c1b689df02e117de435886d04f629620bbc44d2a62128c1e283c1156250bc0b289ab0f7617dc28a942f159617a42fd83c10b261cec878817715862a4c13d8a4a8a5b29ac1e9852c8d234bac4ce46798b7e2384419867925d609ec559467984f6278a2e3c9d9147e4bac547446d880e3e9a226c44d08da06540cd89ab2a622b2c251815d135614f433c86910abd1136a98819b13562b2c236819509461eec0ae85e90bf615a42af88ef0b8e1cec260844c91df54c40cd89ab159605742518195074215a43f187470a7a1654b4c86ff0b3e454c2dc830911c2238c41987ff0f1629544f292eb156922663dd85ad0b8a0f141e09125091e17dc79f45c78b3617dc2e3486d93c60f4c57045f790da2b8452c8697157111b650f84a3032a057429e85f70b0e163c23689aa8bef17dc34ec19b135517de25185f72a621eec892819502ba14f401283c507822264aa786788d230f141e084c1090d19e6a22846c8bef16bca9844a389460e042fb85f1148a1b1a2e9c0c902f5128ea98815d0bee17c44e78691033a279ca9883ab0d3a1a444d58acb09461eec2f885e907860f042e986790cf6116233cc0fd06ea085c47745d386ea085c1d589ab15961eec2f885e90cf228142e980fd11df040c4778260940b2b2c55290d50cb228724f3c5f70be21b1a34ed53102ba17dc2f8869d139f1b1c0778ef10a4a4e7a34ec5f70be21b1c10b95310756128c34e87bb004a273c1c189e722a604046cb957093cf128c348869d0bee17c436389ab139e279c06c8aae93cf54c43dd85f70be21b1c1d58383042e17a4012801d04c24c8c083823a939f279c435827d139d279e10b8375020e09024e7c9cf07a628c24efc0ab229d113622690da9217162c1ff44a3aa621a444d589e302ba14f435185f70be21b1c2cf821707561eec1e985b915c2237c4708913070645a44198ab308c2128c06c826111de02ac0b8836306d22a5453c948322a523be2f885e9004a0074004932304751a7601288988d2311140ae45638b5a1eec01280090ac51736000823c8ac7171489244e987364ea2236c6910d390f661b6823302e105760ae8ad102360f6423684c113b511b61ec8ad102360f4c23684c1154d11b60a289ab0b9a54c21ecc5f70be21b141ec815d005e007423684e913be23bc48544e988da05142e689aa88db057427743d982ba05144d58ad1094e17a42fd83c109ca54c45658ae90b361cec1ec85630a82281450381630b4623844f383d315725a9479390af21d211b4274887293cf05144d5815d159613942f485fb0e760f044f189e713ba1a4cb524ae9aa6205144d5815d0b9a2562503c5bf0b7a15042d18a0695b32bbc1e989ea82bb17dc2f8815d0d892b5e2d085a314190f1e0008357068a08f20aec3c3078e062c2d7815d0a612b460a289ab0be217a41e183c12a622b2c44a867b08a92a8e34b934a940b05144d58a05140e28045058a030d2615049df415d878600bc01283c70a661db40ae45cd9596) (q (ReplayFast.packedGroup 6 0x463c2918efc8a730004742829d054a395c0258507243514569248ee100023a140fe8357068a14e472b804b0a0e145414e8141022e3d0411e8e6f04620b9c5a4451580021454742453980023a140fe82a50a2b463c8bc8efc89df3d4c0008e851d7e07f41a2834d06a63a9c17f82e52536395c16882a5192d07ae79b8da51ea600047428ebf03fa0d341a981eb1d4e0bfc65841eb9e6e3d4c3148da51d7e45e477e81eb091f0004742860903fa123c8c488f90cc2128e36f8f40891f00047428a43080b041470b41eb9e321b8c20686ef1b0907460e88ea722f215dc2be96670aee15f429941d19e5200047428ebf03fa0744737848f1dfa4c1c0f5885723121012247c01d1cde01bc75f82e3069a0d4c0e582fd0f7e1ef40fc8feb0c92123c0018027150617fa247cf2900023a1475f81fd0f7e3cdc3d88ea9143223c477041f98aee15f429a41d19e523afc0e8885710b6462446b81f90a5e3d4c3bf863705ca000474287510b9e4eb4244c1031c2d07e677e8e7509123d2424e81f8880b0004742840b0822101478c8f371dc24dac70b81b51e8112260e58d5e88731ef43dd91390a1610440018f3683a3000474281fd03a23bf431c92e103f303f472141d180023a140fe852f1ea618dc17281f903a210e47a4444d869a0d4c3a382ff23b911160008e8503fe07a46ee81791d4d090e7708f4100023a141ab8581068a15bc70b8243091e08d468143c389b6152c287416b803a0e8c10b8291223a53140b583552aba00c4a8c95d087830d3c1a082d0869708041178dbc8187007405e92e88173007406180b883732ccc59f8319165d05769f1910723850516402811b86c620a207ac6770f5900be4459262804b46548dd85e8803b00740128167005e1ee434f402f89de009200ec025003a062c388402b81de0ea48bb402580561eec00e802502ca164c28a402580560074012819d028a11340dc402b803a0094015853d0a9e15342a589ab033a272401785bf11be25142e3898d12c226e49e489850e5a259413b896c805f129c251890a805727244b08025028a06744d5859f02360f0c4c689950056237c33c860c8057442c4a290fb104e509200ec02b078213344ca80f5078200ac266834b145a00744d5859f094e14e42dc84450912256200ec0f5078200bc00e838529da050449c40f5869626ac01580f50b3e0f0426384a7099a14e42dc88df128a041c08085c10b8e0574898833d22ed17064d5859f0a7223d2244c363005623241a589ab01ea237c4708945106626940b8897d0b8e02ac44b837f22611116012898c87ff12649d443c18b9a00aa1a5c02b02ba05142e486ea805705741e0802b028a17142e0834b07fd00ae4d583c1159618b4012815d131a26c4015896128b20364071897504f650744b6402b80560f061e08193139205140ae83c31362258435484452212125c86543d387524f121e0c9c909120094348819d0b3226ac56b83d3232a16f429e8539094e0f02348c9ab02ce12243dc89c90b421a442ca869f8b624492244c9ab0912009454d8843152a27640c5929913f1122624484ef831613ba244c9ab004a067424489b08c0720141d192630612571a244cad713820d946438ac113390f162d687de87830f041e18457078a16f4301810309111a4630185bd07a7237c4a283d28c1b18342de46798982128a2f4c3630ca90f4e012898d1362568c4e4402b82ba472a012c195004a066c4d581910d3e2b5c2de88df128a17a401586910cf20f4c56c8a0b265e45cc5144679804a066c4d581910d3e2b5c2de88df22d225142f4802b02ba244c4368a0d14024cbc4f9921301b219e2436c025033626ac0c8869f15ae16f446f910b0bd222048e1886c910300940cd89ab0d3e00ac8b989c890db251453686a912551a46012819b1356064434f8ad70b7a237c4a285e9005627ac4e6932f22e62752012c0250056066c4d58603032a244c259886c8cf31aa49f845fb873a27722f8c5a1265d17a601289b087fb0e6444042818742454a0e4c0c9047500960e4819b13560574012801d0de2158c04d85e9121600942f8802b06ea34541fe917d0d9e088c1d7815d07863e7c86090d920e207cc14045e98392066c4d580f503222b5c1fe84a70b7a237c4a285c68ac71334a4a452da9d219e4106905687fb00ac1ba8d1502ba17c41cf821729350ede1fe93c883930654277819b02ba51143758591145a29ca015ca99033626ac01581c90b3e131c25383b70b722384419869112d90ede01581c9099a14e20e4c96d153214b401583b70ac6238441985e9078600741e0836d2cf6446408f891503921a442608995021208bc7b89049081241122b1c02b094e066c87f89aa8a5b06544ac852d0ac6066c4d58acb145a26522b1c02b0a5a0574260856307a629641bc91630ad246da2b1c9b1033626ac551899c8a5b066c4d5802b0a5a13042cf819b1356065401584a70a7216e4470883312b2265444f89a5145a1654a13897c8a7314f444a452d8322066c4d5802b094e17ec296883311c214e2296c19b1356065401584a70a5a158c2d085bd11be25144ef89a513ae3ce444f45fb833626ac0ca802b094e253446f88e122162514419852d0b42276c2fd85630736481c0c18747028e27744eb89a513bf506c4f149dd86464d624d2d5bd134917ee2fd93f9072a) (ReplayFast.packedGroup 6 0x18247538f53124a021c47c88f71bba4624365807e80fb14f40fc40758a7a016c2bb857d0a6a016c7a980751e6e0004742860900fa249447b86cb11f2462403f8ddd0072110c472408780023a147a98f370c12249447c9189007206dc14e88ff248223dc36586290a7a009c03284912566395c16e936900b21d148bd87a7031a0cb203fc02700023a149568ea7241e290c72180f71c2d01f602d8f5300ea3cdc3bd86290a7a009c2bb857d0852377403d88cd05b63d247a08e430a6a39fc95688f71d4e1b2c12c806b03a501d63df87bd0c3239748c0405b80ea2cd403a852f1cde009c184805b1e6e0c8449a8ea700de192429c82dd0a423ca422292790cfe395c7708601250501d602d8f370a423ca432492cf0f7e1ef403d8e5d1bba186420f8ee080b7192402d92cb1bb9016e2978e6f004e148479480011d0a00e410380630852024440386cb00b61dcc49a8feb1d4e0b74af4405b8a423ca42978e6f00023a1401c8429040e018c048924111fe18245128037a2f23a9a013c0011d0a3afc03a8ddd040600dc02d80271e6e182403e807f1dfa3fac290852f1e5239bc21480631cf65a7c753407f8002050c742407d80023a140138f37006e016c03a8ddd00fa45e40a18efc80fb009c7a9807d0f523cdc75f80011d0a01d46ee82031d4e3b9c226885708424624770820526d2395a03ec0271e6e00dc02d80751bba000474281431dfa4a3c02d8ebf00023a146ee820319623a9a013c03700b63afc0008e8500ea3774101834506a601f479480271ea601fc7a782d30f560a9c3798d4514f624bc0e184131d4e3b8477e8619201101fe00e80751bba3afc03e8f2900023a1410180390f7e1ef430b807f0bfe39543208efd276a3a9a03fc0271ea601d46ee8ebf00fa3ca401b805b00023a140d48ea705ca24bc54182a5083e395c9b48ee0804f007401b8ebf00023a143df87bd068a0d4c31e8539004e1e4c00185ff1e9e0b4c1538a6e80fb00dc03e8f530f3214e203ec03700fa3afc0008e8500ea3774101803900fe1e7c7a7935d10921b2c77385191d4d01fe00e8ebf0a2a00dc02d807500021efc3de834506a616e41698d451a7229ec17282e71d4e39bc32085230bfe3bf430c8e4480b73afc3b9805b0a723d4c3bc877f1e9e16e4794405b8ee63afc00087bd068a1ee43dd83531e6e0a1c3c18da51e523d3c3b886830bc6141a01bc05b1dfa021c79b8037050e36942908f28806f01d46ee80871e6e01fc0d4805b1dfa40240008e851d7e00e410182dd006e3d3c30e8ee108423d0404a8e6f00c60f3204ac52f0a461ebc5d8408780fe06a402d8efd20123afc0008e8500ea37741018039069a0d4c30b86191e9e3b849ae8851231649b479485210a460c0202dc01d00fe06a403a8ebf00023a143df83570f7a0d141a9805b1e6e19042ff86170c3259247a78e451e8208f4153823119e5016e1fa807f1d7e000474280751bba080c01c87bd0aee0d343dd83530afa105430480871cde0c0402d814310121dcc8c491a309de06da043c0011d0a01d46ee807f05f636940a1407f85ba3afc0008e8500ea3774101834d06a63a9c17f82fd0a5e3bf4934885d248224042928f2880fb0d341a9807d00fe056c17e407f80fa3afc0008e8500ea377410187bf0f7a15dc1a687bb00fe021c04181dd03b2062477e8e5d012a3cdc20a8cc9191e057461a40959d7e000474280751bba080c1a283530c2e1864b248f4f1c8a0a9c64d407d80ea15dc2be807d010e020c29d80871dfa37740008e850f7e1ef43dd864b1cba1dc41a8877302863cda03ec01d00be008c75f87bf0b020d642bb856f1d4e02547a9807d1dfa02142908feb0df639bc79480270f6218741718f371d523b8203ec0951ea63a9c75f80011d0a01d46ee82030f7e1eec31c81d110ba4b6c9a182471cde01f472182591ab63d220e8cea70c7202547a98ebf00023a1403a8ddd040600e4920918b12023ca40e88f4f26ba212436593430a4a39ba0e8c7b90f761e54341925f0a7213947708fb91e6d025675f80011d0a01d46ee820300723a9c02f91b1012901d675f80011d0a0d5c1a6835303fa074403a807900ee390c1308ea71cde0bf41278de283a300047428ebf03fa0d141a981d103d61454247879f05a62cba247cebf03a207ac28a848f00023a140fe83450ade1ee41a9857d0b723d3c16985c11d964a6c6528ca30a2e47aa2e0c34d06a60bfc29282fc8b7300043de83450f720d4c2dc451580023a143de87b9053a0a9c7a7879f2b55123e0f581d100023a1475f81fd068a0d341da87bd0f720d4c24785150b73185c47795aa8a2b3afc000834506a60b4c28a45398f7a1eeca864515992e32641898ca2891f07ac0e880011d0a3afc0fe83450ade0d4c2be879f1e9e0b4c94d89331cae3b8428b929483d73afc0e881eb09de123a283d2210a0e0b42277c0011d0a1ee414e82a7054a3d3c72b87952779123e79b81d103d6148477e862b00023a143048ebf03fa13bc24792491dc2011c20381b7231223e44518f40891f3cdc0e881eb0a423bf43158ebf00020d141a98f4f05a61e0c2478d45081a3c62277cf3703a207ac2908efd0c56000475f834506a61dcc3ca848f05a63c64371840d0dde350a0f5cf3703a200047428ebf03fa0d341a98f531b4a07ac3d492491dc213bc28a83010a72))) (q (ReplayFast.packedGroup 6 0x4a4424542ab8eba476a152c061006a022a08ac11505be218c415814c850f157433b87a684b325244a78833108a0614122d521104a4b92121d09721d60b9483b401d803a5902102c01d2921080e00e916a83f30074a6d41eb803a529a0eec01d2c25075600e94b883a7007438e4155803a05520e8c01d2af1071e00e93ee81e3007407841c3803a21f20dac01d261906ce00e8f00831b0074a664177803a4f9a052c01d0149050e00e8752826b00749bc4117803a4d4a082c01d0ec103fe00e947081f70074a3740f7803a5192050c01d0269025600e9416812300742b94087803a482a03fc01d240101f600e91be80eb00742ff4031803a00c2039c373148d01c68c085ed08d1016e2d7875b0fbd003e007871680a701340e340518a0a4662023c5a107f1011689b92068087201401bc30b2b71009e3209500800b010c79b8027000a00dc0008e8503d20144753400580863cdc01b80270aee15f4002879b0f4a14c2002c00500863cdc01b8efd004e000474285770afa011431e89350a723a9c16e82f924d214cc42b91890bea3b847228f41080606d42028f18808b00140218f37006e3bf401385770afa0144298853b1d4e23f403985f5258618ec6ee8f49081e3c649b58f41008a385a002c0431e6e00dc77e8027000a3d2431880471156217c028932d1d4d01462bb857d24ce14ec299879d1269011e389850b1d4e01c49338e6e800b00740218f37006e3bf401380011d0a1efc3de85770f7215f431d8a1b198e48f42ff8f4f0c0218647708e771cae001445287131d4e499c0bc853b06a224d2002c04722c24624002870f036d010e01b85770afa010c298802700023a1402881ef040e3a9c9538ddc80a300dc77e80431e52009c02989351d4e00dc77e80511e92010c794841100023a143048c0480a7104431580011d0a18243b9866511ee477c1fb8ea7254e28dc6ee4051806e3bf40218f29082218ac01380011d0a1ef42bb87bb0afa0144753805323464a9c3cb8ddd1e9e081c51b92531221014e01b80431ce9014620880011d0a18240f7807300a23d4c4929253248d014603980011d0a07bc208862b0c12190c74e8773144a075447b82dd23be10e2021c0371dfa18ac0008e850c12194401383570f7a0d143dc87bb00a2014c3ce89351d4e016c6ee8075080e3b849248f4f1e8208f436f823100fa44e416e926910ae1b2c8c488f7008606cc3308e570e121c2c2828d1080fb00047428f4104620d5c1a2823d1d4e0d347a482630dce09446774075804e014c3ce89351d4e01440008e850c1200dc77e8e9d0c8630147a4405b804e014c3ce89351d4e014401b8efd0c56105474e86431e9228dc0008e85115223fc07d86d11e81014e0298ddd00a200dc77e84150c560004742805b094603ea02dc41500023a1403380392485014e7a9802706ae0d3402d807700a60bd4182948b02ee48e2029c0371dfa3a9c028807500fa3b840298f19020a090a03ec0011d0a182432892491dfe0fda03acea700a200dc77e862b0ca200047428407081a3b8478c9249020a3bfc7a08e1701fe08d436f8e43049e35ba02dc0370aee15f429d405180020804742403780023a14028805b1e6e07bc01b405b80a2111472b805b1ea6009c0008e85068a0d342b787b90f760d4c2be863f247a3d3c16c82ab00ea3b8428b84f51aa2353c53a8e551e8201f479485230f4a35343a590371a6901f637986130eee310c6a6891f0ce21fec6a58695151101d600e8e5700023a147a782ab06a60d1416c87bf0f7a15bc2be86190bea17fc794851309e629d2028c02700a23ca403a807d1e6e18649a8407d80ea0144794805b1ea6009c0008e850ca21824314807d00fe395c021918911f2021c78c84271bba492477f86e30cc1021e01380511e5201d40008e850c1201fc72b8043231223e4426890700b63d4c4758f490122120c0438e16812318a432884411dfe39fc7a0408780023a14304846b1e8208d4733407f80023a1403a80511e524b1c28285e30fde3d04235807f1c2e00fc11a81b505b621347218817014101fe03a80511e5214143f7807d09063c6421381031bb901f60008e850c1201d40288f2900b63d4c01385810ade01fc03e8e6f010e010c72b85050fde123408181751bba04fc01c9392810f21248c486cb11f248dc7488ea71e9e06a430e90088087000474280430f7a1ee40db8e8b053a3d3c3d1921c80ff129c02d8f530c52014479480011d0a01fc6ee807d1cde018c2e480390f721eec0488bb3176a2eb440492410b42462447f88e510fe03ea03ec0510a463ca203ac0751bba01f40008e851dc2014479485231cde018c2218e1a80eb01f477080751e6e01fc78c805380023a14029848880ff000474292c9020a3d249848e1680fb3b840008e8500fa3cdc21084191bba3c649648f49020a385c965864d1d4e1b64128834a80fb00047428ee10c2a011c0288f29004e01d46ee841b1e323d042ea8851231617246e384e507b611dc0838e1680eb18fc77080511e52000474283450ade0d4c2be807b253648fc72b82d91e9e145c741405180b615dc2be853d0a6a01d402d8f5300a24d8479b405180023a1477086290ef6107412291d31cae23e408b8ee300a2090a03ac0750c7e3cdc03e8429084635cc6ee407d80b601d4326863f00fa02140008e851e6e) (q (ReplayFast.packedGroup 6 0x17f439d802d003604f435381ad034e0b642a883f10a7a1a7c16289b52c4a1c1c1c6838f125a1d1c27a42c58cca130c16296952a790b161c6856c8047008c34842c38bd6006c01685fd034e04f4a5b413b874a556a011c9bd058625542f5801b005a17f409d89bd00461a2c4aa42c389f6008c282837b12aa26f44b485ab0efa26648eb8376804725541618747058a13ec19289bd13020e2427d832506120d8c00d802d004617fc09e86ff07e50b164aa830906c6064c4de895d136a0e3493196250bfe22344d086ff0aed0b0e1618955137a132427d832506120d8c00d802d004604f41f986ff058a17fc7a88f53070e44ca1f9c4fb035a069c16c833d28a20fcc27d402389f616ac1b180230b0e136c3989559064214d408f917b111a0d34b0495b9150d13264aa89bd09920e3c1c682c309eb25749cf89c489930c241b181ad034e0ec42ff888d0dfe20cc8879521023e44442c086a705b21a7c26493d5136913261b183b11116251433286390be627121e1c6ff09f10b0e4aa82c309f61d6c3cb83f3145e0f0c13e8adc878716ac00d802d23ae0f0c33c813d0d4d0fce18485ab06c617ac00d802d0992475c1e183f3027a1a9c2fc838f069a17fc33284f509e642ba332caab0efa29222fccabb0efa296a264c309138a1a7c332413b8e7a04ec888858085870c244aa84c90df60b0c162868315d617a444589450be71694a1242c386121bec4aa85f32222047c16186830bf117ce37d801b005a04f435385f3111625144e292070ad91bee4aa85eb003600b42fe873d027644442c084910bf30d3457545f392aa17a45ad8277146513261d7876d06610f0e2fc85f30bd617f42c383c30b72132400e4577906615da368d611107d1a2e1bd868a8b03160424894c08d4f06b40d392968d3f0dec1bbc37712d10b4616c87a305a11a464b4827712c51a2e0d681a705a611441684683938a19961c786648cf3295c13b8a2e8ccb0d8c0d681a70bfe52741a6422b82c2222c4468883106608acb3d4653ab8a060a325c8050bd118e62d691d68c63133c2e5462d9116442c4a285f48c570c2c309c365278644aa306c3650632274c3e245ffaaaa0ec22e2c3630b8917d67079587287d175641892ea8b9f16ac29a45cd8b2a1f222e3c5410b7517162d183b12a7a222c44880ab221622d40c285bd01b2129c08545c38d7e098a2dcc5ab0a96172a2bbd52109f3047c8884489835206ac1d4848889e316843ed44efa8b61232251c4c30ddd12462dc89a0887f0e3c97b95e2883b166449d43b38e3217a21bbc27b13590026004839f12c625c41358968849b2514441824d0fb50d1612982511fb5035e35186ea805312fca4440098012035c01487b9092200a42f585fd00121ee406b873d1e9d035e004834501ae283a1a2c00900520d1419380d70f661ee43dd81a7142a28bc5198a1906d60a341ca8da71d0a089411888832ad50d160048345076900a6004834509e200241a283b5001200a400480d78352069c75381e91d0900a61918a2b143217f43dd85f30ee228cc3a58f528013006c0d58023035a00a41bb837909f20d6c00487cf01ad0dde1bb85c30356008c0d683b30b890dde2e185c7087e10745278a5706ee27441b98a3b034e128c52984fb149a15dc47091008947295c1b985eb0bfa1dcc251873d0b9d107620e837314ae17ac2fe85cd0e7a13bc2e745cd8cee173220ec1a9034e10722e7c37314760ddc4e881a72982427c82e811f0d4d173600d80230135171e0d58023035a1716714835a887f170c21f8103034e08cc32945c38b8606a40d581ad034e0d6c6da89628b8316045728a7d0e162b1a2c0c5c114ea1c1c53d443f9e7e10fc899448981de098221fc3730352006c01181a712c60ecc44c89790b86042407e809b087e160418685c5091226022c0c581034e412c7eb84972069170e1b9896312f20ecc2e145c5863626d22e1c1a9034e160443581f104123d922e0c7090e1e2b122dcc97902522552244c1a9035a0e742444581836225a22bec30b0af35844add4577a21e20cc1b595af2b7d15ce0d481ad074a05643b1830689f7065c27d802d0036065c09d89a10ab2161c2fc85f30bd617f42d584db0b96144426284cb003915be2c385590b9513ee27d8979137a57cc4aa44fb8aa6065c4bc95d712aa26842c580230af204a4ade8835118e20842c587b90bf200a42e192fb098a132c37f8469133226442c283cb09a613ea2b6c19312b914e625e85ca8a2b13242e5450f8b16475c26194128a171ca4aac45078b5e4f1a282c01b005a06b40d382d305a21cc409e44f982ca1ee41c2913289df294c251ca3b0e12295a248c9b512f21c244de448f8b5a5132244c76305fd113622687e50ad215d48b183410d15113619e834922c615b4345444582ee1fda067c76905f902fe1d1821702ca0e041ad8297226202fc0678030888712b49f844418d7e1f9a21cc5b509664e1c5dd40f184ce55fc078441d9132283a0cfc19f02d510466fc8182880b1ed443943f9843e4d6a1fbc6a311d90f6e30b914a879b138c0a8853486a71da43b2807486a316843fe9420869b0d8c43085e8864320cc88795d2860b144c51c850e85fb16bc3ef42fb9066443ca90912322550be6b4591c285eb04a427c4065807207b4032889325650b962f68325052217bc2f1813485c7) (ReplayFast.packedGroup 6 0x431a3abc421082a428a3a9c8e7037116062a985808923442c4a284908e8b085cad3473d842e27b4390c0f904811c761de83bf10e51c5e1b88e2c8e27163ca6092d9023e2504a8386688e2319dc25f845e8df70c4c1878b748c872e041858ba289ff35246aa8d950e1e367a00ec6d10b1616b43dd91630f920cf48ea87330e4213fc9ce86430d0e0072368c58b0da257741f546d18b16458c3e4833d06fe187490a939c8d4f0e3c1b2890907621dfc3c293d32cbd1a7e35988ec8d230a44b19468b86222e62341c0ef04c917ae5bb8aff02522eaa26ec6fd09ba15ac2bd848d2701002600485ea8afb00242be414f8012053a124c00904910a9e00482a6888b0024222435380120d4a172c00905c905ae004816a8173002405c40c38012030a33cc0091ca9080e00482028ccb0024b2c41dd801207720eac00903a9074e00481d282ab00240aa41d1801207420e3c009038d06ce00481b2831b00240c64177801205da0a1c009028504d60048134822f002408b41058012041207fc00901fd03ee00480fa81ef002407b40a18012028204ac00901290246004809080fb002403e4075801201d2018c009006101be037926a8ca72e1c5a4826d16bd18e6014857b2b0518ce0ff8f80803707cc7b84009803618cc004401b9312258c13b801a8c67088c00d41ef8a8a167c25793ed0f8907b681781ef20f207b47d241ef840e07bc7bf4631916a44021f9c09d0c1e0fca316c09d07e517f63498080886f10dc833903f03da3e2a0cfc587033d17e69f694208be7136c2a585348bd7074c2c980a12ab1178694796668b874ffc0f087de8b0316ac31845578806492a28ac10f00d21fa214bc297288d0c7e3ab82990601000e3d580030f6108e630b87c8833f155c28a414f82d202541aa40bf874651dc10b826103b20f1c05f9177033e1604351857d029e0d541ad83750472064c18f8b4315e62d045998b2f167615b61c785a12bf50c7e11c8193074651dc10b826103b216041e3814f06aa0d6c05f819f0afa3bc44f68b4106ea2ccc5798b2f1676167c59e835d190e57cc88088e1221e5844a789321271a2cdc59c86ff2b2908e61d19477042e09840ec8581078e053c1aa835b06ea2ccc11c83a328ee15f45878b41074651dc10b826103b216041e3814f06aa0d6c1ae80bf033e0c7c4f685c30ada051c180875d167d15b61c6856d0bd60aac2f08ca28bd70e3464f85e18b4e194c208456d871a168c87d8411107e15b4ad78ca08b870e345ff8bfd05561d742d38bfb060215b4a75431f874651dc10b826103b20f1c05f8af3074651dc10b826122ee067c0ec85810d462d0c1c682dd29ba50fc9dc894f2bde20c444588451426285c97295210bd2383c04e810f007a0c7c03492de847308e458783a328ee085c13081d90b020f1c0a7835506b60d7405f9177033e1a8c2be838d25ae170c2f08ca71426285c5fb85a90fb653749dc894f106224dc88c88451e12043c707806904b117861c687090632498c2ff888b2c02300a2e1cca519ce563cafb45c1847e16e6990848a84730e8ca3b821704c207642c083c7029e0d541ad83751665053e1d1821728ee09840ec83c7017e2bcc10b83a328ee15f48bb86a304c207641e380bf0156160404a816906b60d741ba85b913da170411c92e52c2220c44a4814f0b4a169c2cf8c3d032633720a7cb43074658043ea87db0e8e0e3c180814f1865170665c8c0119ce05c41c795168b730e8ca3b821704c207641e380cd015602fc2be8b410b722cf43498b368b7353545794581867e0a5c04a91308afb0e8c10b826103b21ee41c18573012a15de0b495ce8ae70e0c898419f86f6067a2b6c83f2216443c46f95eb0dc216f20d5c1ab22590bbe1af82ee83a30c940e840298b1e00a2285c5870b7114162c8850a879b16c41e644fb86ea54ca220c3ab088105e62298178836b0d240da40538c36014a27cc36d287113d61b895d289130e8c6cb4135874604d21abc61b1b510bbe18582ee83a30e8c0e8418d864a063215ac001056906d61ab81b4854f16bc8d683f906a509262d7824885430a6437e424986a61f8a0d6d12d01aa0ce40d5d389047d06a610b93a4834f29042dd413d87064faa00dc96900360dd4b29401b827a25a40d581a72ca608fc881835d07060e044c489790156255400d838b2a7a26f40b080ab0352069c3da92e5106220ec4a192d905420a9c4418249049603e47ea401b92aa069c53381ad25ca297c41d801b12861f1453143458f72577a11dc34511d904f609e8969035206ac0d3898906ea08ec405413d92d206ac0d381c912aa0d8c2448963027a2572161c3ab06b508ee07c823a835b0d8c2be413d834e06ac0e4827d035206b41c682c30f7604f41d589e104c2169c06c818522161b444458add07620e0c0f881fd1ce20d6a161c4f5034e13e44f4926305862234b088aea83930e040e444f98352069c18881f103fa0c5c5438e731ce2447453f44f58352069c26481f103fa40c2264c62d24c5124692e8e0e84ab1d2c12a43f3807e18ca1bbc0ab2a790b160f4820120f504f60d481ab02790b0e1c1935683c704a418c834c827b0eac2e1402d8e1a1c142f0402386e20c441d8401b8ae6078c00d802d0046152c09e82c30922154c2a585c10bd617f439d9010858725544de80230a96154c16183090bd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fee001879502c20efc1de87b70b42159a150c7a90ce20a8403a44a5894a2b7a3aac75f0eaa01d23fbc3232aa10a1e0018161077e0ef414347ef851a0c3c8a447e98d6e11323cdd45509b616cc778879b0a691f7e3b684408ba71ddc89545438702174a001c0030f2914362d880ff0311000e0018956833312cc2a181990d4652a45344003800614323cbc95f0b421f649e4874713061e5cb0147d5934615044db46dd9516271a001c0030db91e161fd80a08a87440445b87848007150c3da853d077e0ef40b185a3117e222c46f89370faa0234a7895eb0ee216f418486ff0dc226bc4db87b1000619dc4c947d5832a262a3dfc6772d251e762c984db0f39033e35d80ce8f7b0e143e747b38b5e136c1d680ff28aa0624b01879b8a7615349cd46dd92ae1b743cd89be8f3b1534289479ba85e255a3ccc389034d1b763ca86dd0a851e5e0ac895e896f2a2c54b44a58eb616bc0068ad507760ef4a26805b273e29a425b86a31412167c07184a5100206123cac00d13511e161dd83bd0b3e127a3c1c3bf077a058c2d193128eff1aec02d47619df6148479346dd8b461b72075d39f0a4a14bc86140e781d6039c01846dd82c60ef41df87b52625150e0c5895e8a1b50bc4df43b987720efc1de8edf1db64c4a27bd12d0a1a4cd2006c19b001906661cb8198894350fc219c4991c1d0036006898a8787119403a4287a5ea5482044c11b1305007688788332a420f0c96c400d801a264c0c9895f0efe0a1c2508089135e130c00e854309ed0226250853d050e02244e384c5114210cc4df44a1850e128426284f68be716ac2f944f78a16268a250c287003a1e541b185a7071a058c4df84f70f7220fc44691c3094225cc4d7848f0f9e271c1bf95f712f51286414827b07620c2418c8275137e260c4b5897b12e60e0c0b544338f6a058c1df83bd0f2e1e0a00ec9b7003a266c26285890866271c2a986d28867065c4ab819312be10cc4d785a90f6e00744cd84c502c20efc1de815d12e61b744df8885117e25044488831094217a236ed21125f61b46375871b022d1286701952125ca4b6411982a9015625ac99b897a886700344c9808989620222215d33f12f5015602a9112850f00744cd40898b4a0eec1de8286803b00744d78193011216b4a2684b70866257c4b984a90331022600e89af0326271c00689930952169425088af115a0ee41de847b0156065c267808902c2058c4e540898f6e0efc1de888510e6253c41f895f1c1e03641dc83bb287e1a8c374810b0ca2022421544a18f6e0efc1de84a10f6e0efc1de85a5032e22fc0b089ca87db0fb41f58015267512de1c5838d13e112860b185a9117d007600e816d0efd00760068993096e1d842d3801c886700344c9401d8ec205f4235801d02c60efc1dd83bd0866172478b442d8f6e0efc1de85a50859066607184a0803b1b744cd86d1137e00743cc85a70f0900761c692d70332169c00e41998f9a0ebcaeb832c803b228408081090f3600341dc80070776007476f90a321123e4c7ef917903323874835479b86865002368c5a70f36058c00683b9077e0eec1de89bf1142129c3688edf086722fc43988af117210cc24f479b8f0a1e663db89c68f0b058c1df83bd110a22fc4a788af086650fc4e346dd801a1b7400687850d261ed454e879782c60efc1dd83bd0b4e12c443988b90daa127a3c2c163077e0ef43c1c5a728211b761dc83bd13f627fc4e584b70db91d860c9895e801b064c006471382b21db4b0142f58e160bd232fc29129f517561ee84790e25152605595c089970e3c1b2834d078617fa23cc6ff294100364af800d0aa211e426588a089430eec1de85a70942061223cc479138d143e87c807488f315440cd800d08f2266caf387b702c60efc1de85a9117e20c428789af131609ec4b5450f8f9e143c1ae80ab02e21dfa23cc00d0b521edc0b183bf077a1dfca0f88bf0baa25aa219c3b9077a1b5436d8478850f568c35488ba8333058c1df83bd0ace211c0c1408d86ca498a006c5a7137e066400687970ec21dc44db400d937e06643cb89c7001a1e144db400d8f2e0a1c20085b50ee6152446888cf102223fc1c68163001a1e0c4d7400d8ee610041dc800d000e175c2e883bb0d9e19dc32f90b3218e10cc0468fa6850f0e341b287b502c60efc1de85a7080a22fc4a489371e1226dc3b089c70f06509489589af0e8e1bfc14345398b1214e23cbc19b13151e163da8163077e0ef445f8873126e2524a788777240d1dc61b287b502c60efc1de88bf111624dc931858d8f0a53c2216d3d127f1067e3498e02833315440b189bf0b1a26dc216898b0332268c2d38770833316ac1dc83bd0a16067c25384bd033226bc4cd89570dbb1a4c36e442d87720eec3ca90af2186268c216850a8f2b0ee41df870723d23c223c1c7b5077e0ef44429411129e1b543ed458d8ec2271c2d585510b1a132c2e5458d8b521ed42a88163077e0ef42c4858d0ace22144cd895710762504265819b131657acb2a847521a11d86a2883ab0ec225ca3bfc19712ad1dee1b2838d2d1d1de61c294008ee30ee41df83bd0f6a1c1c9e788c089ef0ef41df8405137e162c46283b909ee1bfc385959f12f51d861de81630ec2169c1df84048ec320fc8e1406585da01922b2c1750aca050211bc23705691d5e3ab90b30812) (ReplayFast.packedGroup 6 0x5612462c5af2869230e26d854f28fd1f7e2d787de9183153c26d85af0eb6141c17e91210a6122ee2a7960310bf153c3af885e81a70f9c069848a914b148445248b99ab2304c08d8d3a916f23844748805102122be3058010915b05a4ab742c38f76085c16148ab871a5782454c21b04812296a2a939b1de1070e0e180a491472db444fc54116cd029e34380a68c87227c3218b86913f190c44a489782b6054c018489597260c645b94893a08e2202444c4990b79197e1c788df293e23a212bc3250cbd085612b80a304291e762b5933c8df751ac90f879c8c871bec3214885869e4db2440c291060d21f623380a090db0004a85486b972e0c2c5c248638716589233ad421179519be337867500e91d5e8448f8b08124232236c75708d92186a3d93dc90bf136c0e9875510a30f94b5944e189c21bf201bc35f006d21365ee854117951dee3bd8945240e442c87d94f12bd60234379860b2b2e0042424cc610a82318a423c30b0e1e184a0f0d3ff03c21a72421c6bf295120f61fd8456904f1c243878bc68c6718cc818482582ee3c120a0c021002a0502410c1170dd51d1611c86ee89bf0e0c3a2886e889b1afc226944d0ad257740a192c08027053491a8012825f137c09747198e32046a021c8e906be010a14dd141053520461b295af24c5192e47088e92b5e192a400c36902e11fee89b941a8ff30f8424547838f061f523fac5bd22ae23723f6c8332ce51f5e41e91c2842b08543eb47958b4a539228ac75111ae1e52001c0030a2900b6001802c84b3000c12c424580060912009c00300251f6600187f88023000c00847d78006230a3eac00311a91e5e001891c8f2b000c469478380061fd23b8c0030fd90f1e88591c281e30ea40b3837b042e4d7c99b9493078e034c08b94c501e11d862c484bd0aba1b4a388c3dd0ab61c423acc0d5047d1c761b58c8688f311e48954713852247c21dec32307791b764a287d68dab1664a2246698c7a1bb21e2c7590789177e2d386ad01c6470c40084428bbb4f5c8ab85c68bb712ac2ebc6b32c6d174636a96368b1b12cc35496368acf46ec35344b7896621fa06dc06901b60efe419910f077d12961cb84b30867038c42c442d9116237c49b83b10b1a16ea215c8dd22ae17621dfc00306e254840b8937f021e00f49a442eb87361edc0b1910b128a0bac44143bd86e60a441ddd1f100190ee61b293cb107220a21a1c3c722390cd64188937050f0f64701412f825e560a0ccc89d251102261cd953d23525952007c0030e1201a489494c11282043c0928803029a4b94952882a801b20fc4a492072b321d1c0a385fa800f163c06183e70cd1000e143853d085a001c0cc87130f2a0cd400680030b3e003c2de88e9100a02244c5400f8f2a167c25984ab03320a1c3ca83350a8a26bc4cd899301f6003c4df41998f2a0a1c0cc87d4866b06644db42a986a61eca143c7950b3e10b400380030f2a05841df83bb077a4c4c3b0939e801f1ed4001879502c20efc1de93130a7a003a0ccc42d2c12001a0b7c83111be24dc97294f70b79003e00187b50f2a05841df83bd117e0a1c41888df126e047c97285bd25b202ac25386ff2819001e003895e801b001c0c8895e800f1e54006800706861e0a003c7950b46000c0b083bf077a003c0cc87b506e2159c442871d1076250447092d90f8e05bc00383351521066600782a9001a1e54564854103322b9a1a1c7b5137d066625b81990949003e00787b50771003e0018161077a0efc3ca85a3110a25041a1800f0dfe4b641dcc00d137d0d0e3ca85a3001a047c14389be801f000c006842b00061e542d183bd077e05842b3883b02e202ac29e96650e3a23842de84a7110a2504006919f001e380c2ec8ab6801f000c3ca85a3077a0efc0b08567107605c438e88e10b7a11d44cd4007800605841de83bf0f2a168c442894125b21c7447085bd0ace20ec0b88475223220142ef85dd000e175c2e885db071a0ec43b8800e855300343ca85a30552000c0b083bf077a2bb43da8371050e159c442871d0f06047c41d894111c214f40b892d90b7a02aca7b86ff02de129c55e940d159905b62d784db0b221ee43e491630e660cf41a1824928f21f92006c3b9075e05f4001816d001a06721dcc3b90b2251144c5442d8552271a1dcc7950b4605f4154800302da00341dd842d0f060ee47938efb085e067436e855e885b05f4001816d001a067419ac2a90f2a1b743ea42a98552000c219833523721e5c215c371137d0cd61df83bd0f2a000ca3689490b420cd43ec874708660aa43db8161262614f43fd883b134656f429f897b13260ca4444842d135d0cd621982a90ff620ec001833507360e641ca895f12e6260c1938797134656f40ac876308551e5e00187950ff620ec0b880ab2232047c21982a90b420efc1de946d11c216f425387b702c24c4c29e8885128246e44df92d929ee1bfca06899a8867000c3ca83bf077a1edc0b085a1262614f43fd883b28da23843ea89b70a8a264c26d8433066a446408f95830bb2266a219c0030f2a0efc1de87b702c2168498989b728da23843ea85bd0a7a20fc4a487db08661e5a404c7312aed0aa64c587950b42000c1df83bd28da23842de84a712920e3c3ed86db0d461bac4d7400f85520f6400741dd86f20772403c6730ddd1ff62c8807d0f91)) (q (ReplayFast.packedGroup 6 0xebc3a948c186be23022bcc38d11a5137e79c84de87b71e4c1ed42e587460b921c8c3630af109561c8825484570db4115432186e20c822ffc3630bfd10461c6841090ab0dc442a40238712008a0b5c37b02d520e61c48b90883b0d841af836316b62e1420e8b0c83a720e49e441338266074a4d1c49111bd26760718e988f971fa43e5499986ca069a099c4ab02651f2e1bf80f70f95074e0e985d78bae2d924c8c363034d1fce5db87cd16f1141e2d094cb0fb505b60b6805a83a704cc2558b9a82db1dfc35b81d2826705b4283899d026626445b78b7116260e3c2d096371a2658842de88df11c223a4885910f100a060c034877a883b032420e92a28f074b6437992e51c0602c4057868f0d321e0a1e8c0c928310f3e1e883cf0f0510763f9841c8fab0a5c05c4507826626644c8899d071a168c2de88df2216060c0a388e9100a23848878b6516de0d94895808d26fe1bfc1848b6b13462db43ad85070efe4b5c17e87a90faa1adc338951f00e9268e04689a1863a2cb24cec1331332038cb10499982da2664589499b8b3e321a4ccc13302da09c4587499584da2c424c8c16d0c8f16d44c9443184ea2c8a0adc37b06621fb2099cb6102da2642043c165074e1db42d794ef0f760a447d08133025a10c4043864702b622024c9d42f0339264658c898d872e10ca4c5c27503cd26261368b5893032e6c5d287f5169525d67f1824f20e1211e5b68b5f0e9645720f3c26d16a905b60f38b6503ce05b42ebc271166d079e0b681e70316175a3eacb6f16ce2d744238b5e8baf175c4ba8af712de2dc45b781610b3e11843db96371a26176435786b111be238445f8833221e1bdc87e95eb29e2044c34c84ed0fa9175e2eb8981168a2bdc3be8b6e930309b45ac8af50d5a58245ab45d7ac12175a4bdcaf716de23360cf8b6a91730c243f645d78bae1e0657b8b6d0d5a2dba2ebc38b0b3e176446f91690f0223a440285d717b62c245c98023167d175e2cf85d911be45a43c088e9100a0e2c470910f119a57841388927101e22e43568af883cf062c0f3816d12f62d942eb8bc092f7079c0b6897b1302167c2ec898591c220cc4c1cb4525d62bda4c0c5db12fb09b45ad497b8706079c0b6859f0bb2237c47088e9106620144ba8af716e205841b190fd2caa1edc1c78d13076202ac3a3830904820844441829f05c22d74a7c8b5e92eb176c4b9c271168524d65b595a316e121e613a8bd883cf21e41d6960902da24d43f492d70492079c34f8643065a419c848810102123f740f8824f192124d649a8b64828b0514474493584ea2eea43cc16d285e25d42cf85d911be45a43c081e711d2201443c83ad2c1225cc3f4939f239609243a386a3126a1a7c06c8643065a3bc483381470ca6093c1788b5c92eb167c2ec88df22d21e044748805285e58240b6897512e725cc57b8b5f02362db24bac8cd075a1fa411f886f0c3e09224b9c97512e625e613a8bd492eb09d45c849738236219613a8b068fab21943ea48cd875a031405d80f90a19203e1bd823f048206ec0de821904360aa23c0c5b129de553435189728d3f0dfca94416d83162e6c5b08afd02da2e943568ba32c121a7a356c7b502c211842cf880f0bb2237c47088bf1066443c97295210f8a4b64058811302561c043c0416d96c205b434fcba70c230e6434f4443899a18420b6cafd1736167c2ec88e110664bac5a5838302da2d842cf85d911c220cc9758b4b17421ab446f916908860364778815102ae0254454d39f23961da4454416d91a22dd40b688cc92e7036449a43b78b420eda4b8cb870e962e8a4b6cb6d06262d7a4b5d51f0e5e01d24b4cd0102e1160e2c1954e860716bca77876d06051e6e0ac876d0f3504ee09d8159261e55324b2d07703d2414a0f8c1f120ce07cc7c541f1841207c24b1c5af25ae170a4b0c4490915019631b806492bf08340f9907a92bb08340ff905692b33e7c86090d512af08349cb49558d6e24ca4a6c927167d1b7e36f90d692770f8422c4939a1b23f24b1690d4926b167c9f8493387420922496d463195d09a63648e2504d124ae3f78bc48607097c181480d8f7620321fecbdd16da0ff45ea492795e62d049ea8b3891f7136c47d4925ac462cfa490c56924b5247e2d794ee923b117422b861923c5242e4858c0c922b013c0258510915322a4363491398a631243e28c5092232c4c9038b709217303c3e28c0a852f054c14b49078b5e249c8b896169203212c29a48ffab9a090247ecbc517ae2dfcaf98b0690974d842984169907e442c419910f11be212a08cc16902311d0e8e2874291f32d9c5ae8b7106a22dba14dcfa303e641da03fcb670a7e2d8a010c39f06ea484c4058021228244fc937807e80430e7c10b95712426008414d41f183e23e0247bcb1311eb0ff459148f1a0e207cc7cf48ef83b2056c8d048eb8b422ca2460c36b06d2306a427c53f14e1074e0e988c08e570dc44a4884f129d188e39586231241239e2d7944c8c4756748e743eb87d6188a472c56b27051ec639786710f61235e10d80748c3b086caa143eb87d618749b948d58e722142042c4db0a62021492748c18a9e1d6c3d386771181234e1c7838918bd15862b085c691a316c41d687e3239654ac35b8352919f165410148cdab7a2e72464c5a11e8e57da407d3d50a82203a228d57708a2) (q (ReplayFast.packedGroup 6 0x6545864251a20a4b92099c36f0bb9014e0298b6504a2014c09983fd0867064458e43fd872e10e421943f7864e34543b187ab06ba52ea1f1c19516010e761b9819506460a448f88be684a3014c5b28133032204cc0298251178216bc8db8955163a263425384af0dde19cc5d4425182660644029825085371acc25788ec84a3057458e40538956014a053c26f17ad01ce5ab854116a1014e099819504a2029c0398053026606446278c5317ca0dc44cd42518266065409982511516029c039805303220a6c47585bc8537238488788f50f0d09460998195014e01cc029813303222c8c128823b15e1094663a8bed0d26167c38b423b8d5a2c9a053c13300a601cc4c684d080e701cc0298133014e08ec14d40a78266014c039823b099a029c54583f707f9029e099805300e608ec053861103220e7429e84cd2c4e2ca426d85af074246dc4aa89070ce60f8c4ba80fd08bd029e09981950266014c039823b11a60e742df88e1221e13342da90d11e323c5412881910a9a166c29985af07421f8c28e85850b86029c4ba453398ee31e45f893d518d50e760c8839d238e2ca211dc443131a06543c04073826608ec039829a83bf1aa45b540738266014c039823b03be13465b781950b4616f4470910f119a2bda0efc1df0537064458941df95162dc42d185bd11c2237c885839b22ba56643a3814703be14f403f879d16de0c8414d41df8b4616f446f82bf2216383cacc8069073623b447086cf15160ebc5b781df0a9e23e41b9832915420d1c8f8829b832a2bda0efd0d103be042414d42bf873a0c9c68a833f277108ee0998073057e2a2c11d861107f908ee29e817d0b4616f446f910b0476227a25ac74729c50afe0998073057e2a2c46983fd83222ca215fc17d026601cc54585330b7e237c885889e80e704cc03984d100e6263424f423b8b420e648ae85bd10b21d1c46f80d9221608ecacc8113a2f25932039c13300e6014c08983fd0322065458984b506e616fc470883316de0afc5b885af074246dca9787e312aa4adc4c181bd291a5844081810711e22fd225ac6e50dea12d2372c19510321b9237ac2bf16e10ff608985bf11c2443c419813300e6014c37a88d307fa0dcc0c88b290b5e0e848db81952a5e1f8c4aa92b7105e523458888dd25d62fba417c0f9020e25d21fec6f511a616fc470910f07fa20640c88b2711ba2c4240cc375065e54ba237c23f020e1bba1fec5bf11c2443c0c883fc822716fc470910f106604cc03986cf00a60ebc4118195103212d448581630b464bac5b78e032a424b9496c87b508de044c43948198322208c96b85bf11c2443c46f89450dea4f8c1fe46f58b7e0f1c46f4533934616fa268c191050912d62df88e1221e064448943fd98ee31e43e28c54857f0e6c4234285964a151458d4113850a13b437a811310e2219a039c1330b6a064441780730a7a0af424f83fd096a077c26d85af236e051c452853280e7206409985af105e170c2df88e1221e16d40c88053032a01cc42582bf09a225d407e88f0909716d41cb885901b2212a417c13325ae20ba452d39b109713444ba48198266014c0ca8191103216fc46f910b238601ca40cc5bf11c2443c47b878797e231e40cf8c72896b12d42a28b1b0f0e2e2225acb250f0e2e4a15fcc3b17c2067c61b42b995ea067c5ac425396aa23745eb40738b7e2384887897a80a704cc1bc82b904a646e415f853d00e612d468a968303be3ce40ca85eb027e3fc40f481f503e63fbc80680531ebd01ce03982b90266094c8dc82bf135201fc1cc88ed0d4645743a3853d114a5114373856b0ad2212c3ce42bf8266229415c80731032129c25a8bb50322312c15f481984a604cc15c80730b7e237c8858191032a206444f88d38b7e237c427c94527c520665b891b90b423ce45b18b6716ba213c57b46e5930a16fa129c2b904a604cc50f82bc893f2d8c2a28b6c84a712ac4698133114a0ae42da8253143e157a129c5bf11be45a48688101020e04247f38fcd1f46094c01a90e70dca4394870859f08c2206424f48d38266229415c807316e2064436783af143e16fc46f89450b6a157c868810102123f9c4698fa300c20a6c8bc849d21850a6e14d91f320ed26a65da853f179526962da96a887fb0ff430889a487fb0ff45b149a5976a0ff62a283fc914b01cc417813287ef0e641fb8250857312ac15c42bf81ae4ea215cc0730572229422182be84a3094486c42b980e604cc41789a506f2064415c859122c5269609984cd032201cc2df89a511bd094612882530dda41c46e78fe2934b2514885889f01ae234e9d4943f07322c4a44fcb7123862ca2417c191057f0afc46f859f0bb10afe4a2910b057e470c344d3e316510afe5898b6b25322dc215ec82f176215045d54073895604cc96b83a1288a15ac54585af143e16d4039855f120e46dc2da855f02660ebc0c882b921a241dc26886e502021b3c87093271fcd01ce03981328573167cb1385bd11be442c46991c3113d01ce15c85af07421f8c3b294450ae246dc50f8a8b06f21ee42668072857316bc8db82b9100e255215cc5af07421f8c3b294450ae246dc50f8a8b06f21ee4039c2690bca1a24b4c874106b60af415f82b900e5234e59291c316d922960c8813290db148c45242cd859a21b2442c37b110912de2cf84b68ea7) (ReplayFast.packedGroup 6 0x239c59181991622080c59386d515462bc2101c0b300a605bc4738b230332077625b8b10833305bc02981c30166014c0b78a8b11ce06545788b23097208ec592416f81662ca42d08053095605bc2998195162216f444e8af082df014c05984ab1652168459385bd0fea2384588819506ea44ec57840b38166135c0b7843900a6077412987170332166434f962101b21c7436086c304051c762cc83ab0b5e46b41338769043e080a38bc16f0872168c2de88e9100a014ca29869f071a1c5c13d8b572bc22d1a38bcbd52bc22dfa34fcba1169609e459941998b4616f44708833070a1a7c0cc86f596961ab613e8b2a8d3f2bd413d8afc84a7168c2de88e1221e2604129827b159e2d622cdcba117aa2e4408d8b0683bb014c05984d702de07722b1ca65033905be545805308720eac2d785a30ac616f40b788e111c64b5c8db86d5143e0a0441987ff0fc61b0408a8309070a1d1c499869f0b36066458193f515f1166e57a8b49168e1fbc5a8416f8b7a2384887816e8ac7014c0e180530872065410b856328921b0449981bd2205158e2d185bd11c220cc1ba856316162e0c40080ab2299158e89d8b070e3a2be226bc05311ce02ca15cc11515fa20a457d411596ae4bac58440b3857202cc08a849d974e2f6415fc27d16850456059811511be251415c82bf283610765aa83fd974209dc59e438596aa4bac58342bf8166045446f8945287e1a8c8858e0f01b223a440282b900a61cb48bb833d148a2514a0d8b0717422e44acb85e8857302cc2d182b917b24a24470883307fa014c2d182b917b24a24470910f10660654586819f17be085c1ba839f226202ac4008b852906554215cc11511be014c4708833073e57e410b8945032a0ae49758b0704f22bca15cd41b16a905be12981950f020ae208ac5a3087216f2059c0b30b46014c08a816f174e12ac2de82bf11c22f7c41984df16b64baca178b0c857f168c2de87f511c223a45ad8805011a0c245328b0d102259d45c2416f8c8e12ac0b741dd94ca4c0a0b7c39b00a6168c2de88ed22ba216446f88e111d21d1c885910f100a5664034816f03ba26043bd8b59172a0d8432f41dd8b4616f41cd88ed22ba216446f910b2b3201a453288df22165664470910f106618bc0ee8afd130e2e945c381490f050776474880511c2443c46f877b172a2c2c1b1865e82df442cacc81470b461cb42bb9601130233d40ee41158166168c0b78115174e17645ee841d11d220149318227863a2d0a08ac16f00a602cc25582bf07361edc2d181630b6a16f48ae885911be2384474910b11622014acc8069033a02e44b8836124c6197c44a8b93053a1d2408a88830452089c99542bf857e12ac5ab8b4b073616d4476915d10b22324351874b01b22d1c5a48265070a067215fc0bb02f615cc05585a3073612ac2de915d11c225c4419965516121d2c57d416f8166168c029816f174e17645ee8bdf071a237c47088e906ca442c887880524c620a40c288dd06120c745cb80d9017e2d6a0b7c0530166168c15f87870956168c2da85bd02de02e446f42bf816612ac1cd85a300a616f4476915d10b2237c47088e92216443c402959900d205bc39689810ef62d620b7c39b10b2168c2de88df2216566403488e9100a2384887915d11da25c43bd8bdb0e962e52059c05301661d340ca816f09be575c1bc95ff278204fc15f8b0d170a2d6c5e58b43036204a47f742bf873e06543a682bf09560e6c2d185bd11da216447086a301b220cc2b1826525d645e424e8af90b362bca15fcaf5168e2d445a483692b3656f20b7c053032a168c0b78bdf161a1df45ad8375227623842ec416f80a606542d186f50f0e0e7c2d18b5915ea0dc40b79523057e2d22059c5a30e2e065429980b30bb22c3444e8b5a816714cc0ca879d09560e6c3db83792a660e7c0ca85a302c616f4476915d10b2237c47086a30c5e036488595f9106622c41329599043e4bac03486ad08c21abc06e8b0912a62c0c45f874b0e92135c1e7814d11b620ac05987708f3b0e6c1bc9533073e168c5ab8af5095617648ae88df11c21d2c88595f910662d241a7821f064606045a395bd16a11c5e2d187170bb22f7c470910f11ba2d6c1ba819522762c3238bc5a30e2e06543c3c4ab0f0316f43fa88e125fa2c2a38bc6f516b22d5c38b819515e91c5e4b3839f0b460dc40b7952322162d24acc8e0f2c02003c1918b468deb0e7c2d182172bf2237c2ec46e599ce21fc64546bd928a442cacc85f5028e53820eec3090ca906061cf81dd0d5a1af43b7830704ca051c0c046ad8f9a07740ed832e8393085c0e4438582ca0e141d1829124de16640ed8202886b035ca72429786c234620bdc0c90ae502e64a292070e8e50fc351910b2b32051c70780d90bea0e8c308960103b257e4a3483330682075414b80b902f615ac2b4879d0a76157c21e8435021518461d1859322162514afc85f5068208740ec80a10faa05ea2bbc325267d15c6192816a83871ee410b83831aba02961c183ab042e53140e1857106aa031488187d1014a06f439181c683870eac10b9337220603140de81c281771ee41d18217070615cc2be80c5017603b42bb80308bf356d4618459b83624122299c3792a660e7c10b886f2906569a0b7c37102dd1476afc95b689a314fc2fc44cd8a8a16da1fecb5b25d6)))) (q (q (ReplayFast.packedGroup 6 0x2d3c13a8b6507c62de499b80ab166e0c44a9e43e3abe60c2c2658bb685c30b8477843bd8bc61aec22243bb8522014c1bd813085a71afc169439da32a011c470838590660f621acc21d00610bce192871285c304043774267a3961aec35b939f10de23443fe86f904ce1d0211cc7e90d7e5134412856904721b9a169c9ed21ee2ab2166c6bb00e9099e30f861708dd09660d986710dde041ca4642538d7e48c4a6c41bd8d7e00aa0b7d4cf02ed02e602980b882ab21bca2287e901ee15a435d91b6828b0dd439e4131a21e20cca7a40b98f760dec9c58219074e0a440b394cf01720b643928739040a05dc35d9454817304e4098815501ce3bc2029c7bb06f64e2c10c83a70522059ca6781bd037605dc0aa945511263bc2021c0970215008e05c8043177605bc5cd805300462c0413d8a65169d008e02180530046514c5de80b9177605bc5cd92d71716051488040b980a6239c011c05300862f0405c802309be0b3205cc0530046010c0b78b9b177a094c0bd8b4f06c2099c021805303162c745de802302de2e6c1c785b50172096444588f32bc21fca129c043177a05bc5cd8b0106c6094c133c1d31715094e02989cf04a5008e021816f17360b4c021816f17362efc0e88bbd04ce2e2c1b285a105e6008c580818b163a197c2dd85bd2cd2129c5d486770dd21a8ca728311166d008e02182f3176e008c5a7805304ce2e2c0b78b9b177e0d941c785a10f6e058442a872b066a07dc2f4965f0fb62c7417086a32b520f4a179c04300462d3c0b78b9b177e07445de826717160d941c787b705e62c040c59567163a2de40b194c7006e0a34af5888b0452220a179c04302de2e6c5df81d1177a153c26d8023169e014c1338b8b071e168419a89452cbe1f6c3a386a303ee2c742d896030bc21a0a0fbc33506ca531c17582291c05008e0218bbf04ce2e2c2d0805303ee2edc179804302de2e6c42a8023166d07de021805303ee0bce5328b0083ef010c0b78b9b177e07445de854f09b6014c10b822304ce07dc58e83a90b6203bcaab85e104c107de021816f17362efc0e88bbd09ca1b3c1338b8b06ca168432f94c7232a16f4701912b094e12bc3058ba90a8e19dc46586e9120a245c35186a10ada07da169c58d17750ae615c8b4e84cf010c13382cd969e05bc5cd82b984ee2cda133c05300862efc0b78b9b14ca2c040e88bbd04ce2edcaf98b79050306341ac857084cf014c10b83a3008605bc5cd84db0a9e51fc58e95f929fe2cdc44581d90bd2053c18b818d16f107461b2838f0b422424353842d111a251488785d32cbd054e3b183a302ca0df419282e50522547c2bb88ef24de01d40a981d12ad2560401882d3043a0b320e9c1d31051096646f860311d102ee05d83b084a74c0c0b7c04302de2a2c1298bc082df05bc21c8195008609645a7825300a6064458e85a3178216bc5de816f17760e7c2de887f11c62efc3ff8a1f05022edc3f183090a821d1c3c78659166d096602182531602014c0c88b1d0b462f040b78375087216f4470913b03862efa129c19102de010c58e9299177505be0218433008605bc1298bbd095e110c5d4425380860f8c021805311ce2f040b781810a822edc1298a1f177d094e1cd85a10086265c1298b8b27c2503c3a5931d246603840a4825884a7265c16e800f077a2de211dc29106460eea007d129126e442cacc800f1c1d07769ef88e083030e6c1ff8e9882df06540b780530e9a239c0218bc116022de43db85a102c20da42de88e11066443c40095bd2d1202ac5db95d70a9e2efc70192d907ee0a8c5c5914d072a55945a7416f80a6239c1cf8043032a06445e085a1163a2ef4580839b02de2164476915d06f216f406c86a30e9654cc46f88e104ca099c5c5910b10660bcc10f882303022de4ade8bb682df010c58e839b0b462efc02985bd22ba23843a5910f17161f145bc88e111be0c8cb00839d18d1045629785230f4d010e25581dd0086014c1d480ef2aae055c0c581912a9a05bc129859f0bb223844748833100a0e14a298115057210ac1b0823a88572bd408d8b4885732bf45518b4a84a7014c0218217075203bcaab819982ae5534ab8416f82de06642cf85d911c220cc1c2858d161a2a8c5ad41dd8086014c1d480ef2aae055c0c581912a9a46440b7819903ba0d84129859f0bb21e0447088e92bae20cc40292eb15f62c342fb95b9006e1a8c1848af904ce0dfc1a7862284a70d842cf85d911c223a4419880504774bac15c41dd95ea2d245ad816106c60e242fb87b70b42344c2ec86a311c223a4133880504221954170833a8333085cab8416f974e2e1c57e859f0bee176435188e122ee20cc9758b4a817709ec41c40b389a622fa021c0bb033202cc591816f1632014c0ee8043014b09ec58840438f762c6405292d7162a2c5c2cf80430bb1077659180530b6a2c9c2b181dc833302ec4738052817702cc029816f0956066459485a1163216f446f88e1128a20cc05d8b2509be2c44975942f15e102ee9e48b1701762c44101c277161d066659485a1164e06642158b1083332c641b285a10332321c5914199963212ac0cc87730d9e088c1b285a112b6091c68996370b7a18bc47088e9221e201489587c70de61a64347879714ca21a44918af10506008c3a8419996322c942d085670b7905be059805302de) (q (ReplayFast.packedGroup 6 0x2c120bfcb5302f62e3c0058b9f17722c840bf8bd3046e2f440e18f3916f908de1b09676838705ec5cf8b5302fe2f4c00581c3285e2c120e1cb8f051a0c2c3db8389031b13e4aeb8bc282ff014c0058843004105ee029800b173e0084a148bd302f6059c59d817f09be06345e88b7d06ca169418b81bda9ca1a8c015417f967609dc5a9417b8042002c029942917a60e8c5cf8b21017e137c10b8bd105020d945be95f91676222c18b9262817f2d4c5cf82771675014e5b48b9f04e22cea005c02117722e7c0058053017e2f441b28563005606f435181c317a502fe029800b179e2e7c0bd8573160a02acb2a88311066442c44680bf164246440778bd30afa52d42f440bf82f62c141b180bf10522e3a05fc57d047203647078bd280a72e7c5a9805317a21df446e8b05128620140c58b21295e0232029cb9f16a6002c4c9919101de2f4c1c7954d296a4a040b5400b979e2e7c5b4838b001602fc5a9823717a20d940bf818b00a62c145e9837716fa0dec35993e30b4a099ea7288b9129105fe5e78b9f171e52d40bf86130e122df2029cbcf173e0d940c58b0506ee2df41dd837b052202e4029888d17860ec4a1183092a1d08de5cf800b017e2d4c1338bd303162c141b18b690d66070e2d294af29c905ae0c58b0480172e7c5b4838b179e2c8405f8b5300162f44306816b16f905fe5e78b9f06ca2e3ca5a88292c4a22345e1815b07a22c120b5c19d179e2e7c0649419178652bcb1240bf973e02461368b68804302fc0bf8bcd177205ac04891b91786070c5b4839f032a0644aff8aa1160a2c845c78b7d2b7a58541c988310b4e11f4885945316a6061406c8020838706445e685df164102460b5819102fe02fc0b58bb9164210745828bcf06f22f342ef84ad16d20e7c23e8b53042e070c5e9910901b2484c2be913f22822e3c89880910e9621ec0838f0f047a2df411b955088fb1a5c23e441d832a05ae0bf816b173d002e1c1800a87ff05dc3f3417f83360ffc0bf841c8bfb09bc5a545f783262bc20bfc17f17362d2c34b819715fa11f697580b5106e22cc23e45f386162bea2f0c31916ad1766acc8e0f240e043c06f874b0025174e0c98b248b3705745b045998e961c62038c3ef002e005403845798cb6195c59f457195fa2e740948b748a8f09f459a4227844e2f72275cb6113422db20dcc1b90ea648a418d8ba289730f8c596827d16c112764b68b6087ff507c05f43e384ea09cc59940bf87c62ee45e880bf07fe2d4c219c77d0857065458243ff87c62f445dc80bf03222c845e68693032a2c14a6a80ab229a177c5b443e3833602fa181c19715f902fe05f8432833f09ec5ac40bf833e02fc0b5cbcd04fa2cea05fc19f07c61eec05f8bbb06060aac5de85710856065c580860d16f205ac1ff442d821e09120b5c37b227605ac446830901190c0e2b88303085709ec5a7430386060ffe13a8b648607065c5808b8b06ca514c5de88290c1a10ac44640bf87c6067c21680bf06050dde38483190bfd0c0e0c983ff164502fe05f84eb02ff09ec35640bf8556065c05f84b904ea09f459640bf871a1eec05f8bd5160e18345bf911d02d60d541848376817f0e341b2937f126e250c13e910b100a0ec418480bf01b205fc0a38302885b0f8c0cf842d08de13ac5c8849d16d6151c1e3888a8a8f0d9468495b889d72d543be8197160d12760cb8b0728a62f542cd860d111a056c5bf442d86ca4dfc4a18805085a127226bc193162512760c98b172b7210e61888b0e885b09d413e8b2d12862014046842d06262cc2216d453167d10ae0ad8b78858705941c082c2833f2e7c5d0819715fa15dc5cd8371033e25044019119127e22cc49b869302c21ed408f85a708c212b4a0388bf0792134c2758b9d0b0e152c28843e387c610ac0cb8bd288570f8c215819717a110ae1f1842b032e2e7a215c42b07c610b40cb8bb8885b062c1c7827b06ca4dfc49b827504fa250c40283b1061210e40cb8b21085a2e3a21cc43909ae58040cb8b208873065c5b4442b87c6065c5e643e3893a0f8c21c85470855159e0c98b268a8f151c5cf8b9b15fa067c3be89371696159c2bbc1931631159e4a2872d28822d822a3c5470acd15c60c98b1c8acf09f459b454786ca4dfc49b89452b45135e26b819301de02fc5a944d783262da221cc3e317762f3421c846f83262c8a21ccbd7160e1df45aa8ba108de2dfc21c84b9888a2daa237c46f16d612e4248888a89730e3caf7943f102220fcb38446f8e5a222c59e8317011911161388b3c88731cb44458b3d0502023418e8bd487ef051c2f943e387c60fdc0c98bb887ef0f8c1fb819317a50fde1f183f703262f421fbc3f707c610e40c98b04887310e40cf8943100a17a40c994f28873064c5cf43f787c6064c5e643e387c60fdc5918b1907ff09f458743f787ee0ffc5c88b8704fa2cc21ffc3ff08672f5c215cba504fa2d021ffc49d07fe10b457e941b226e067a1ffcba1160e1df4044815d16aa02ac99b8b6a87ef0fdc1cd83ff17222bec5c38b9516e657bca0d43ff8b520ffc2158bcd085a2e7a1ffcba516162e0c1ff836306165392215c42b085a2dd43fd95f4885b0d94a638ace88572e845838b7f11fa0c2c26543ff8d522f5a1fbcba7161a2f645ef857910d617f21f1cbb917762efc5cd8bc116022e2c58e81f7071e) (ReplayFast.packedGroup 6 0xc54830847520c902e62d684cf074e476c3f287670ed61adc37795c300e902d61888b92815f002c0108053015e02e405a84d704e2044205ac197099e507c2d480b503962dbc5968b5f062205da0e5d41f047a0c24125837b02fe1bac351943f12921fb415c417f96820c445ca40b58b52065c267941f016a2dbc57b8b2d02ee0c5c5ae837b05e625240e540b5832e133ca0f82410612092c1bd80b506ca49fc895817f0dfe505408f90fd057102d6a0f80b48497058c1c787b704a60d9437586a3287e25244a78945108a383c125827106762bccaf28b2e84a72d0418b8b828483133c11ed41f016a06ee2d4817786ca10d205cc0af032e133c05c816f84a61bac37786b70ce2050c03a939d068e0cf41a495c9047a23fc0dd871f295a596c2b582d50f4a1b4a05cc97316e102be0cb84cf283e02e405785670ba6065c2fb80b1063a04460c98b0e81630e3c2f480812a7a223405584752c2202c41999321211d02be08880af02ba2db2057c38f0c1a04ac05784eb16ba54f405580b0815f16a41dc836524fe05fc89590fd0dfe047c0578309063a1d4c3488b30815f05fc97280ab0c1a0e3c05780b112ed04ae0ae8af682232dbc5ed89bb16162d0418e80ae817304ac2e9941f0256159c0cb85f709ae065ca0f838b06ee0f1408880ab2caa54f441d831d044e0c4c4a18b0f166202e4493411187160ddc1e2948d01620c741138313161e2cc49cf91cb0d6e05da058c37b06ee05841b287b52c4a17fca9e83b10e0202c444682411066056c10890fd05ba0442095c12b16da09c459f412ba83e065c12a838d060604ac05596552a7a20c41e384ea825718340b784eb16ba0234095828f82b622320b7c60d06ca0f14095815b111a20a41388b30825752341bd835505ba0a44095822723b60e9c0b7412b8c1a0d943da838d02c658942ff953d011a1c04058888d048220cc10890fd02230cec088828f0a1204aa1e2c271165d0c0e57b82b984e22bca12acb6f016b09c45a040af871e54f405880af0bd20d34445910b128a1762029c00b0042014c05a82b91735072e06b943e816b02d45a581cb174a1df418141cb8b1616042c584cf1746065c57e92eb106a231c8b28b750b56142c2e58b9d0a7a1544094870b09fa2e6205ac193099e123c05a8b5b1622065c57a836304aa2d641e28b570b56154c2c0850b0ad62d449458831126e4b9487e92d929ee072a1e2c38f16560c74b12808d16a200744464255816a162c26785ab0a16172c5a88551169a0f2c12a84a9215109568d586ee816b065c1e28255016a1df41e840b5832602d212ac1970b1616041e2825504ee2cfa12ac58b071e064c1e78af125d64a04418831922ca09521e7c58b0b5245941e743d184ee2bca1e7c38f06c2064c26783cf25d64a04418831904a90f3e57c95f70632223ca7287ff0b56142c35185cb16061bb429e870b146902d61c78b0b164e4bac05a9281011220c4184960117290f1624782f984ee2d0a177d5f71649095618486432c022c52129c6bb0789072e27990d081bf09ac59940538016064c00581970396037c029825196c208e65a28277165908de1368b4680a7014c0e1c26d0385072e5cd8b4f04da2d920e1c271165506f61368af4831b09b40ae8b5a82ff1244418416b84da2d5a029cb4b15fa014c9754155974a05165ac826d16dd037e58c80a3962209b4589402d97462d5c015c26d16d9002e010800b005600b42998bd1032a06445828b21028a34fc5e9402d801606445b48b21177200b45e8800b004200ac1ba80a316fa037c5e7819515422c141a491c3107e20cc12840df96422df40aa8b8f134e05ac5e9940f0e9625244a7931d1066443c42280df2b3205240ca8b0502f74f54122416b9642065458291c306e220fc4198171015652344aa943c82ab0dd4191819514ee2c145e987ed0019028e5b48b21014606545828a8b17a616a40aa846123861acc41f82f91066443c40084750f85055659085a90dfe1c3c5e1854f08c21acc48d82f90e8e12a43d386771759028e1b5829d179e028c5c7828d061e20645e982552b6d028e5e789a705ba4b5c5e9800f085500b65b4800b004200ac0c88b2101462df40aa8f3910462f4c5e7802d171d028e50f8bc30daa2c14ade8053878e20c2015c00b177200845a9802b01462df4029874d179e269c3e68191032a208c5e18b21160a2fa45c780b525d60e4c4738831106e20ec5e9910b128a22cc3db85a90e96566470787dd08c244340a4814b01ba1abc358849909aa0f3c23d40a380162ee4051805316a5028e00581910056002c01083792a662d4c59080a31a2a11345c78bd31ac60a343db819523722f0c18484f91609028e0058b5317722f3c0ca8b0525d620d443b8b3b2d32511437f85912baa50ea015c02b16a5014e2198bd0805b1d2c48d402b96d209ac59d400b977200845cf800b00a605ec5c7816b09be094c10b8bd117a600b45908167075216940518b7d26be0deca4981170055028e0168b2106ca0c2c0de402d86ca088c4d394c72bd653c4347802d16fa4cdc05580c901122c12016c365048e0c2c01b84c91116072c88582eb05de383c051874f0fe200b20b5c17b171e014c0058b9f177200845a9817f031a2df479c8bd10efa05aa0c6c18d17a2237488b8036831b0a34185919117a61edc1c4818b031a))) (q (ReplayFast.packedGroup 6 0x3d40b08d1b06221ad42cf83c70b7a047c20e8b6d06062d145b88b6f16ce1edc19a84e70e5622fc24984f08623346c1b188e9100a0c4220ec92916d9105e41983d1895e59ba1e3cd1b06c643f4419888d06230ec40adcb5f06222cb207ac15b01e90c5e1a9831682b7056c1e34313819a0dec454415b82b60f44067838b0046131c01184170b3e0f3c0c58b0b15f60c4c4cc4417831614f42a081b316050f460ad8023098e03140ad83cf00460e2c2cf832b0a7a15040d983c584da2d42195c363075e069c189865282b7008c0ad832b2bce262a195c02306560f140ad432b8046131c0ad87cd0b2a0dfc3dc897d04a60ebc19594630ca50cae3b983ca82b7056c43c81d10655056e0ad839100450f36127907682b709b45ad81d116b103d607a815b1e72033c4bc415b82b60f1a134d19308ca09a21ddcb07043309ec57a41c3898217520adc1c3031609641d780c5177a2f6c584859f095616f447083bb02b503161bd93eb043203142639335019a523430e96a70b660eb440783530a1a4dd418b80e7085e0f321e7c3ad2a9a247c3b6815911250f2e1368072836716cc3dd81672326119c23284db11aa0d4c3d98085079a04e4003416b898e04440d940f581ea05ac1e3c275088905ae0b58f3917ba3ce41e285db17790f16062837f019a165489684c727d6534c0d59525091a0d242bd811c82d725f40b5892904da176c5a740f581ea25ca1e1c5b10e62153c45d84db1012217c3d3815710a614c218bc50d01fe14ec27180e681eb0c5c07a818b0786176c58043c384ea2c1c1c8c37b06b7131c1a2d3eb0687086c133c6f10d9a18ec37740f5862e03d42d0836306f60e2c35982668677163c27a426784ce13c207ac0f50bb62efa07ac0f5065709d45eb40f5819a0decb5384c727d6122c062948d069e0d2410d821901fe14340738293288e4dd4163938904e233943aa855501e90c7e2ad8478862f062c0de898b062e09b45a785db16b50c5e1c584c704da167c5ac8b5b27c61acc39593a911da2d4429e84af0baa2d32183cb8303a22e1214bc365052d0c0e398957285f7131c06685c085e714f43c842e78f6a0cd404094032a790b76263922c85ab0e6c2d481630f6a1f6c2438949057308a419d42a781ba01a41df42998916467c1f283c285030cfc96e40978132025c01841ad835a067208ec167068a047410c80fe823b04740738188818b0314a4342558692086c12440af84aa02bc696827119b1095668e8d7704e632d205fc00b2bce02fa129d38b2a9a03e4077956c849716543e4871b0f9e0cf490887e90286551403a41e78fd21f3c3fe833d0d7619a43f040bf83ce02fa120c595098e484436887c8844f030c0d141e7ad1a002a0e5c7372aed06ee29e84ee834b0dfc3e741a3891612341f38467006105de2ca959f271e233c39a86c3054d048e39988508027048c009417386b6097418340cf819e1f2a082c6dd0d7902c618c961c815f09f413a8c92812b068c0d2888280a7047c0b9402f86e20dbc57a40278d56121a010c02103ce2e82010c2750bf9002e010819b00150086005802100a602bc0138b9b283e2e942478ba7099e064c0cb8b1915fa00bc0888b33016202541208b74812b2e1c91580948163507c5d2848f174e064c58c819715fa00bc2678111073616a40b187b507460a045ba84610dd61ae408b8105053257245ce95bd025220c493888bf028e134c18f86fd0f46173a04ac28d2856142c5ce402f974600bc5c3940f27c225240ad8b74805f085c1d1851d29fe2dd40ec814f0685009e247802f1782507c5df8193163a16a40138bbd077209545c5408995e60c5c57c402f8112133c0c980b1012a009c2d28177005e2c541408439162d00be0bb8317161d009e0cb84cf0b5200bc0dd83090396089c1bd87ed129220fca1f94250bea566470786a305ce1bb45988027041212647cf4227844e0c448c3422796620c5c5b941cb95f60c44579402f86ca04441d1802f06121bac351811729ba051c18f40958162022426781970326123c5948b43012a2d0c5cb831103962ca204ac5a7071a058c2308b0d06ca1ed408883a305022e1418b86eb0d72045c08282992b922f2c09f95bd0e1e04a4418883524e222fc43b814709a60acc183811d035e076404a823e83970e340cb8b0d099e0204046888d0886072a058c089099e04440cb941f016205fc11382418dd6547c08b422796162e0c19585530a162f2409f8743025219dc8d58ff71fea2ecc20b8ff28163507c0cb8b0b06c6064c593848f17be0a04129802f8e5a00ba044c48f283e133c0c981970482089c0448b2515e22c3c18e80b08113507c2478193032e09041138365099e16a412a833104960ae459f8b93298e0c4404483912bd611dc23a84cb2702421215cc3b901620c74598425587461cb4a7f888b03b202340a783430ea5089e5ee8b29161a0e341bb8b8506f644ec4468227011909065ef8bdb164e2c2c120838f06c61cb45a0888b063a0ec2125cb0907722bea120cbdf17b62c2c2cc8b94815f02bc2eb8b9a822319c437740af8016008402980af022108f60ae8ba6822315dc08881cd8b362e9a0e5c8330c4e5844972918d08ee42a20b7c37105f504462bb8197099e05bc2d6941f174a065c57e84cf16c22e8c59991c3107e20cc97280ab01722e1c19885c3039a) (q (ReplayFast.packedGroup 6 0x2f7a10dd56704350966149853d062508f6043820500fe032411e8397052614f44ce420584b20324043807f00521074102839106b60f2c26d858f08550d6e1be8a2106b60f2a102c02900fe021c0648259083a08141e584db0b1e2884215c313238614f441f826d15ea05bc5ac441d8b6a1f340d683cb87960c4e071945884b3032403f8313005209621e7c397133908161029302859f0d2419e93ea819300a403f8087019216d4167956703390b3e043802900fe0b3c06443c7963614fc58f42cf80520b3c03f434380524c0a167d3031632086c4ca4293aa3e1d6c3bf805b0d6e25ac03a86710f4d086e065837d128e131c9f5948d036608fc10d93f30aaa19dc16787550f59032612c80c8819f12fcabb83dd0e4a517428740c9a6060df458c80c9098e033c9f582050685033eb1380cf04da3112067c0cf163d08162d787bb06fa251c06584c702ca18749f596a7266a5234442835306920b3c26e82050d761f9a067c6b511c2443c784826d188d032606485b5035a2652064c7cd019e31944248635019e1acc6324087804600a403f80c905262e845918087125200848e1910b11162f5c046830906f6470c41f87ed160d021e014807f01920a4c5d08b2312520df44a3802117ae0df40ae91c317b2442c043888b17223424046429380fe09d414943c397c6015c5f74293805201fc2528b18835728840ce40278d2a0dbc01340c9805201fc981829300420324a0c81ab078609d48e1883f221e2f5c5e28f0917a90f0e064941906270e5cb0d899c83570df40118947019206aa149c431163108b64198012808f1b6c370848680230e341b285a30b7651648158047121e4ea4470865f00d21a6c88780110e0653c20e5c5a3008e16ec46f88e105d620cc11692e482971adc4b540ad80d210b488c403d8b46442c4a28185093250fa009c36d2cf602b488c803d002501fe5ae807f029600a45898a3d16e2168c19483731e722dbc0ca8af715420d1c8f8815b929220fc470943f1112383a03fc0290b6a0674014814b0526008c03f8b61072208e203fcb6129da2dbc0ad95670a7a01fc3ad877f00b619dc35b896b0f4d056e1b28b130b460e343b985bb1332516481588df11c201a44a2910f2bd653c4305815b16e224449d4865f0de600420add2d702b505ee04b810a82970c4c0ca802315ee052c24f88a308a2072c5b7414b95ee00a458985a316da0c4c1b985bb11c2052c5af8291064647c43e78b6e829700a458985a30b762384887883312de0e4c8158e990292052cb46817b16dd0c4e014802316c20a4c26381a516262dbc18985a3071a288457b83c309d626621e1c53d0baa127a189cb1316da2dbc5b385a306ca1772149c4b916d50966510930281ff09ec5a240f58b1e0f7426d957728ba2354392850e805303d4014819116c1039e1b780528053064401480f516e9031685790e120a6463c8614029805203d406240df95ea09bc58340c581be008c062831281bf06440c58afd16960db42cf80df1746008401180cf01ce2e942ee8b9c81bf064406f825907c62e8206fc19101be2d2a073c58f098e16cc3dd81672326119c0738019002a089a073c0ff1de20a4c073432b8212564a15bc8e1221e2532110c58f2326136c39c83e504420adc28b431f897e201a134cba5173a2d2cab18ba2805303d4014819103162bf2029c5a10bb900a607a802900a624a401140538b3e06445d393e3129e22d43e6961b0b7500a601180f500a600a40c88ba5174e131c1b893e31292443c4a788b50b3e16f42578b99063e1cac5ce4053805206445d393e3129e22d44a4910f174a0dc42cf8ba10d92583c25991b511b22e6c2db84c116965a149ee83c2805306445d18ba5174e0dc49f18949129e20cc88788b527aa44ac5ce86ff060e2e6413480230b1e00a41ee94b30af6014c28b4269974e4f8c4a788b504d10c1e2cf84af099909a68808ba082d706445d340f582d603d45ae416b81ea0c5c07a8269060e05ac07a859f0046094c1c58b8306c617745bd8773075e11443cd8b770c8615144c842a987ce0f94154430781ea09a4011836302d60e2c07a859f060e2e1435994e52c6e4ea42578541222a03ec5bd416b82d6008a129d39f0b2a131c12585cd03ce1be43a2874082d7094c07a8b8102d60c5e13a8b7e86231b1c322853084a7094c07a826983162be2129c0f504a62e142ed8b7884a703d41348253170a0e2c35993a92c6e14f425384af170617545bb426984da579c5a34253970a167c9f18b830e562dea0d9c0cd2ca25a9a07ac0f50622008c0c58af7034a094c1e783ad0f7616c43b983af02ce06cc8e5939f062609a43a38b6f078e1504383849d286d06ce5b781b30a823c24887844e8367094c2638b6f16ce0eb43dd85b102ce163c0d991930a7a1534436846508ce113c419910f21fa047ca7886ff22da0f9c1f2831684a7094c19587cd0856150420e432b96e207445b7425387222dc426385a1071e07445b787b906fe16543e6825316ce150419543118622008a215cd270b1a34aa188c18b01ea0c4457b43c79a4e34a425b8cea862303d418883c70856107635a841d11bd10ae21590fd023e10cc0d2842e88670c0cac2849e885f167c49a8b6f0e562d9a215c831083b251449a431181ea0f1c1c88310878f58245b6431181ea0c4412b8b6c8623) (ReplayFast.packedGroup 6 0xdec14e80570132020a1bdc05d098e0a7402b80ef0216031c041435d898e1bba1acc72f0e3e1e8408b86ec85a315aca0542578aaa51ca02ec05d2c1201b202ec06d04ae017215ac103037f0cac04d411589824a4422c80c582060b8a02ec18b00b901ae1ad817f04b60ad202ec06b00ba0a7402b80ef0752555caba9267043e31ec341405d80ba0a7402b806d00d60b443d380ef06521dcc1d4829d2a3e555c04181150ebe55d48bf834f068206d411e81bf07d20d640bf83cb01890b4602e82d100d50d6e4ae951c85a314f414e805701d603bc036832906120ea4aab8083022a1554aba834f068208f4168929107810b46236837a847b013462e417f92be546a02ec29d00ae01b403583290f460b2c16487a101de11ac1d4955702ae054404180c3065601741f083cb21c205ec1068fa282f7414c7f390e51f9a08cc1f9408381de0ea4aab815702a21434061835a80d7062c14e805701d60a7402b83a901de01acaab80ef0752055c0a880c306b61434ab8834f06825672035c29d00ae03bc1d4955702fe020c14e8057048e0ea4036877301de05fc3c9879f00d60a7402b80ef0752055c0a880c306b6143411e9683098205ea11ec32b03e101ae0be955700d6020e041851880d701ac08183cc82ff0a7402b80ef0752555c0368929047a45fc3d7853d0dfe0644168835d07862384887817f22562c2a168c06d053a015c11e808302a2030c1d480ef06b61434195917f0f5e155494782d082ff4b640bf43c38b7e16ec2d0839082ff2e945ef817f00490b4629e829d00ae03bc0368191075255d4085834f05a211b41e142d1a5224a4c168423d853a015c07783a9047a0a749428056847b01b4397829d00ae03bc1d4823d0f5e1d5410f8260847b0a7402b83a901de05440ab80c306b61434036872f125214f414e80572aea0d3c195823d021609fc25385bf11c247c45a043cfac9252aa1e6cfa321d6425c497907687975a144d2827d2d050f0e57f8b99176a009459a868b17110f0602c82d886f72bfc5cc802517690d661d4955702ae054429782a907c2116a16bc4bf063e2082154c3592ae10a266598cc7198a3c2465f427f98022ff425b8bf2848723c40e0406d832201b2113c4db02ce163c40684650551075e6638bf91986236463f41c1856e16fa09cd04b21523f2486a820104fd0396579911906da2caa036c023053a015c03684c701c9041e263837f2abe1cd4391811707f20994374864101ed039607783a92aae55340ab815101860d6c085850d009a012c19883c12ae101b60c583c300da0392075c37b019a44c2072c29d00ae03bc1d4817d048e008caab954d02ae0544061835b0a1a041c1a180e5066203ac297928f00d61fe415e406b9fce3f348759077048602740358637103e075a075c7f9057a03aa072c46b01de05f4123810909820af47f38fa300c20392083c023018616d4291810701861fe42af858f044d041e29e80230b6a129c08484c10b7e157c471858f02720f9c3ff916d00ba1bfc164868108da070476087911fba3efc84d908d0afe3e2a036c29d00da015a075cfe72186125c86840e5820e04247e68fa3013a00d4072881d102a1404872406d81de3bc49cf852f23961b041d4824700461494295835302ae0544235860111aa030c1ad850d00660fa40df806d057a130404b845680db4e7c778852502fa03ac7f38fcd215e414c036809d01ca20748b0881507ae155c05b828905ad0f0e0d28022872312cc5ec435b843a49321aac2c116110d0e26d917486272c8c102c20516210c4659391f115e10956aa380ac84430df44a340df83563182064cbc504f62d42053c0cd2965021e5ef8bcb161a4f545ee405780fe021c02b8023032a029c26380c92d1a037c26d858f079e14f4189815d23862c340b7883e81bf008c1e780df238205744d440c980460dcc3dd83a1151616bc8db952f0192258c4aa831f0dde186412a8583044109561cb85b5057a157c12a40a780fe029c0ae826f894a2f6206fc15d1099029e0118195014e03341aa80e301be16bc01183971d3214f418884db0b1e218413743118b460e5c0c284a5160e05a45e2426f89b616bc46a835306221a7206fc0232d1a0d0a053c0a700462a2cb46826f0b1e136c07183970b46061474c883f0a7a05bc06f40a780465a3405384a51a2d029e011968d014d09be1cb834304de01cc4ce426f81c60e5c2d18185221609bc19a8b0686870e5c071885904b312cc5eb4255879a3a6211ecf7311322b4cabe422d87862faa02bc08700fe00a4116805700462a2c194837315420d1c16791c1165208f429e83c70f621cc4a55423d8d6618d202bca8b004624a4593819506522ca459185f11292443c02b837316221fb4578422d810e01fc014822c81eb008c29e962701ea0a12116c22d047a0654011968d164e0954b13828508a22bc212ac8eb0b76237c4a28688847b008c263837307424b5c2d7952f2a0a46dc3f1830912aa1d1c18f86ef050a194430d86190916040c11e8c3918ce12bc0c7423d8f1e24c445a86b481cf2c445938b1f01ce2ca2116cb23043709cc5874205896e2c9a0e5c3710b463a6481585bb22b602b2043c087004506362d183710b76072c11688e082d30dc40b440c986f64fac066948d04a9021e1a18087040a086c11e80c900fe09640c6431382ba))))) (q (q (q (ReplayFast.packedGroup 6 0x41e3a6807881eb182c48793a90c5e1bcc342851481d330244948c0681bf0e8c0ec8880817b1afc37840a58b4216ec470910f00ba16d44848c4106de4f5c06f40938152041c07681d480d70a1425f80f48063008c05e85b5014a08840968a2101d2168c0688597012601ac14e80572a3e054c08a806d02722e845aa8b9106ca02a4065803102e62f643ad8d09082226640a3853d29be5aa20b9cbc50ee616d4008853d2d52130404b83fb091a1174232866e8273024c0528115096e1bd208acbd716b209ec5d2410987360f2a074c05d1646024c02e8204817b01742da819d014b0a7402b874d00d5024e03594ed053a015c02e806b26060dfc64e407980ba4c0a035c06b004501ce58c80a5164501b61c68393170d01ae039858f017a1a04035853d2c620d0c26d963506b64b54162406b853a015c2da805d00e628840ce80bd0d021fdc1cf83af048e01ac07e810302120b8ca81821f00f20b14074893307ca01b409c4079820601e40df406b80e6136c14e80570b6a0174510819d017a1a041cf8373076a163c03596070b5e1b043f189330e720f9446a85170a420b1c11e406b853a015c05e80730b6a0174510819d0d021fdc1cf8373076a024c07681011c8201ac074c681043a0fcc072c6df21a9024e14e8057017a01cc26d85b500ba28840ce86810fee0e7c1b983b50f9a163c08a85bf01d20394470928f1f46438446a9635221e430c049841503ad0456340858f094e042c063821d06b60714310861f2c71039626d86810f9a017414e80570b7e237c4708833221e03a49478115002a03941ad81c50c42187c163916c81cb251402e829d00ae0dec0728358822b4a3c340829d00ae55c40f285e301ca0d6c9488ad32c75039634087cd03ae0394236811f0a064a44b1740e98b7e237c4a2826502fe1a8cb3c837b287e1b941f940bd853a015c2da805d00e628840ce839f06e60b2c1da4073853a015c054805d0b6a01cc3fb819d02ca0df406880cb128e07540ec80ed0522010c1328005074649bc05492d7112e1b143b7817280e70a7402b80a90b6a0174039819d06fa251c0ea80cb017a05dc14e805701da017402182bd0b6a157c1988681212e438462b820b0b4616ec470910f051215e459e40bd853a015c05485b500ba01cc0ce837d128e075407680cb017a010c15e40bd853a015c05485b500ba01cc0ce837d128e075407680cb066216d4021855f0d02425c8708c5704160fcc36c84e9197609ec64540438982010a049c96501d2549c8704073853a015c0ca839f01520174049960702ee16bc1f086c10fc624cc3b280bd0a7a589c15e8073124a058c2d184c107be10b41c9817b2a22122c05580f9018e040c48e811507f64a3c29784b3055255c40fc8b0717ae511c108836d0f6a0cd4a6a811f110608c493882e9206105ee260845508564a3c08182e3058902f614e805701260f840bb819500ba16d405e855f0d020adc0bd90e0817b0a7402b839f012616bc3f187472c0e1b04499819502ee0f841b983b50612017426083df017a4a3ca4b95010216116405586512a22113c419910f045a168c2dd88e30ffe1e3c4a68115096636849728c2c822b412c0ff8f9e817b024c14e8057073e581c360893307be13042d787e30e8e06540bb8373076a0c2402e80bd0ca254441ed844f091620cc05580f9020608b413085a32c5e16ec08f88e3083a1ffc13f878f031e12cc61640bd81260a7402b839f2c0e1b0449983df098216bc3f1876507c25adc2154093853a015c0ca805d012614f4b138073109a041441888df126e0fa48808b0717ae598cb3e84f31789024e0ca85b50126157c34090e1017a178c1e1811502f707d410690772a023e8a05ec195017a03a408ac1c10dc60fca074c201041a414c9d78fa2817b0a7402b839f06e60ed402e85950fa20b241e6820120a5024e14e8057073e0dcc1da819500ba130404985e3227e0f0c1ef949b017a4a3c0f295012b42116467483572c5d02f605e826481270a7402b819500ba0fa40bd928f2a4e0454049810306b608740e04093853a015c02e819507d205eca93928f022a0e7c1b983b5098203a420080a9048603b407e8e4104be096c49d8939012607aa121d28f098202a40858097254e138c29b853b089224820bdc4c1017a09940bd9301020605fc121821d89660fca05ec0d901fa090c05e821d1d3105ee260846b04ca042c98082e3058a25840bd40e9828e48e407481c5209607040f4820120e2499c86a43e986e61f3a074c0e9205608761cd839309663592074c4b307d102f647585bb07d2237c4a2837b096623c2054c21d01d2119c05e80a8885f13048e4442d972212dc5ca441daa4244641b68b58845b443c419841d045910ae332852108bd10769728b2687e7338c4968cde87d331cc62d946318e10ade58785a3056e16ea1f0c6c30ed21a721e6d6790b76237c4a2837b020a2d0a1e5c393172d0f0e2f185e5119d0f0687c86c4859755dc165958486f730f42fc8c3686b357e45a142c5858a193a11ec46d06b62cd202ec05d004503c6ad988e0818b0f74260845480db12bc59a405d853a015c036805d0a9e0d0c041405d8046062c02e84c7053a015c07780f100da0ea41bd83c107860c941ac9503069e0d0411e809b2b42031416c43c38656026cad0963f2a6d0cae063832a8783) (ReplayFast.packedGroup 6 0x1761b8805c83b3126c07080dd117e1f6437b84d883af131c13341d58716071eaf091170f8907161cc87b7049903d61b280f483835a9c075817a837f1f5ca10404786ca168c02385d11c5904b62cf812c836b19dc12b40438aaa010a0d1c58f0345001e00a80068357131c0d9418d834a094a0bdc2fb05b905ce15e958c82b717b41de4057853a015a0a9c565027d00662c986fa800f0064003400fa7c2003a0a4cc9b01e601fa059c4af016504e6617826b00fd04de1b4812901e3168c07885ba824f0d9c0d88126826b580449b41318b4204c2099c0f7126d04c61c781a6825b12bc2684127861a57f2068c38901a102ce1cd87b702c223b42de885911be238424d80b302dd045e418883301ee59ba074c1610b7a23844748833100a43f40749654822b0e5c8e1828d1b35044e19088e0820f0e6414d40f7a216251425040f58cbe16f2079c39701c612bc42c403d806e00f444540d186c60a3406840edab5e1952074c3670f6e0e3c8e8865481bf517c88c40d186160b9a060d5bd106623842a0856105e902b6a168936814b09e45a04093926e250488588030306021e88587b502c6061404a80ac807b168c32f85bd071a00f2001c38d06e21ed42d181630b76516481588e100d220cc8878715223205c4056912b0f8e049c04e860b09da000c1df84051206118c23086a080f31afc375405da4664c7412a920680a7481cacc85f50e8e044a021d51f0eb652a407981c68063168c475402fac9219fa006c00d053a015c0758022801b00340114011810e2d62006c031053a015c05e8031001a24a402e829d00ae1d340218a210b1e004429e951f0606136c404811f11aa02940178b2917be2c345da85a3012500be26d85a100a601e401780c0814b045c148832505ca04d40da935a805f00bc2d080a501ce238432f832115f5030657e8b9901270c841e840799766105c03c4053964e2c6c578816f07a1010e008829d00ae030402189a900a600c414e8057001a1d3400880c100865a141b2815301a2024c2d180df0a7e2e3432f80e7895e16f206fc3650b462e2432f85bd094e12041f880cf8c321bba060c29d00ae041c00640a5969a2e240fb8afe8127014c006801100620a7402b874d00ba0f1c58f8b29163219dc25f85a1071e010c578872b0a0d014e006892900220a7402b874d00ba16d45e4853f01be2eca008c00d0b6a017414e80570e9a06ac018800d12520a7402b874d0ee60174421801102a6024c3da80a502c6168c03685bb2056238488780c1174e2d6c5cb829700a62662060c5a30b762384887806d11be058c3da80c106ca57aca78865f0e2a03d2060cb4b170e0dbc17582290f8d029658882031631024e5938b59174a2f7c5ca836100d7197c8ca4011802200bc03585a30b762384419910f0f8e024c58683d916b5024e2d185bb11be442c4708163005e1ed41cd80932b32383c38a8b4b173a2bf4034818c80d700bc5888b29073a2bc2008cb27174a024c5ef400d814a004429e8031053a015c26d80cf11aa0034b3586bf0b5e46b43b2876906a606d4aa1400d8062004429e80a5019e1f340068a2101822e8c074806a818315145cc81d117650036018829d00ae239c05287cd002214f40068bdb16ae2f741b7806b8f9a2f6c02e8b250b1e136c035910f02de44ac58486ff026e144a035c5a302b5003602e8031002201ac2a2829d00ae0e7c1b980a50f9a163c29e84db019e59ac5d98b4d06de03045c4829106460034b1a939102622bfa060c98f09ca0a7402b80c12a462bfc49b81372979033e26d88d50b1e033a052c011014a017415e829d00ae16d406fc19d008702a411080cb03aa03b402140a580620044052805d2c4e168c14e805711ce21340ca80df178e2f6c5848169005e1cacacc8e0f240e50fc0a380d90e8e1a8c24c93cd0bf616f41088b9305d6237a06fc29d00ae0e7c1b985a30a820b044cf8bc9018208ec07340c186e21d2ca919233263a20c405640a5857a12fc14e805706fe557c1e18723022e0fe4a9d80f6810f09dc5a0407996b2598c585401180620a7402b88e70b6a004402e81ab00f200443e680a502121f34272829d010e2f6c4d981cb032a2c22052c32305220a7402b83730b4616ec46f88e12c02443c5ef8b5b2cfa47c437f92191619021e3e684e5053a06542d185bb11c220cc084902b1d3201a4043946302922f7c4e182451619021e4bf8b9503962bea03cc03100221f3402e829d00ae2c9403c88e7165101e602e8b11164e0dbc2d09463014a16ec58b837311c20a44191910f062252c4895401180620a7402b88e70021014eaf582df0571004603c805d053a015c04385a30b76237c470910b128a443c08a95991c1e481c0a380d90e8e014c1348093044203040ea80df025a2f1c5ed801116ad04b6a3180e68127168c2dd88df221656647078069073623844198c09034e197c18496010125014e0ca8052822b2f745ef8b5b02662f2a073cb95171a04cc5a4408781ce2c92029c29d00ae00c4473807900ba014c2d185bb11c2443c043807900ba0a7402b803111ce014c2d185bb11c220cc46f894522160e7cacc8e0f240e50fc0a380690e8e17ec24c8093076e548c584836d16ad024e57d8b8d12fe004c5a44053964a2c9c5788b1f16520dc4029407980620a7402b80790126088203cd68d00f1)) (q (ReplayFast.packedGroup 6 0x52a406486c3284224dc4a0910b116a060c9d385bb0b7a051c06c853d094e516c29b810b115a025c96540b181622c8c5e281bf16d502c612181f1284101f61c0807d0a85028604280a1005a067c5eb40a180460214af38bd704ea29945b74085831602c2004c75b0b5e05943dd84db2326153c298846508ce021400480a10c8a535c4a340b18046006414e80a50162210c12588c528a20bec1c382488163029401680bb01622d2c25b8ba08177029401180cb07022c645d084a522622d82058c0a5174901f610b811902a5006603e8019014a008c5d180b116ae02ec5e381e704f62f5205dc07d0032034458480b116ae02945d195bd10662234470803704da2e4c5b687df22022f52058d5e7004501f600c80b10182038c01180bb112222d435a853d0b66059c3dd84db2326048c232846706a6089ca2a928d2d5e191403e40bb86320d7c011818d006e57841c5812f0f3602ea097c79b169208b45af40e38182008c0588019031606342c884e50b66059c14e80a50f762bf45d082130b3e12cc8c986430b7a119c47088e3044e20cc3ff9689023e51ac8b688fb17321bfc29e931a818302c400c829d014a008c0c6818b025e038c09c827b15ea03045a84139831a0e0c066912d22624deca3086c728aa1be43a0861f047d04be58380c11789038e5ce80c115f900ae217846700550346a178018816302943238018805b1ef4011402bab0a15341ee812f012e20f405040198056006401683810046251c08f80b1144e0344413862b25ae2e4a068c18b164a03445328b6c81a3008c07982751762029c5ea40b18046062c1b580a517462c643e285a31282177445a8b9d22020c1c1068ba0805b00ac011802d01622c24af98bc708a22ec42cf84af0b7a22dc0f58b2507121e6c5c940b1805600b400c8023019a0dac38487c5038e0c6449e833710ee0abc0d7823e805b008c052815515f900ae00c80a5174a2f6c1af831900562dbc01180b1164e00b445582c303920ce4446828b035e0ab2058c217075603bc0cc8ef0805b0064585802b16de085c1d58bdb014a2e941af8b270162079406c953725ae55c2015cbdb014a2e941c595e1111a224441988b501a2008c0c58b0b02925a2408f9585060e2eca00cc0a5005a006401180cb01c62e8c5ab802b096e2f5426385af25ae11045c987650ed218ac14c8826805700ac5d140e3803200b438480e30c1a18ac0c592d7162d038e00c87c5127a21dc4a18709005a0dac3da829d014a2d2c0c592d71632190c5c3806d02c60a34afe8225110d0066016818b014a2e945ed831906be00b459385a3071a22ac2088891028e22d401180d116de02a45ed85c7179202945d2831906be0a740d383070a7a2ecc2d784db0a6a4fdc3c2801881a302940718ba4805b02940168afd16122c2c09c870906324e7c3b6861315f500b60168247014a23040b081e1273e1d1c0b895f3004605540ea8b57043603445c941d58e121f1418c8377127a250419b88770ffe200c45a82af0f1225a4880834a82e300b405281e1273e1d1c4608ba517b603bc778954d028e2e54178947d10510556af98ba3173a07bc2288b98805b02940168afd15ee2c240ea8b0a805b078405288c102aa087c01687b502c21f1449b8943100a09140b88b4a848b046c329421fabe60294109821b06ee0e2c3cd8b6684371e6c5e342138f362e720aac0a502a90786052930282e32d841098b868273087c57e40a582e2008c0528115819a4532052c1391516029408a81dd801a2d1c5c184b716fd02960118195022a029412c84b3160e2f54af981ef178a11445d740a58322045418985a30b7a238488780a503ba1f145ea40a5822a2d640528bd683bb21fc2de81dd16ad05c609c819102e2078408a8b6b151601fc1228b6c83c30784252821a848b1f140f8c631128107860b88057022a2dfc59181e115162f520f0c7d70f8905c608a8bd716de1294593414996162f6c0608bc8822b0654545800d022a04e6b468022822b064408a86bf0de2008a08ac1150292008c17d8139187d052601184c725ae50f44aa81e1065e0c7c0a486ef03e21864b5b4115822a008c17d8244822b008c17d817125ae04520b8c5a30046131c1b492d7287a25540f0832f063e1bbc30c848b015605c441988e10b76040c0f896308427084c6bc424dab625a22124cb1902c62d2c5d287b516c2470c41f826b1b220a34654424596222c3c1358b12822b2c2c3da8af9022a2bc2100c4df0401079e26381e6818b19dc26380cb0e220f742ad91c9018a01ec43e92b0848709d45b3423d83862eba0efc23d075e1f0407685bd07220e3c2b695ef27c6077a11ecb070b1a2c3211dc191174908b60668572845309ec5ec411582c62bdc57a811515f508865a38277165d07360e68b1881c70d7c5ed8b2701c602c210fcaf116161834584421d8d6615b2106c0a71731082e13d8b46840b0be45ad41f790ca2bda076c8df128a03b49f18ba7161a07dc5ef40ed91d2201447088c116c22bdc5b880ed16dd07e625981f88007238441990fd11be442c87d910f071a0d8c2d181eb25b2000c279808680070e340f5800284030e0c79c86eb10de1c9c3778d8f2b4e19ac46b41f9895e35b20fbc38b03d5071614f81c483eb5124360824883d70da447095ed11d107961c683190b8902c62d1838d0161) (q (ReplayFast.packedGroup 6 0xf603f803d01330044059403d801201fc01885a1018a00c401e8098818b0c9cb0093168183273c0ce407f8062004403f40bd80224c0a01ec0310046004401e968d15f902ce0c88af0806300b405e80b30046163c004800317be11444e78bb5006207bc2dd811317b902ce059802c817b00b4059800900460da400189cf165200c407885bb023e23a4282880517ba22ac05dd68d174d02ce0048003179604dc4e78b2881632e945ca830b004902662d080990111029e00885f30ca902662dd88e1221e1f140088b0881130044585407f807a2bf2023c5a10b76238443a801115f62bf457a83790fa22bcc37f8126807b0d7c0088089026100b600880a2805721d4ac282b12aed00a62c68b7e802300240088023016206a40c58b110316080a008c02d001a02c40048023005606a467a8029014e031404c85a10022197c01e85bd095e2dda008c02d001a02c40048023005606a467a8029014e03140b18099071e16843db87730022011c13b8b35095e4574b1b96210b7a126c07088df11c222fc885910f0dee56643e388af2255011e01480a7004600ac0628009035202642d08b4d00fe2d22008c009004606a4058802d002100ae05380b1005a02642d0800d004600242c68b7f06be00f40158b91008e01fe308807e814f02c4011800d001206a41108023013200b4058858d0012029c0d48029016609dc5a08b3906a2508429e9683017624da059cb5916a20d44a10812d0a7a24dc05d8b4c814f16840068b7f17ae029c5e240b1805a02642d08023032a00a40048ba503162c64058802b0a9e2e6425785bd11be184408240b1801a2dd42d08b9d014f508449b80a51281011e5d98047175d028613d8b4c8133000c0ca8ba7040a00240d4802280ff12bc8ac4029800650bc0ca800d00522e0c5c28b8103a22dd2014c18b032a00a42d0800d0046002403f8b2517462f6c0238bd5098e02640158bb1095e16f407a88df0c222e4a04ccbdb178e1cfc41394210266436a03fc1950052002403f809906be0e3cafb81d3038e222c5938611172902660ca8023174a00ac0f78b9880ff168403f835f071e0c640e881a70a822f2203fcba52c360d445ce4029832a000c5ef8bdd174e18340c58b28803302640da40098012064400c82510032008c0048029053a01fc17d8b6a80ff00645b080030b1a2dc200cc0190322002202bcb0b2b7a2f2200cc01900ae002401480b3004601fc05080a7043a06f2053c0090052000c2d087c101da16f425381df019a467c23281d6814301fc02b85a10006006400480290166077c011829d05f6028203fc0090052015c00c80b30046168403f80bd016216f405389890b420d7caeb86b304da1784a7240a7894e030405382cf0192041c5d940c9819a467c2bd80d329a613dc09e834f02390306af38258817b0d7c58595d70d6610fc584407f801200a402b80190166008c05e80c100fe0f12060c0570b42002401480b10b7a129c13a800327c625244a88833100a56f4afb8bc9178e08045e240bd8032015c1cc8003161607dc26386b304da4ea457a82c104022c22059c399053a2bf435993e3004623b49d48949020e129c29e883317325a24400811f0a9215c2058c16106be0e6446f88e111d220cc4029689038a0ec2050d3e304da25242ce8b5080af015c001816b0011015e0118003001200a402b8019161a57cc5e5858f0716071c5ee800900520dac14e800309b60c842a7888d28fe21ac1d840578006008c5ef800903222e9c13695e716b500660c5800980122c4c00c800900ae008c05080b1164e02f45788451016502f6004801900ae02840588b270046065458c827503a22c8c59280c50167041c58d40b18732008c359810711da2c6c25980fb1645028658a8b1f01422c9ca10884f126d028658f8b15285e2bc403fd5bd109e20c200cc01900130284004807f0161029607b962a80ff01fc2d1802312de02f457b80a50b1e045ca90811f001e56145b68b630a9e02ca05ec057004606545b0804716d60bec11c40bb81ee1efa058c009014201fc2d180230b6a2dbca178af7014a4a6408b8b6b10025a340d695d701562d84a598b45093e060407440a580fe168c5b381172b79002600480a182ba028402b80a50046000c5c295f3179611440798bb4814b029405080570046000c5868b85032a2e9c3068bdd238603cc41f8bb5221e031433a40a182ba000c5ef8023000616d4b4680a1035a25f2052c00304dd028e0018b0c8057032c260802a8143000c5d3407d80fa2c5204bc00317be2e143e28bdc8033000c594400996e2000e006800311ce002403f80970006008c00482fb046d000e006800916fe028400481dd00320eac00180ef1de2085c07781988007088c00480a10146025c5c18b1515f2000c88040a38012028400c802303520772050c00916fe025c0118019045a00241054097814a00245ba401980ae002403f83170012029402b8b7480130024b048018810b008c880823d1789002600481e080fb57cc58f4009804600640048085004601f40c580bd053a0bec0518019010a008c03e818b017a092c14e82fb028a131c2cb80cb014a168c1c6875b118a5144329833d0616251c4cc814122f606ea03ec18b0046006400480a10f82008c2cb80cb010a006414e87bb01620eac054807d0626168c1c685af0eb6) (ReplayFast.packedGroup 6 0x28e0018bd0813f000c5e7409980062eb204bc0031675024e0018c928113000c6424085800632b2040c003196901fe0018c1c80fb000c612407380063042035c003184d01a60018c2a80c3000c66e405d80062fea02ac0031981014e0018d1c808f000c697403d800630a2019c0031af500c60018d9c805b000c698402b8006347a014c39b0b5200744a4883f240e060c3a383f680471da4a73400b8006002a00cc0030ec2002a009c61b0cf500461b287b523c254f42ff80811116223434686931066548409282a31106027c05b881304ea1faa006c2a7030500262e6892100aa534a003c4832709000e0068003032200642d0801100520dc4011800712ee2c541cd811700122dec049805d0396163c96c84f50eee2e02004c007162a00642d080110012008c08b8003022a2d1c4bb802906e20e7c39581690942383cacc85bd00d2237ca9180128053008c001968d000e2e0a001c009017a03bc0118003098e020c06380258656042a001c0250322000a012c019000e2dfc94c8b148007001c001802916e90046003801115f1000e0018b848033000c5c28007804a00ac0038019005a1684011853d0386163c00484db02de252441f888d11c216f402984af1636273c0c88b89006e2e62016c007004600ac012853d0032070c001966b0046163c0018bb5064223842cf80e680330064011802b000e57cc0018bcb0b4200b40d58bab16a212bc2de88e11066443c40082331c0500b6001802b000e57cc5e58019004600b45ce81d123822f1a016c0030056001caf98bcb0032267c0c8807d001e110c5e340198056001caf98023004a14f400c858f09b605bc4708085005a1684073402d800644045ec40198056001caf98bc500062f2c0118009096e16345a881151739001e015802d004a008c01884c706d2058429e800900062f7c2d0801909ca00ccb44811f024a0484ac280071766020c2578b2700d616f2019c00317be16840048833022e223459389cf03222e5401b8ba480330024011800317be168400881491792015c29f811717662c9c00c808280632f5c0018bdf2532163411d8b2680570094016802b01120dac011853d002200240018b0d0b4200c489594210dfe2c0cabb858f09b62bfcaac96b3060a12bc02c85bd0106237c578910b128a17d425a92068063000c0088b0d0b42002449b8941128622d440285bd01ee02645788afd139e029a015c0890022008c05185a106d60024584802b0f8a273c49b8941014a2bc2016c0232d1a00b2015c0a306aa2bec584828d27920c3c2a2894900562bfa016c009005a00f4011822d0066011c120803100c2141408f834d061616345c84061871e0d7c3db858d16aa2e445e2828d006e0c2c094822b0499011e016803306be00f43218655112222d42d094e5065a004400485b5033a03bc4448fdc80670024011803d005a1684012801115fa0da40198241008e1ca42829577023e07e406f4047802215c488c8831128a2e1cada8ba08067008c2ca961b09b613941968643004611ac29e80110012091c2da819d02fa03bc7ee80830066031c1f389151f7e42247c5809d083e018440d83d4807b004400485b5018100c601280110012008c116803104820eec57e40318062004457e8009004608b40088af51612151457f827b01f62c1a018c009004608b4008835504822c1c57e8011043100b60128023006200b40018ba7172e00dc44688332d1256f408f8bcb2b0a1414b3540318012008c1168003174e2d6c4e78b290062090411440318046000c5ee884d2cd622ac07d88910c622f62012c009006200f402387b70b4201cc0b083690b76237c4708833221e56f403f8025012e0e5414693a911061a8c10883d301a20312012c5a10b76238441995bd221e008c05887c52b5e00945ce833b174501fe011968d00fd025e0c88b1680ff01cc02385a10b7623844199689023e56f44748805006201fca318037174614145ce407f8012008c1168b871692009413d864304822e42039c03d013200c401e804700e6168404b839500222c2c03f8afc812f16840088c17182a0e3c03fc5f3133101ce0118009045a004457d809915ea2bf41b385f31219011e018803d005a0da40018b97165206442cf8ba710d61e6201ec031007a01cc02380730736168c008800915f62c2c2dd93a91d320dac46f865f0d4603641758afd04224f32039c5a302c60da409b80f10b760494090806b80fe237a023c03d0062008c2ca8009045a004457d804700220024011822d15ea0d9c035403d8b4600c40118011000600f405181370b7623845ef8bcb221e163c1908096807b168c01180030b7623a45cb8805006e02ea018c0310b4200f40b083690b76237c47088332d1256f4092812100fe01cc05980c9032203462d085bb11c2443c4198023163e0cec59340c9801216840b0836911be238441995bd2d120494090807f139e2c643258b26816701cc01885a1007a05841b485bb11be238441995bd2d120494090807f221e02cc0c880c5964e1f145924073801200c42d0803d02c20da42dd88df11c220ccade9689024a048403f8023045a031412095ff0012273c03940c580465a34059c0090062168401e816106d216ec46f88e1106656f4b448125024201fc4748805139e0bbc58c407f928a442c3db839b1c1e50fc903809503b1)))) (q (q (ReplayFast.packedGroup 6 0x2a6a28833d068e016c96b800901ba547c545875b01c21ea49b480f5015103ae3bf814a81c318ecb2480750d6e19f206ec00b0b5e154c07b40c78462183c127828310d2219c48286cb041d031601080fe818751848c04087810e002205ac193017d02a6848908908324262000c001231a4dd423f9192814304c40ce407382e6157c39f813f020e01cc80340999ef6026405a8ba281330c7418a8b86810f0524a2b8f83081e420a041d2912cfd00961d480ef032604c4053955702ae054400584c70186009404140698182161c2d681130b9500260048069173101f648087ae80d3066c04c40098a8e0022006c27b11162234885800c801301f404380a1001201a46908271198501a603e8b6300d20e2c136827101522eca05cc6b70dd502a65a68bb10132065c57f837718460ebc64d80a917120a3c41440a98b5a02e40ad91db29de02ac3b386b72a7a1bbc03a83091e5900260048bb500fa2d8c5d7808704da2d3404c85ad0ade06ac00540a180fa02841368b628143028404c40878226026203ec08704f6026403e8068810f01a404c81970132021c050d41f1699021e043888d022e2c6c57f83630132123c93180a901423412054c099007a44545d882ab171200dc5bb408795fe2ecc04c848f175e045c0b08b1b01520e3404340a9814200f45bb4087ab5e0042006c5a7071a00349d3407d891e2eba034cbb50013002c08b8b1b00d205841b187b7071e0024ad189490e2a1aa403e86cf075e4424a6e80e101ba0efc5d98139045a2d3203ec27b001101a6034809880132ebc03e8099099e142c0cb8aff175600245d881e3001606945bb407d810e02645d981970132002c2c48baf15fe16040148bb1175606ac2cc807d1e122d345c48309126e5804b0c40878132064c58d407f88d6002a03ec365071e0ec444585a908222234419962506ee021a004c7c100120462039c0a5017604a4069400980fa01fc2c5867700e6575c2e58009001501fe03e879f25f501f637780738f820464261800a80d7579c0054069832e2bfa02ec6e321d90116263800a804f009c06d403d81d6002a018c19b104602ec018803d01520c9cb0281950322031c09a8823014a03b40588747012e002c074920702f606c44a48385207500f60af819101da031c05888230062002c17d84c702f604641b58195026a02a43a392071292252c43a910f0ffe508401e8af500ba01a403581b10e120acc825878b0f12047c211853d0c7201fa01ec0a90e8e481c4a4910f027a0462018c195018e01140c8811900e600f40188d3f018901ce06380b100e625240548747226901ce02281191046443c0a780732bea045403e414f86ea44ec08c4045832202a406381190e8e03b402280a6818f031c27d88e7028903e6378800a818f03e435f80c705a503e605482f701f20512022c0a501d202c402288d8826b208c09a80bb012e0c6c04f413590460644076811901521d1c3ae80bb032a029405895af2bb503e607c880a8153066c05f80a3026a05ac05483271046064404f80b7017603b400780b0803718cc0f4801a826b3c1409a814582ce025a09ac21706ea05940a780a90f761c8424440a9828a066c05f8191015205ac0b780a301d2029c07686950d3a02c409a8e0282df484c07cc0f9229905ae0cd8169832a02920afc8230175051605483a3076a0d049e680c782021baa054c19b012e002c05483a3076a0cfc17f825f060213ec0b484c7028a057c063810a82bf057c0b2810329660ad2063c0c7112d05161d183b5067e208c27d816902f60de40cd81450886066c1d183b5067e0c0417f81db1046057c0b284fb04be05a435c837902f605140b58195027e131ca40816f0f5e19c40c0848b020605c40fe820920963d7482085ea8303013c88980c7021505c6245810302e2060424b964b2095060681a81ff1f0905c67eb81ff1eb105be263879f0ddd05ae3d5851f05410516083873f09c20b5c0a281730abe07f482841698336059e0748279014d05961d193fa82bf097495f415584f203a20a9c473239a199c06f4149a10a422c2048f86828f051c02983990065051e1c7838b005905162af8173212904f6894809e8263064409840db8d565104a6e93e501b6252209ccb9916c609d45d7413797b22dac0ae8b2282670f7c9124131818209f404b412f85b20a44198412d874e0ffa07bc58901ed049eb12831d1679049623780a682472c1c0cb80a6824356b48f0411d818209d40714119817e028a08bc193013102b605688d88227131400540f7898a172a015c1912c120eb42d8802b0312055c0a880f7017e002c05180c10166027c06184c70712068cb1280d280570644b0480f7075a16c407780fd022e54549cf811323961adc1a986730c3200ac16d8756822f061c170411383220cc205ec299001501560af882d1bbd00ae05e802b04e20152027c44b009e0fc2082c41b0209000e0018c4c815f000c05740918006024205fc003017d041e00184fe820b000c67b40fb800634da07bc003296903d600194f281e7000ca5740f180063162076c003164103a60018b5281cf000c67640e380062da206fc0030975034e0018bc281a3000c69240c9800631ba062c00318d903060018b9e817b000c6b540bb80062df205bc003134d02ce0018b8e8163000c5e940a780062f32052c0031609) (q (ReplayFast.packedGroup 6 0x11469f8344810306540114073a5ae008c054802b01da00c403940238182020405880850046002c04080b1008a000c51080c90111008e2d780450006008c22087650016032c14c4085875e00b2040c3af0fa60182039c15d01c501b601580ec80c3030401680b1005603b4005815d01c606a40748277012d014e067963c80673eac86b8129219100b60ce802b832200ac012814700c2014c08c818b014a00b418483710065014e012815300a5018608c802d031602941b8802b004a051c1848951100a0ec4060403380560094036402d81ae01840c8802b004a01cc0198271005901ce0688061031602940c88119004a01cc02993e301aa2522039c02504e2038a030c0730232062c0528371032200ac01280850126020403095b9109e222a06bc19100e603d206ad675015d034609880a7014200940c880ae81931d6406a85b8818b056c08340b5897a162422584530b96040c2ba916e811f226c45e80de80e700ac03981310316029c0c8810101e6030405880a506c6035c3ca40739186046c047818b014a01cc06280d2811f000c0c88025028e01cc0c580a506e2023c184806d0181023e01283a5027501ce05a80a280db0ec4445894501624f8c0714047859a1baa001c119008601b4079808f019200ac001804706ca039c6fe8072808f0344b12804681cf00ac036808f0192000c1b2804301e60ec4446910f2255032603680c0811f01b4060806d0fbe010c01580d301e203ccb12809e80db01b42d7804300560e84a2683730fc60ed43a38309012e023c0b980d301da027c071870701ce470c420878c811f16bc8db8955063e002a039cb1f0e0e0322036c7c10b5e010c03691b712aa002c18f819500e501b696b802b008603ec07680c101a6027c0369624805702fc0154039807207fc04740578c6e015a092c13f1f55007e2f18125003e4602097c12f0665056e0ad80ff02523e4a0adcf99027e428a09bc137215603bc8584137829e002486f4127a8c248fa092c5e507ca11a2091c33d2335047eac4867e82030674080954c80fb15a42b5807c820f42a47cf81072181038626d858f0e1244a41879405127a047c3ff95850a220384179402b8056046e098801c818b57cc05d402b818a1f4c095802b01a60094071809f032203cc43180c080571e6c01540c58326028a046c0e904d6025a00ec08d018a01ac591801d17ae029c00880c596aa03141fe401d818a2e84053800b021204ac00e8bd52bce2d5496b8b9104da2dac01194490d8205dc3bc87fd16fe24ac58340c58336029a00ec01d024902360c980a6803b2f5c5d0838d024603141c687d302562f541bb8b7f014e007441f888d011a046c2d383091722060c1d39548818b2e843e9812b17aa049c5e2405d8dc20172010c021018a2d82095c04302110486053827301c50426005810916b602c42c484c5019a04845ec86f10946123431d846503821b32090c0a9057e2e9a084c0a905f22e9a054c19b0161025637080a88117022c8ff806e80d316ac8c9405780de0bb493d403782ea5682014c79f079d0046005817d073600a414e8011006e066c03495ef287e0bec02b872d1062222c49b81212a41015e3e986a9026d00de0148197033601a4005815d15ee0704583827d15e500a60cb802915f2002c0669337025500a60058029006e05745ae81c116fe09f4597403786e20e6c2d4817d006e53943ed83092cea252201bc00b019a4cdc3e986a30d521bc409b4029833605f43e9800b019a073499b8b7480231f4c084819700222becaf98029171900461b585a902c61ed41118011033601a401b94c7061618ac4458e0329ca0ecc382870d2216025417586850c5e08540c24011832e00440cd8afc8023065c2d585a900160ee401b80111116475c4a2941b160d0046005806b032e00445ed855d0ab206ac02b8bd7106220cc4a2888d006e2e5415595a317bd004600584c5032e00440ad855d0365056e58495f3178d004614e800b032e088c2ac8b0903262c9400882fb17a900461c68161053a1d4c008406980d22e8c0ad857680d3065c57e806b174a57cc5ce854b00d62e940cb8afd2be62e744c381931632003c0348ba682b7065c57e806b174a002c26285892be62e742ac86d300522e9a0abc37515420d249f5800a82a74f8c019408f8802023a06fc40101bd054620083d68013107c004414f884200220a5c4b1001105262548008827f106c004413d8832002209cc425001104d620980088253103c0044117881a0022089c40b0011041e2048008820b101c00440ff88060022077c429001103ae213800881cf197400440e18cae0022015c1930055037620c8152815300ec08240138c82004a027c619009d008e2d780228123459c05f405b86de0b52021c0dd28a6038c02d80430122029c050c2fb0015024613a80a880b72a2c05740438b5e2a2ca8f80dd008602843bf944d02da0a4c02d94510f4a155435b833d069201d404880af81120302048d3eb07d5022604880e704e20222050c04301ba02bc05080a704f603a49f9800a81432a2c06e80a0815f0374054ca8b0181028605080a68087514c06e8043014e2a2c08e40438086016ca2880eb2991010e06e80a90aaa0a4c5458043015d02a63ad805b28a20d1c19e80e10152246402d875b28a6037454587a901d602ba070d6492949) (ReplayFast.packedGroup 6 0x1d200bc0090042006c02940098032003401880450052008400d80090c7649dc0624009801a00c4014802324ee18f4320802b2a6a005c9329657008e011401c8021086e0cc4199812f2c5e4294140826302b20022011c00d006200b402280390052008400d803300022394011833105ee499c29d4033831e00cc094813f03e641a2019c0331ed607a47bb4033892a03fc7c84023810e00cc01181fd209603fc7b54039801a00ac010801b008a00c49ba80c4806301142238030806707fc104904b012a40ca018c66d0ce600e2010c03100ce006c021802b00f200840194043805a010a018c0672d6e0096036804e803b0094009c0130039006e00d80210062006a01cc0130a1d00c60168038803700c4821801b22f205fa018c01b22f20b1200dc63f005a00c430d801a806319fc018867c8037229c8bc801a80f701ec9664031805200c203ed0d7219203fc85a40478052049c0d2804680e74304863813d214501c6314866123ea01ba030cf9301d642ca02cd01d027a409202bc0612031007601680210039014602b85232586014a019c0510065015e291805700a3014407f813d218d015e2918033a15200cc86a405392b201cc02981291f4d014e08b807280a342a48518117216500fe0058067091500f60338052806b019c0624033820a4302013c1790c82047a011c20903fa3da2004ce790215000600080090065007e0048001003e3e5c7ce81171f49007e00f80eb0252431200fd0d312ae42fa004c00f00023eac864813521c900060008fab0046002400f4023824a435a00fc00f21c9000600580010046007c8bc90b5004e41e40f9917920f23cfc03485230a42408c87982ed00de215c42d9189246a00b428d802b1bbe12149ba900b1f9e415496380350c02178c0db9181053a0502013d0b5001600040118f3f10a60054a9a803d08fe0042011cf2b1da2186433c401f80023e3c7d286190c7e007c74383ee803f004c30c8dd11e7e214c016801507e200ac01e847f003900060008f8f00d200ac1f6802b26ea3dbc30485231ec21484879851b005200b46e886511e7e12147aa9179007e3dfc0f6806f10ae46240db829d000e3ea492f80c2800f1dd402b400180fa03bc0758051219e3c7479f802d0002413c1038007004e136c2c2847f003e01c2003c3ed22f241d40038fcb005a3c7479f801308fe1614293852921e6407c176806f10b6217491a92411bbe0a948028fe500b2008c16d405181d6003c01585210a464dd4879901b20965a1c8bc80630c12081c83782ed00de215c42d9189246a06dc6ef814d053a4004086805080fb03ac3288137001e429a03cc00f009e01d6377800c80e7431c0758f9880d701ac8688fa30252430a036c067002101ae0358139026a4302035cf9902263e7a02bc6f300ad01a6034800c80bb1854117805c80d3002c016803080cf01140064061a02e03fc80e405d88e618b202dd06b03e63e4a023d629250d000e05a8002808703dc001403d80d2000a01cc539000500c68eb8002805b16ac001402b8a96000a014c5530005009e2c38002804b12f4001401d8b96000a009c5890005003600e8003001a002c262805d01c900462858002801b000c006800b0b5603da006c003001a002c26280110026512c08486a902964362009c003088e10ec2ae845300221b3c005800d098a11aca258109004a004c01386a9216e432c82d80672b2247f401c40258006002c2628025004f3eb436d8f9e804b000ca2581090d52000c13280d928960424012907f27ca07cc58740118006002c36784c500221a04010c55100050046001863b001616242ae8559008600a436295350d0e593a006c0030d9e003431d8019001613142c486c70d0e009c246400d801a1b3c00840198336000a008c0110fa604ac340400d80061544001800b002216b400c81930336065c26286cf11420084013813327ba04b41f1896f16da2d845898af716de2d7c1b2800c8053000c2c4863b0781004600181090336064c008827503990046001819303362c4c5b0827b168a00440358b6e804f1b3c00580cd0041008e2f183f0801f1724001c0230016003c00180a7004e06a408e402780060512011c195001f02fc05180a50006029c013809f005a00a405d9129126e442c005802b01da02dcaf9800f01a602c48e180e3006202cc07083e5004500a604b80290006029c01e81548053025c0018120801b003441440278052029400180a7005602fc05180b701da04ac0168031004e038a014c0a5025602cc023802901d1011e05f80a3000602b405340298016010c0308223017e028c08a8003014e00ac05b80ed0256036c0714023875607d2001c05b014200a4011804500c2000c05c811102860a54023405b8052016c05740298016008c02286ef0cd619c4221806d2a3e055c1948373154201d41a383cf0052020c3c9807d21f101b602d82fb011a038a02dc023008a00ac03c806d00621d340548119016603b400580bb0dd60bec14686a300b603a2036c04500f20182011c06d004650f4011806d0d7e038c35d8081000600ac07691c3107e255408c80a510664b9405580450bce02f2036c0b100da01cc08c80850112029405d809f286602ca044c19500c102160308169023202140748089129250fc35180f8811320cc8878286810b0464005806106e6))) (q (ReplayFast.packedGroup 5 0x148c001800501fe1494003800925aa41b2004c0010052148c002800301fe0f240338073268a412400486cf03d201f423880c701fa3f82003c0010a46000c1e48067000a03fc03980490026001c7e2400981fe0f24033868100e5000e00180010a46198c002c06700120014854400980ce0004291800902063f241e4847700f9002603390c1000201dc08290d5268a412c30a80112122026c933804920e23f240f480088023019c00090c1020a43549a2904b0c2a073c03381fd001308bc31680fd1fc5001e05583c900d2114c000800901fe4d14933906d209207a407e8006801f040c7e24009a11a03fc844400780ce428c8608fe100ba3f12000c0070002040c01f400780060002002c067002201e2001c025001a0d7401e400180d2003c034800300021944029800500123e7c09e8f930ca2014c00893750a423ec48bc91810a5a3e0492f80071f5d0026001814f01d642a429090dd00123a0486d400981d6053c854801126ea412c1039179000e41c2002c0010ca2014c03480030c4a1914326864905fa00240a780eb2152436483890dd000a06840fd90db00de042430286f30eea215c03886a50f2d002632880530c92193432285ef1f3e3eb47c08fb1027a1b5c7c980051f5e18143ba8071002e463429640058bc617bc014850328c2024439d400180023e9c03480290006002c0028009003e3e6400a917910a614847c0805f00223ec4176806f10b648d40a6848b021e00dc7af401f80023e9c0348029000a3e7c1fa927702b500167cf863b0c7e3eb424a8f98800301a400090d5000a002c00f8015005a0044015853a803f186475a400580d200a400190a9018a00ec31f91790a4241c486e800b000a002600485e70cfd0016031808a800301a40018005003e00a406286810d9e18fc09f814922f2214c29082db20d6004485d8fdf05da000402d8055018e3ff482295a102824d9c1be82bb005d007e034800d0dd600a400dc63b24ed0016005813f00c201a40018f3500a6001401680110a42146c242937521de3f4482b9179003e41ec307823500c9000e00180672039000e0058003202e007400d8021203204a40128f628043006c00e8003202e129c00ac853002a0044a9a401b803a000c80b902501d6045c7b1807b2031000e010801b0016000c7b18095204d008600d83c9094e04fc02b88a71ec5006e01180210035008e81280191f6d008637190248037040c2538059204a3d8c005803b08d6023c8ec40198dc60372009c309009a012c014801900a202640dc802702464c42004c00d0012008400d8013004500aeb2b82d0804701140354013808a004a004c00f0012) (q (ReplayFast.packedGroup 2 0x1a40008003006a001c00280670006014a003c0690003148c0004005801a01a4014806700361baa001c06901fa0014001844908a6019c081800721aa42a47f18fc900fe0274020860700ce054444d88170a02435a003c4971fd23ecc00c8fde800b000c21e844908a6019c86090a3218e006400740038002) (ReplayFast.packedGroup 0 0xb003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38317 : (runProg 6 (evenMask 217) (s38317,get4 s38317 0) p38317).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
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
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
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
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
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
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h24 h39 h46 h64 h72 h76 h80 h84 h88 h103 h107 h118 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u43 := (R u107 Z2189 107)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38317 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3335,(R Z7267 u118 118),(R u1 Z3 1)⟩,⟨(R u24 Z1002 24),Z4220,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1818,(R Z5086 u84 84),Z1818,Z1818⟩,⟨Z2522,Z6076,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z127 65),Z3585,(R (R Z7631 u64 64) u128 128),(R u65 Z127 65)⟩,⟨(R u24 Z1223 24),Z4472,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z1957,(R Z5318 u84 84),Z1957,Z1957⟩,⟨(R Z2679 u84 84),Z6386,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3800,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1409,(R (R Z4912 u12 12) u76 76),Z1409,Z1409⟩,⟨Z2171,Z5462,Z2171,Z2171⟩,⟨Z2947,Z6606,Z2947,Z2947⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4074 u12 12) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1534 93),(R (R Z4988 u12 12) u76 76),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2325 109),Z5770,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3066,(R (R Z6817 u64 64) u128 128),Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3412,(R (R Z7382 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1091,(R Z4280 u84 84),Z1091,Z1091⟩,⟨Z1834,Z5154,Z1834,Z1834⟩,⟨(R u113 Z2558 113),Z6126,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3641,Z7733,(R u1 Z201 1)⟩,⟨Z1311,Z4564,Z1311,Z1311⟩,⟨(R u39 Z1999 39),(R Z5348 u84 84),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2757,Z6438,Z2757,Z2757⟩⟩,⟨⟨Z465,Z3850,Z465,Z465⟩,⟨(R Z1439 u12 12),(R (R Z4932 u12 12) u76 76),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u107 Z2223 107),Z5547,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z2978,Z6644,Z2978,Z2978⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4094 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1583 93),(R (R Z5008 u12 12) u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2385 45),Z5869,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3093,Z6863,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3463,Z7522,(R u1 Z42 1)⟩,⟨(R (R Z1145 u88 88) u118 118),Z4332,(R (R Z1145 u88 88) u118 118),(R (R Z1145 u88 88) u118 118)⟩,⟨Z1855,Z5211,Z1855,Z1855⟩,⟨(R u113 Z2605 113),(R (R Z6166 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z282,Z3704,(R (R Z7775 u64 64) u128 128),Z282⟩,⟨Z1344,Z4656,Z1344,Z1344⟩,⟨(R u72 Z2069 72),(R Z5377 u84 84),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2828,Z6534,Z2828,Z2828⟩⟩,⟨⟨(R Z509 u76 76),Z3878,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1486 93),(R (R (R Z4950 u12 12) u76 76) u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2254,Z5604,Z2254,Z2254⟩,⟨Z2996,(R (R (R Z6688 u64 64) u118 118) u128 128),Z2996,Z2996⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4116 u12 12) u76 76),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5028 u12 12) u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u80 Z2468 80),Z5994,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3158,Z6994,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3517,Z7580,(R u1 Z89 1)⟩,⟨(R Z1195 u88 88),Z4380,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5261,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2650,Z6260,Z2650,Z2650⟩⟩,⟨⟨(R u39 Z318 39),Z3759,(R (R Z7822 u64 64) u128 128),(R u39 Z318 39)⟩,⟨Z1364,Z4716,Z1364,Z1364⟩,⟨(R u109 (R u107 Z2121 107) 109),(R Z5413 u84 84),(R u109 (R u107 Z2121 107) 109),(R u109 (R u107 Z2121 107) 109)⟩,⟨(R u24 Z2856 24),(R (R Z6568 u64 64) u128 128),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4056 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1502 29),(R (R Z4968 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2302 45),Z5699,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3034,(R Z6774 u118 118),Z3034,Z3034⟩⟩,⟨⟨(R Z984 u84 84),Z4174,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1751,(R Z5057 u84 84),Z1751,Z1751⟩,⟨(R u49 Z2505 49),Z6032,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3259 u128 128),(R (R Z7144 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3352,(R (R Z7277 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R u24 Z1006 24),Z4247,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1822,Z5100,Z1822,Z1822⟩,⟨(R u49 Z2526 49),(R Z6084 u118 118),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z141,Z3613,(R (R Z7696 u64 64) u128 128),Z141⟩,⟨(R u24 (R Z1227 u8 8) 24),Z4513,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨Z1972,(R Z5325 u84 84),Z1972,Z1972⟩,⟨(R u113 Z2720 113),Z6408,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3814,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1413,(R (R Z4918 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2179,Z5476,Z2179,Z2179⟩,⟨Z2959,Z6614,Z2959,Z2959⟩⟩,⟨⟨Z776,(R (R Z4078 u12 12) u76 76),Z776,Z776⟩,⟨(R u29 Z1554 29),(R (R Z4992 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2357 109),Z5787,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3074 u64 64),Z6833,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3422,Z7490,(R u65 Z29 65)⟩,⟨(R u24 Z1099 24),(R Z4300 u84 84),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1838,Z5183,Z1838,Z1838⟩,⟨(R u49 Z2577 49),Z6134,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z244,Z3649,(R (R Z7747 u64 64) u128 128),Z244⟩,⟨Z1323,Z4588,Z1323,Z1323⟩,⟨(R u39 Z2031 39),(R Z5352 u84 84),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u39 Z2795 39),Z6494,(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨Z478,Z3856,Z478,Z478⟩,⟨Z1452,(R (R Z4936 u12 12) u76 76),Z1452,Z1452⟩,⟨(R u107 Z2230 107),Z5570,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2984,(R (R Z6652 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4103 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1593 93),(R (R Z5012 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2398 45),Z5954,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3100 u128 128),(R Z6875 u118 118),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3488,(R (R Z7538 u64 64) u128 128),(R u65 Z62 65)⟩,⟨(R u24 Z1149 24),Z4342,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1859,Z5222,Z1859,Z1859⟩,⟨(R u113 Z2615 113),Z6192,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u72 Z287 72),Z3715,(R (R (R Z7790 u64 64) u118 118) u128 128),(R u72 Z287 72)⟩,⟨Z1348,Z4667,Z1348,Z1348⟩,⟨Z2073,(R Z5381 u84 84),Z2073,Z2073⟩,⟨(R Z2837 u103 103),Z6544,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z524,Z3882,Z524,Z524⟩,⟨(R u93 Z1490 93),(R (R Z4954 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2268 u12 12),Z5633,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3000,(R (R Z6700 u64 64) u128 128),Z3000,Z3000⟩⟩,⟨⟨Z934,(R (R Z4120 u12 12) u76 76),Z934,Z934⟩,⟨Z1712,(R (R Z5040 u12 12) u76 76),Z1712,Z1712⟩,⟨(R u80 Z2479 80),Z6004,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R (R Z3205 u118 118) u128 128),(R (R Z7015 u64 64) u128 128),(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3546,Z7588,(R u1 Z99 1)⟩,⟨(R Z1199 u88 88),Z4415,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1920 u103 103),Z5283,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2654,Z6280,Z2654,Z2654⟩⟩,⟨⟨(R u72 Z329 72),Z3764,(R (R Z7831 u64 64) u128 128),(R u72 Z329 72)⟩,⟨Z1374,Z4724,Z1374,Z1374⟩,⟨Z2144,Z5422,Z2144,Z2144⟩,⟨(R (R Z2889 u88 88) u118 118),Z6578,(R (R Z2889 u88 88) u118 118),(R (R Z2889 u88 88) u118 118)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4062 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1506 29),(R (R Z4974 u12 12) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2313 109),Z5710,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3042 107),Z6796,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u24 Z990 24),Z4186,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1757,Z5068,Z1757,Z1757⟩,⟨(R u113 Z2509 113),Z6040,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3317,(R (R Z7162 u64 64) u128 128),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3359,(R (R Z7291 u64 64) u128 128),(R u1 Z15 1)⟩,⟨Z1042,(R Z4256 u84 84),Z1042,Z1042⟩,⟨Z1826,Z5122,Z1826,Z1826⟩,⟨(R u49 Z2530 49),Z6092,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3618,(R (R Z7711 u64 64) u128 128),(R Z165 u12 12)⟩,⟨(R u93 Z1281 93),Z4527,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z1976 u118 118),(R Z5331 u84 84),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2743,Z6418,Z2743,Z2743⟩⟩,⟨⟨(R u1 Z414 1),Z3823,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1418,(R (R Z4922 u12 12) u76 76),Z1418,Z1418⟩,⟨Z2184,Z5492,Z2184,Z2184⟩,⟨Z2967,Z6624,Z2967,Z2967⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z4082 u12 12) u76 76),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u29 Z1564 29),(R (R Z4998 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2361 109),Z5809,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3078 u64 64),Z6844,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3451,(R (R Z7500 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u24 Z1108 24),(R Z4308 u84 84),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1847,(R Z5196 u84 84),Z1847,Z1847⟩,⟨(R u49 Z2587 49),Z6146,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z265,Z3672,(R Z7754 u118 118),Z265⟩,⟨Z1330,Z4604,Z1330,Z1330⟩,⟨(R u39 Z2036 39),(R Z5360 u84 84),(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨(R u39 Z2804 39),Z6512,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z495,Z3863,Z495,Z495⟩,⟨(R (R Z1464 u76 76) u84 84),(R (R (R Z4940 u12 12) u76 76) u84 84),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u107 Z2236 107),Z5580,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2988,Z6664,Z2988,Z2988⟩⟩,⟨⟨Z894,(R (R Z4108 u12 12) u76 76),Z894,Z894⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5018 u12 12) u76 76),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5968,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3104 u128 128),(R (R Z6883 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3495,Z7549,(R u65 Z66 65)⟩,⟨(R u24 Z1155 24),Z4356,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1863,Z5232,Z1863,Z1863⟩,⟨Z2628,Z6212,Z2628,Z2628⟩⟩,⟨⟨Z291,Z3732,(R (R Z7802 u64 64) u128 128),Z291⟩,⟨Z1354,Z4694,Z1354,Z1354⟩,⟨(R Z2077 u103 103),(R Z5388 u84 84),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2841,(R Z6552 u118 118),Z2841,Z2841⟩⟩,⟨⟨(R u107 Z551 107),Z3886,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1494 93),(R (R Z4959 u12 12) u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u107 Z2273 107),Z5637,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3023 u43 43),(R (R Z6710 u64 64) u128 128),(R Z3023 u43 43),(R Z3023 u43 43)⟩⟩,⟨⟨Z958,Z4130,Z958,Z958⟩,⟨Z1730,(R (R Z5049 u12 12) u76 76),Z1730,Z1730⟩,⟨(R u49 Z2493 49),(R Z6012 u118 118),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3209 u118 118),(R (R Z7026 u64 64) u128 128),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3555,(R (R Z7611 u64 64) u128 128),(R u1 Z103 1)⟩,⟨(R u24 Z1206 24),Z4432,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1936,Z5307,Z1936,Z1936⟩,⟨Z2665,Z6350,Z2665,Z2665⟩⟩,⟨⟨Z340,Z3771,(R (R (R Z7847 u64 64) u118 118) u128 128),Z340⟩,⟨Z1383,(R (R Z4904 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2151,Z5432,Z2151,Z2151⟩,⟨Z2893,Z6586,Z2893,Z2893⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R (R Z4066 u12 12) u76 76),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u29 Z1510 29),(R (R Z4978 u12 12) u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2317 109),Z5716,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3047,(R (R Z6805 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R u24 Z994 24),Z4199,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1762,Z5072,Z1762,Z1762⟩,⟨(R u113 Z2513 113),Z6058,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3323,(R (R Z7226 u64 64) u128 128),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3378,(R (R Z7369 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u93 Z1076 93),(R Z4266 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1830,Z5138,Z1830,Z1830⟩,⟨(R u113 Z2551 113),Z6108,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u72 Z180 72),Z3633,(R (R Z7722 u64 64) u128 128),(R u72 Z180 72)⟩,⟨(R u93 Z1293 93),Z4548,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1987 39),(R Z5341 u84 84),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2751,(R Z6430 u118 118),Z2751,Z2751⟩⟩,⟨⟨(R u65 Z440 65),Z3845,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1426,(R (R Z4926 u12 12) u76 76),Z1426,Z1426⟩,⟨Z2188,Z5508,Z2188,Z2188⟩,⟨Z2972,(R (R Z6628 u64 64) u128 128),Z2972,Z2972⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4086 u12 12) u76 76),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1568 29),(R (R Z5002 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2365 109),Z5847,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3086,(R (R Z6855 u64 64) u128 128),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3456,Z7516,(R u1 Z38 1)⟩,⟨Z1138,Z4316,Z1138,Z1138⟩,⟨Z1851,(R Z5205 u84 84),Z1851,Z1851⟩,⟨(R u49 Z2591 49),Z6154,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 Z275 72),Z3682,(R (R Z7767 u64 64) u128 128),(R u72 Z275 72)⟩,⟨Z1337,Z4616,Z1337,Z1337⟩,⟨Z2044,(R Z5371 u84 84),Z2044,Z2044⟩,⟨Z2817,Z6524,Z2817,Z2817⟩⟩,⟨⟨Z505,Z3874,Z505,Z505⟩,⟨(R u29 Z1477 29),(R (R (R Z4945 u12 12) u76 76) u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u107 Z2240 107),Z5595,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2992,(R Z6674 u118 118),Z2992,Z2992⟩⟩,⟨⟨Z908,(R (R Z4112 u12 12) u76 76),Z908,Z908⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5024 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2457 u16 16) u46 46),Z5986,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6948,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3501,(R (R (R Z7560 u64 64) u118 118) u128 128),(R u65 Z70 65)⟩,⟨Z1167,Z4364,Z1167,Z1167⟩,⟨Z1867,Z5253,Z1867,Z1867⟩,⟨Z2646,Z6244,Z2646,Z2646⟩⟩,⟨⟨Z300,Z3739,(R (R Z7814 u64 64) u128 128),Z300⟩,⟨Z1358,Z4709,Z1358,Z1358⟩,⟨(R Z2107 u43 43),(R Z5408 u84 84),(R Z2107 u43 43),(R Z2107 u43 43)⟩,⟨(R u24 Z2847 24),Z6564,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4052 u12 12) u76 76),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 Z1498 93),(R (R Z4964 u12 12) u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2280,Z5650,Z2280,Z2280⟩,⟨Z3030,Z6737,Z3030,Z3030⟩⟩,⟨⟨Z979,Z4148,Z979,Z979⟩,⟨Z1736,(R (R Z5053 u12 12) u76 76),Z1736,Z1736⟩,⟨(R u49 Z2499 49),Z6024,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3234 u64 64),(R (R Z7094 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3572,(R Z7618 u118 118),(R u65 Z117 65)⟩,⟨(R u24 Z1214 24),Z4456,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R Z1945 u46 46),Z5312,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2675,Z6366,Z2675,Z2675⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3794,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1396,(R (R Z4908 u12 12) u76 76),Z1396,Z1396⟩,⟨(R Z2159 u46 46),Z5455,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u113 Z2921 113),(R (R Z6598 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z714,(R (R Z4070 u12 12) u76 76),Z714,Z714⟩,⟨(R u93 Z1530 93),(R (R Z4982 u12 12) u76 76),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2321 109),Z5744,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3056,Z6810,Z3056,Z3056⟩⟩,⟨⟨Z998,Z4212,Z998,Z998⟩,⟨(R u107 Z1799 107),(R Z5078 u84 84),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u113 Z2517 113),Z6066,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3327,(R (R Z7247 u64 64) u128 128),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3337,(R (R Z7271 u64 64) u128 128),(R u1 Z5 1)⟩,⟨Z1003,Z4228,Z1003,Z1003⟩,⟨Z1819,(R Z5087 u84 84),Z1819,Z1819⟩,⟨(R u49 Z2523 49),Z6078,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z128 65),Z3589,Z7688,(R u65 Z128 65)⟩,⟨(R u24 (R Z1224 u8 8) 24),Z4474,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨Z1963,(R Z5320 u84 84),Z1963,Z1963⟩,⟨(R Z2680 u84 84),(R (R Z6398 u64 64) u128 128),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3810,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1410,(R (R Z4914 u12 12) u76 76),Z1410,Z1410⟩,⟨Z2176,Z5464,Z2176,Z2176⟩,⟨Z2952,Z6608,Z2952,Z2952⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4075 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1535 93),(R (R Z4989 u12 12) u76 76),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2326 109),Z5780,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3067,Z6829,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3413,(R Z7383 u118 118),(R u65 Z26 65)⟩,⟨Z1095,(R Z4288 u84 84),Z1095,Z1095⟩,⟨Z1835,Z5155,Z1835,Z1835⟩,⟨(R Z2574 u118 118),Z6128,(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨(R u1 Z206 1),Z3642,(R (R Z7740 u64 64) u128 128),(R u1 Z206 1)⟩,⟨Z1317,Z4576,Z1317,Z1317⟩,⟨(R u39 Z2001 39),(R Z5349 u84 84),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2787,Z6440,Z2787,Z2787⟩⟩,⟨⟨Z466,Z3852,Z466,Z466⟩,⟨Z1440,(R (R Z4933 u12 12) u76 76),Z1440,Z1440⟩,⟨(R u107 Z2224 107),Z5555,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z2979,Z6648,Z2979,Z2979⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4095 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1590 93),(R (R Z5009 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2386 45),Z5875,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3094,(R (R Z6868 u64 64) u128 128),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3464,Z7524,(R u1 Z43 1)⟩,⟨(R Z1146 u118 118),Z4333,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1856,Z5213,Z1856,Z1856⟩,⟨(R u113 Z2612 113),(R (R Z6168 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z284 72),Z3706,(R (R Z7781 u64 64) u128 128),(R u72 Z284 72)⟩,⟨Z1345,Z4660,Z1345,Z1345⟩,⟨Z2070,(R Z5378 u84 84),Z2070,Z2070⟩,⟨Z2831,Z6536,Z2831,Z2831⟩⟩,⟨⟨Z510,Z3879,Z510,Z510⟩,⟨(R u93 Z1487 93),(R (R (R Z4951 u12 12) u76 76) u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2256,Z5613,Z2256,Z2256⟩,⟨Z2997,Z6692,Z2997,Z2997⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4117 u12 12) u76 76),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5037 u12 12) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u80 Z2470 80),Z5996,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3180 u64 64),(R (R Z7000 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3521,Z7582,(R u1 Z90 1)⟩,⟨(R Z1196 u88 88),Z4410,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5265,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2651,Z6268,Z2651,Z2651⟩⟩,⟨⟨(R u39 Z320 39),Z3760,(R Z7824 u118 118),(R u39 Z320 39)⟩,⟨Z1368,Z4720,Z1368,Z1368⟩,⟨(R u109 (R u107 Z2122 107) 109),(R Z5414 u84 84),(R u109 (R u107 Z2122 107) 109),(R u109 (R u107 Z2122 107) 109)⟩,⟨(R u24 Z2859 24),Z6570,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4058 u12 12) u76 76) u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1503 29),(R (R Z4969 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2303 45),Z5701,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u107 Z3035 107),(R (R Z6778 u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z985 u84 84),Z4176,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1752,Z5058,Z1752,Z1752⟩,⟨(R u113 Z2506 113),Z6034,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3260 u128 128),(R (R Z7151 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3353,(R Z7278 u118 118),(R u1 Z9 1)⟩,⟨(R u24 Z1007 24),Z4248,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1823,Z5102,Z1823,Z1823⟩,⟨(R u49 Z2527 49),Z6086,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z162 u8 8) u12 12),Z3614,Z7697,(R (R Z162 u8 8) u12 12)⟩,⟨Z1254,Z4515,Z1254,Z1254⟩,⟨(R Z1973 u118 118),(R Z5326 u84 84),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z2731 u118 118),Z6410,(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3816,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1414,(R (R Z4919 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2180,Z5477,Z2180,Z2180⟩,⟨Z2962,Z6616,Z2962,Z2962⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z4079 u12 12) u76 76),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u29 Z1555 29),(R (R Z4993 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2358 109),Z5798,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3075 u64 64),(R (R Z6838 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3424,Z7494,(R u65 Z30 65)⟩,⟨Z1101,(R Z4302 u84 84),Z1101,Z1101⟩,⟨Z1841,Z5184,Z1841,Z1841⟩,⟨(R u49 Z2578 49),Z6136,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z247,Z3651,(R Z7749 u118 118),Z247⟩,⟨Z1327,Z4594,Z1327,Z1327⟩,⟨(R u39 Z2032 39),(R Z5353 u84 84),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2796,Z6496,Z2796,Z2796⟩⟩,⟨⟨(R Z483 u12 12),Z3857,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R (R Z4937 u12 12) u76 76) u84 84),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u107 Z2231 107),Z5571,(R u107 Z2231 107),(R u107 Z2231 107)⟩,⟨Z2985,(R Z6656 u118 118),Z2985,Z2985⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4104 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1594 93),(R (R Z5014 u12 12) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5956,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3101 u128 128),(R (R (R Z6877 u64 64) u118 118) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3489,(R (R Z7545 u64 64) u128 128),(R u65 Z63 65)⟩,⟨(R u24 Z1151 24),Z4344,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1860,Z5225,Z1860,Z1860⟩,⟨(R u113 Z2616 113),Z6196,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z288 72),Z3726,(R (R Z7793 u64 64) u128 128),(R u72 Z288 72)⟩,⟨Z1349,Z4668,Z1349,Z1349⟩,⟨(R u72 Z2074 72),(R Z5383 u84 84),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R Z2838 u103 103),Z6546,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z529,Z3883,Z529,Z529⟩,⟨(R u93 Z1491 93),(R (R Z4955 u12 12) u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u107 Z2269 107),Z5634,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3006,Z6704,Z3006,Z3006⟩⟩,⟨⟨Z936,Z4123,Z936,Z936⟩,⟨Z1723,(R (R Z5041 u12 12) u76 76),Z1723,Z1723⟩,⟨(R Z2482 u128 128),Z6006,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R (R Z3206 u118 118) u128 128),(R Z7017 u118 118),(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3547,(R (R Z7596 u64 64) u128 128),(R u1 Z100 1)⟩,⟨(R u24 Z1202 24),Z4416,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1924,Z5297,Z1924,Z1924⟩,⟨Z2659,Z6284,Z2659,Z2659⟩⟩,⟨⟨(R u72 Z331 72),Z3765,(R (R Z7832 u64 64) u128 128),(R u72 Z331 72)⟩,⟨Z1376,Z4730,Z1376,Z1376⟩,⟨Z2145,Z5424,Z2145,Z2145⟩,⟨(R (R (R Z2890 u88 88) u118 118) u128 128),Z6580,(R (R (R Z2890 u88 88) u118 118) u128 128),(R (R (R Z2890 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4063 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1507 29),(R (R Z4975 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2314 109),Z5712,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3043,Z6797,Z3043,Z3043⟩⟩,⟨⟨Z991,Z4188,Z991,Z991⟩,⟨Z1759,Z5069,Z1759,Z1759⟩,⟨(R u113 Z2510 113),Z6046,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3318,Z7204,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3372,(R (R Z7319 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u29 Z1044 29),(R Z4261 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1827,Z5125,Z1827,Z1827⟩,⟨(R u49 Z2531 49),Z6096,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z166 u8 8) u12 12),Z3619,(R Z7713 u118 118),(R (R Z166 u8 8) u12 12)⟩,⟨(R u93 Z1286 93),Z4528,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1980 39),(R Z5335 u84 84),(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨Z2748,Z6424,Z2748,Z2748⟩⟩,⟨⟨(R u1 Z415 1),Z3830,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1420,(R (R Z4923 u12 12) u76 76),Z1420,Z1420⟩,⟨Z2185,Z5499,Z2185,Z2185⟩,⟨Z2968,(R (R Z6625 u64 64) u128 128),Z2968,Z2968⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z4083 u12 12) u76 76),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u29 Z1565 29),(R (R Z4999 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2362 109),Z5812,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3080,(R (R Z6847 u64 64) u128 128),Z3080,Z3080⟩⟩⟩,⟨⟨⟨Z35,Z3452,Z7512,Z35⟩,⟨(R u24 Z1111 24),(R Z4310 u84 84),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1848,(R Z5197 u84 84),Z1848,Z1848⟩,⟨(R u49 Z2588 49),Z6148,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z266,Z3675,(R (R Z7758 u64 64) u128 128),Z266⟩,⟨Z1333,Z4608,Z1333,Z1333⟩,⟨(R u39 Z2038 39),(R Z5363 u84 84),(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨(R u39 Z2807 39),(R Z6516 u118 118),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z502,Z3866,Z502,Z502⟩,⟨(R (R Z1465 u76 76) u84 84),(R (R (R Z4941 u12 12) u76 76) u84 84),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u107 Z2237 107),Z5588,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2989,Z6668,Z2989,Z2989⟩⟩,⟨⟨Z905,(R (R Z4109 u12 12) u76 76),Z905,Z905⟩,⟨(R u80 Z1644 80),(R (R Z5019 u12 12) u76 76),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 Z2424 109),Z5974,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3105,(R (R Z6900 u64 64) u128 128),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3496,(R (R Z7551 u64 64) u128 128),(R u65 Z67 65)⟩,⟨(R u24 Z1158 24),Z4358,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1864,Z5233,Z1864,Z1864⟩,⟨Z2642,(R Z6216 u118 118),Z2642,Z2642⟩⟩,⟨⟨Z292,Z3733,(R Z7803 u118 118),Z292⟩,⟨Z1355,Z4696,Z1355,Z1355⟩,⟨Z2083,(R Z5389 u84 84),Z2083,Z2083⟩,⟨Z2843,Z6554,Z2843,Z2843⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4049 u12 12) u76 76),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u93 Z1495 93),(R (R Z4961 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u107 Z2274 107),Z5643,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3026,(R (R Z6712 u64 64) u128 128),Z3026,Z3026⟩⟩,⟨⟨Z959,Z4132,Z959,Z959⟩,⟨Z1733,(R (R Z5050 u12 12) u76 76),Z1733,Z1733⟩,⟨(R u49 Z2495 49),Z6014,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3211,(R (R (R Z7030 u64 64) u118 118) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3560,Z7612,(R u1 Z104 1)⟩,⟨(R u24 Z1208 24),Z4436,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z1937,Z5309,Z1937,Z1937⟩,⟨Z2666,Z6352,Z2666,Z2666⟩⟩,⟨⟨Z343,Z3773,(R (R (R Z7848 u64 64) u118 118) u128 128),Z343⟩,⟨Z1388,(R (R (R Z4905 u12 12) u76 76) u84 84),Z1388,Z1388⟩,⟨Z2152,Z5433,Z2152,Z2152⟩,⟨(R u49 Z2895 49),Z6588,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z696 u46 46),(R (R Z4067 u12 12) u76 76),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u93 Z1527 93),(R (R Z4979 u12 12) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2318 109),Z5721,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3052,Z6807,Z3052,Z3052⟩⟩,⟨⟨(R u24 Z995 24),Z4200,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1763,(R Z5073 u84 84),Z1763,Z1763⟩,⟨(R u113 Z2514 113),Z6060,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3324,Z7238,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3382,(R Z7372 u118 118),(R u65 Z22 65)⟩,⟨(R u93 Z1077 93),(R Z4274 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1831,Z5146,Z1831,Z1831⟩,⟨(R u113 Z2552 113),Z6114,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3635,(R (R (R Z7726 u64 64) u118 118) u128 128),(R (R Z191 u76 76) u84 84)⟩,⟨Z1304,Z4552,Z1304,Z1304⟩,⟨(R u39 Z1993 39),(R Z5342 u84 84),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2752,(R Z6432 u118 118),Z2752,Z2752⟩⟩,⟨⟨(R u65 Z441 65),Z3847,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1428,(R (R Z4927 u12 12) u76 76),Z1428,Z1428⟩,⟨(R u107 Z2217 107),Z5531,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z2973,Z6632,Z2973,Z2973⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z4087 u12 12) u76 76),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u29 Z1569 29),(R (R Z5003 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2381,Z5864,Z2381,Z2381⟩,⟨Z3087,Z6857,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3458,(R Z7517 u118 118),(R u1 Z39 1)⟩,⟨(R Z1142 u88 88),Z4318,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1852,(R Z5206 u84 84),Z1852,Z1852⟩,⟨(R u113 Z2602 113),Z6156,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3684,(R (R Z7768 u64 64) u128 128),(R u72 Z276 72)⟩,⟨Z1341,Z4618,Z1341,Z1341⟩,⟨(R Z2056 u8 8),(R Z5372 u84 84),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2818,Z6528,Z2818,Z2818⟩⟩,⟨⟨(R Z506 u76 76),Z3875,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1483 29),(R (R (R Z4947 u12 12) u76 76) u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u107 Z2241 107),Z5596,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2993,(R Z6676 u118 118),Z2993,Z2993⟩⟩,⟨⟨Z926,(R (R Z4113 u12 12) u76 76),Z926,Z926⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5025 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z5988,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6954 u118 118),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3503,(R (R Z7563 u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z1186,Z4366,Z1186,Z1186⟩,⟨Z1868,Z5254,Z1868,Z1868⟩,⟨Z2647,Z6252,Z2647,Z2647⟩⟩,⟨⟨Z314,Z3741,(R (R Z7816 u64 64) u128 128),Z314⟩,⟨Z1359,Z4712,Z1359,Z1359⟩,⟨(R u109 (R u107 Z2110 107) 109),(R Z5409 u84 84),(R u109 (R u107 Z2110 107) 109),(R u109 (R u107 Z2110 107) 109)⟩,⟨(R u24 Z2850 24),(R (R Z6565 u64 64) u128 128),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4053 u12 12) u76 76),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1499 93),(R (R Z4965 u12 12) u76 76),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2282,Z5653,Z2282,Z2282⟩,⟨(R u107 Z3031 107),(R (R Z6747 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z980,Z4152,Z980,Z980⟩,⟨Z1737,(R (R Z5054 u12 12) u76 76),Z1737,Z1737⟩,⟨(R u49 Z2500 49),(R (R Z6026 u64 64) u128 128),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R Z3235 u64 64),(R (R Z7106 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3575,(R (R Z7622 u64 64) u128 128),(R u65 Z118 65)⟩,⟨(R u24 Z1216 24),Z4458,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R Z1946 u46 46),(R Z5313 u84 84),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2676 u84 84),Z6368,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R u72 Z383 72),Z3795,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1406,(R (R Z4909 u12 12) u76 76),Z1406,Z1406⟩,⟨(R Z2161 u46 46),Z5457,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u113 Z2933 113),(R (R Z6599 u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z722,(R (R Z4071 u12 12) u76 76),Z722,Z722⟩,⟨(R u93 Z1531 93),(R (R Z4984 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2322 109),Z5746,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3060,Z6811,Z3060,Z3060⟩⟩,⟨⟨Z999,Z4215,Z999,Z999⟩,⟨(R u107 Z1800 107),(R Z5083 u84 84),(R u107 Z1800 107),(R u107 Z1800 107)⟩,⟨(R u113 Z2518 113),Z6068,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3328,Z7250,Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3339,(R Z7273 u118 118),(R u1 Z6 1)⟩,⟨Z1004,Z4240,Z1004,Z1004⟩,⟨Z1820,Z5093,Z1820,Z1820⟩,⟨(R u49 Z2524 49),Z6080,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z129 65),Z3591,Z7689,(R u65 Z129 65)⟩,⟨(R u24 (R Z1225 u8 8) 24),Z4500,(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨Z1968,(R Z5322 u84 84),Z1968,Z1968⟩,⟨(R u49 Z2682 49),(R (R Z6400 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z392 72),Z3811,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1411,(R (R Z4916 u12 12) u76 76),Z1411,Z1411⟩,⟨Z2177,Z5469,Z2177,Z2177⟩,⟨Z2953,(R Z6610 u118 118),Z2953,Z2953⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4076 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1536 93),(R (R Z4990 u12 12) u76 76),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2328 109),Z5783,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3068,Z6830,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3417,(R (R Z7387 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u24 Z1096 24),(R Z4294 u84 84),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1836,Z5160,Z1836,Z1836⟩,⟨Z2575,Z6130,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z221 65),Z3644,Z7742,(R u65 Z221 65)⟩,⟨Z1321,Z4580,Z1321,Z1321⟩,⟨(R u39 Z2003 39),(R Z5350 u84 84),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2789,Z6444,Z2789,Z2789⟩⟩,⟨⟨Z476,Z3854,Z476,Z476⟩,⟨Z1443,(R (R Z4934 u12 12) u76 76),Z1443,Z1443⟩,⟨(R u107 Z2225 107),Z5567,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z2982,(R (R Z6650 u64 64) u128 128),Z2982,Z2982⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4096 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1591 93),(R (R Z5010 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z5919,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3098,(R Z6869 u118 118),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3465,(R (R Z7530 u64 64) u128 128),(R u1 Z44 1)⟩,⟨(R (R Z1147 u88 88) u118 118),Z4334,(R (R Z1147 u88 88) u118 118),(R (R Z1147 u88 88) u118 118)⟩,⟨Z1857,Z5219,Z1857,Z1857⟩,⟨(R u113 Z2613 113),Z6182,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3708,(R Z7782 u118 118),(R u72 Z285 72)⟩,⟨Z1346,Z4662,Z1346,Z1346⟩,⟨(R u72 Z2071 72),(R Z5379 u84 84),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R Z2834 u103 103),Z6538,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z511 u76 76),Z3880,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1488 93),(R (R Z4952 u12 12) u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2259,Z5614,Z2259,Z2259⟩,⟨Z2998,Z6696,Z2998,Z2998⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4118 u12 12) u76 76),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5038 u12 12) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u80 Z2474 80),Z5998,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7008 u64 64) u128 128),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3525,(R Z7583 u118 118),(R u1 Z91 1)⟩,⟨(R Z1197 u88 88),Z4412,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z1905 109),Z5267,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2652,Z6272,Z2652,Z2652⟩⟩,⟨⟨(R Z321 u8 8),Z3762,(R (R (R Z7826 u64 64) u118 118) u128 128),(R Z321 u8 8)⟩,⟨Z1369,Z4722,Z1369,Z1369⟩,⟨Z2136,(R Z5415 u84 84),Z2136,Z2136⟩,⟨Z2872,Z6572,Z2872,Z2872⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z4060 u12 12) u76 76) u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1504 29),(R (R Z4970 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2305 45),Z5704,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u107 Z3037 107),Z6793,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z986 u84 84),Z4180,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1755,Z5059,Z1755,Z1755⟩,⟨(R u113 Z2507 113),Z6036,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3261 u128 128),(R Z7153 u118 118),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3355,(R (R Z7282 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u24 Z1008 24),Z4252,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1824,Z5112,Z1824,Z1824⟩,⟨(R u49 Z2528 49),Z6088,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),Z3615,(R (R Z7704 u64 64) u128 128),(R (R Z163 u8 8) u12 12)⟩,⟨(R u29 Z1255 29),Z4516,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z1974 u118 118),(R Z5328 u84 84),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2736,Z6412,Z2736,Z2736⟩⟩,⟨⟨Z406,Z3817,Z406,Z406⟩,⟨Z1415,(R (R Z4920 u12 12) u76 76),Z1415,Z1415⟩,⟨Z2182,Z5480,Z2182,Z2182⟩,⟨Z2964,Z6620,Z2964,Z2964⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4080 u12 12) u76 76),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1556 29),(R (R Z4995 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2359 109),Z5799,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3076,Z6840,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3427,Z7495,(R u65 Z31 65)⟩,⟨Z1105,(R Z4304 u84 84),Z1105,Z1105⟩,⟨Z1845,Z5187,Z1845,Z1845⟩,⟨(R u49 Z2579 49),Z6138,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z255,Z3652,Z7751,Z255⟩,⟨Z1328,Z4596,Z1328,Z1328⟩,⟨(R u39 Z2033 39),(R Z5358 u84 84),(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨(R u39 Z2797 39),Z6500,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z491,Z3860,Z491,Z491⟩,⟨(R Z1462 u76 76),(R (R (R Z4938 u12 12) u76 76) u84 84),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u107 Z2232 107),Z5577,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2986,Z6658,Z2986,Z2986⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4106 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1595 93),(R (R Z5016 u12 12) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2411 109),Z5960,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3102,(R (R Z6880 u64 64) u128 128),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3491,Z7546,(R u65 Z64 65)⟩,⟨(R u24 Z1152 24),Z4350,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1861,Z5230,Z1861,Z1861⟩,⟨(R u113 Z2617 113),Z6200,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3729,(R (R Z7795 u64 64) u128 128),(R u72 Z289 72)⟩,⟨Z1350,Z4671,Z1350,Z1350⟩,⟨(R u72 Z2075 72),(R Z5386 u84 84),(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨(R Z2839 u103 103),Z6548,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R Z536 u12 12) u43 43),Z3884,(R (R Z536 u12 12) u43 43),(R (R Z536 u12 12) u43 43)⟩,⟨(R u93 Z1492 93),(R (R Z4956 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u107 Z2270 107),Z5635,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3012,(R (R Z6706 u64 64) u128 128),Z3012,Z3012⟩⟩,⟨⟨Z941,Z4124,Z941,Z941⟩,⟨Z1727,(R (R Z5047 u12 12) u76 76),Z1727,Z1727⟩,⟨(R u49 Z2490 49),Z6008,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3207 u128 128),(R (R Z7021 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3550,(R (R Z7604 u64 64) u128 128),(R u1 Z101 1)⟩,⟨(R u24 Z1203 24),Z4420,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1930,Z5303,Z1930,Z1930⟩,⟨Z2660,Z6288,Z2660,Z2660⟩⟩,⟨⟨(R u72 Z332 72),Z3767,(R (R (R Z7836 u64 64) u118 118) u128 128),(R u72 Z332 72)⟩,⟨Z1380,Z4731,Z1380,Z1380⟩,⟨Z2146,Z5426,Z2146,Z2146⟩,⟨(R (R Z2891 u88 88) u128 128),(R Z6582 u118 118),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z671,(R (R Z4064 u12 12) u76 76),Z671,Z671⟩,⟨(R u29 Z1508 29),(R (R Z4976 u12 12) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2315 109),Z5713,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3044 107),Z6799,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z992,Z4194,Z992,Z992⟩,⟨Z1760,Z5070,Z1760,Z1760⟩,⟨(R u113 Z2511 113),Z6050,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3319,(R Z7210 u118 118),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3373,(R (R Z7352 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1065,(R Z4262 u84 84),Z1065,Z1065⟩,⟨Z1828,Z5127,Z1828,Z1828⟩,⟨(R u49 Z2532 49),(R (R Z6098 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z167 u8 8) u12 12),Z3620,Z7715,(R (R Z167 u8 8) u12 12)⟩,⟨(R u93 Z1287 93),Z4540,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1983 39),(R Z5336 u84 84),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2749,Z6426,Z2749,Z2749⟩⟩,⟨⟨(R u1 Z420 1),Z3842,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1422,(R (R Z4924 u12 12) u76 76),Z1422,Z1422⟩,⟨Z2186,Z5501,Z2186,Z2186⟩,⟨Z2969,(R (R Z6626 u64 64) u128 128),Z2969,Z2969⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R (R Z4084 u12 12) u76 76),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u29 Z1566 29),(R (R Z5000 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2363 109),Z5844,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3081,Z6848,Z3081,Z3081⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3454,Z7513,(R u1 Z36 1)⟩,⟨Z1114,(R Z4312 u84 84),Z1114,Z1114⟩,⟨Z1849,(R Z5198 u84 84),Z1849,Z1849⟩,⟨(R u49 Z2589 49),(R Z6150 u118 118),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z267,Z3677,(R (R (R Z7762 u64 64) u118 118) u128 128),Z267⟩,⟨Z1335,Z4612,Z1335,Z1335⟩,⟨Z2041,(R Z5368 u84 84),Z2041,Z2041⟩,⟨Z2809,Z6518,Z2809,Z2809⟩⟩,⟨⟨Z503,Z3868,Z503,Z503⟩,⟨(R u29 Z1468 29),(R (R (R Z4942 u12 12) u76 76) u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u107 Z2238 107),Z5591,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2990,(R (R Z6670 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨Z906,(R (R Z4110 u12 12) u76 76),Z906,Z906⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z5020 u12 12) u76 76),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2435,Z5978,Z2435,Z2435⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6916 u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3498,(R Z7552 u118 118),(R u65 Z68 65)⟩,⟨Z1161,Z4360,Z1161,Z1161⟩,⟨Z1865,Z5246,Z1865,Z1865⟩,⟨Z2644,Z6220,Z2644,Z2644⟩⟩,⟨⟨Z293,Z3735,(R (R Z7807 u64 64) u128 128),Z293⟩,⟨Z1356,Z4703,Z1356,Z1356⟩,⟨(R u45 Z2089 45),(R Z5399 u84 84),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u24 Z2844 24),Z6556,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z555,(R (R Z4050 u12 12) u76 76),Z555,Z555⟩,⟨(R u93 Z1496 93),(R (R Z4962 u12 12) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u107 Z2276 107),Z5644,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3028 107),(R Z6726 u118 118),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z960,Z4136,Z960,Z960⟩,⟨Z1734,(R (R Z5051 u12 12) u76 76),Z1734,Z1734⟩,⟨(R u49 Z2496 49),Z6016,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3232 u64 64),Z7082,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3564,(R Z7613 u118 118),(R u65 Z115 65)⟩,⟨(R u24 Z1210 24),Z4442,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z1940,Z5310,Z1940,Z1940⟩,⟨Z2668,Z6358,Z2668,Z2668⟩⟩,⟨⟨(R Z352 u103 103),Z3774,(R (R Z7850 u64 64) u128 128),(R Z352 u103 103)⟩,⟨Z1394,(R (R Z4906 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2156,Z5441,Z2156,Z2156⟩,⟨(R u49 Z2901 49),Z6592,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4068 u12 12) u76 76),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1528 93),(R (R Z4980 u12 12) u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2319 109),Z5734,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3054,Z6808,Z3054,Z3054⟩⟩,⟨⟨(R u24 Z996 24),Z4204,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1765,(R Z5074 u84 84),Z1765,Z1765⟩,⟨(R u113 Z2515 113),Z6062,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3325,Z7240,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3384,(R (R Z7376 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u93 Z1082 93),(R Z4276 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1832,Z5152,Z1832,Z1832⟩,⟨(R u113 Z2556 113),Z6118,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3637,(R (R Z7729 u64 64) u128 128),(R u1 Z195 1)⟩,⟨Z1307,Z4555,Z1307,Z1307⟩,⟨(R u39 Z1996 39),(R Z5345 u84 84),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2754,Z6434,Z2754,Z2754⟩⟩,⟨⟨Z455,Z3848,Z455,Z455⟩,⟨Z1431,(R (R Z4928 u12 12) u76 76),Z1431,Z1431⟩,⟨(R u107 Z2218 107),Z5537,(R u107 Z2218 107),(R u107 Z2218 107)⟩,⟨Z2975,(R Z6636 u118 118),Z2975,Z2975⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4088 u12 12) u76 76),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1580 93),(R (R Z5005 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2382,Z5865,Z2382,Z2382⟩,⟨Z3088,(R Z6858 u118 118),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3460,Z7519,(R u1 Z40 1)⟩,⟨(R (R Z1143 u88 88) u118 118),Z4320,(R (R Z1143 u88 88) u118 118),(R (R Z1143 u88 88) u118 118)⟩,⟨Z1853,(R Z5207 u84 84),Z1853,Z1853⟩,⟨(R u113 Z2603 113),Z6160,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3691,Z7770,(R u72 Z277 72)⟩,⟨Z1342,Z4619,Z1342,Z1342⟩,⟨Z2067,(R Z5373 u84 84),Z2067,Z2067⟩,⟨Z2820,(R (R Z6530 u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨(R Z507 u76 76),Z3876,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1484 93),(R (R (R Z4948 u12 12) u76 76) u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2242,Z5598,Z2242,Z2242⟩,⟨Z2994,(R Z6680 u118 118),Z2994,Z2994⟩⟩,⟨⟨Z927,(R (R Z4114 u12 12) u76 76),Z927,Z927⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5026 u12 12) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z5990,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6958 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z87,Z3505,(R (R Z7565 u64 64) u128 128),Z87⟩,⟨Z1187,Z4368,Z1187,Z1187⟩,⟨Z1869,Z5255,Z1869,Z1869⟩,⟨Z2648,Z6254,Z2648,Z2648⟩⟩,⟨⟨(R u39 Z315 39),Z3756,(R (R Z7817 u64 64) u128 128),(R u39 Z315 39)⟩,⟨Z1360,Z4714,Z1360,Z1360⟩,⟨(R u109 Z2115 109),(R Z5411 u84 84),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2852,(R (R Z6566 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4054 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1500,(R (R Z4966 u12 12) u76 76),Z1500,Z1500⟩,⟨Z2285,Z5658,Z2285,Z2285⟩,⟨Z3032,Z6750,Z3032,Z3032⟩⟩,⟨⟨Z982,Z4156,Z982,Z982⟩,⟨Z1749,(R (R Z5055 u12 12) u76 76),Z1749,Z1749⟩,⟨(R u49 Z2502 49),(R (R Z6028 u64 64) u128 128),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3237,(R (R Z7127 u64 64) u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3581,(R (R (R Z7626 u64 64) u118 118) u128 128),(R u65 Z125 65)⟩,⟨(R u24 Z1219 24),Z4462,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R Z1948 u46 46),(R Z5314 u84 84),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2677 u84 84),Z6378,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3797,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1407,(R (R Z4910 u12 12) u76 76),Z1407,Z1407⟩,⟨(R Z2162 u46 46),Z5459,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z2942,(R (R Z6600 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨Z724,(R (R Z4072 u12 12) u76 76),Z724,Z724⟩,⟨(R u93 Z1532 93),(R (R Z4986 u12 12) u76 76),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2323 109),Z5754,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3061,Z6812,Z3061,Z3061⟩⟩,⟨⟨(R u24 Z1000 24),Z4216,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u107 Z1811 107),(R Z5084 u84 84),(R u107 Z1811 107),(R u107 Z1811 107)⟩,⟨(R u113 Z2519 113),Z6070,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3331,(R (R Z7256 u64 64) u128 128),Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3351,Z7275,(R u1 Z7 1)⟩,⟨Z1005,Z4244,Z1005,Z1005⟩,⟨Z1821,Z5099,Z1821,Z1821⟩,⟨(R u49 Z2525 49),(R Z6082 u118 118),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3596,Z7690,(R u65 Z130 65)⟩,⟨(R u24 (R Z1226 u8 8) 24),Z4510,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R Z1971 u118 118),(R Z5323 u84 84),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u113 Z2719 113),Z6406,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3813,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1412,(R (R Z4917 u12 12) u76 76),Z1412,Z1412⟩,⟨Z2178,Z5474,Z2178,Z2178⟩,⟨Z2958,(R Z6612 u118 118),Z2958,Z2958⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4077 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1553,(R (R Z4991 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u109 Z2356 109),Z5786,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3072,Z6831,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3418,(R (R (R Z7391 u64 64) u118 118) u128 128),(R u65 Z28 65)⟩,⟨(R u24 Z1098 24),(R Z4297 u84 84),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1837,Z5173,Z1837,Z1837⟩,⟨(R u49 Z2576 49),Z6132,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3647,(R Z7743 u118 118),(R u65 Z233 65)⟩,⟨Z1322,Z4584,Z1322,Z1322⟩,⟨Z2030,(R Z5351 u84 84),Z2030,Z2030⟩,⟨Z2792,(R (R Z6448 u64 64) u128 128),Z2792,Z2792⟩⟩,⟨⟨Z477,Z3855,Z477,Z477⟩,⟨Z1446,(R (R Z4935 u12 12) u76 76),Z1446,Z1446⟩,⟨(R u107 Z2229 107),Z5568,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2983,(R (R Z6651 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4101 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1592 93),(R (R Z5011 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z5950 u64 64) u128 128),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨(R Z3099 u128 128),(R (R Z6873 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3467,Z7532,(R u1 Z45 1)⟩,⟨Z1148,Z4336,Z1148,Z1148⟩,⟨Z1858,Z5220,Z1858,Z1858⟩,⟨(R u113 Z2614 113),Z6184,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3710,(R (R Z7786 u64 64) u128 128),(R u72 Z286 72)⟩,⟨Z1347,Z4666,Z1347,Z1347⟩,⟨(R u72 Z2072 72),(R Z5380 u84 84),(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R Z2836 u103 103),Z6540,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z512,Z3881,Z512,Z512⟩,⟨(R u93 Z1489 93),(R (R Z4953 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2266 u12 12) u43 43),Z5621,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z2999,(R (R Z6698 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4119 u12 12) u76 76),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5039 u12 12) u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u80 Z2476 80),Z6000,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7009,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3545,(R (R Z7587 u64 64) u128 128),(R u1 Z92 1)⟩,⟨(R Z1198 u88 88),Z4414,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z1906 109),Z5274,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2653,(R Z6276 u118 118),Z2653,Z2653⟩⟩,⟨⟨(R u72 Z328 72),Z3763,(R (R Z7829 u64 64) u128 128),(R u72 Z328 72)⟩,⟨Z1370,Z4723,Z1370,Z1370⟩,⟨Z2140,(R Z5417 u84 84),Z2140,Z2140⟩,⟨(R (R (R Z2888 u88 88) u118 118) u128 128),Z6576,(R (R (R Z2888 u88 88) u118 118) u128 128),(R (R (R Z2888 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4061 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1505 29),(R (R Z4972 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R u45 Z2312 45) u46 46),Z5708,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨Z3038,Z6795,Z3038,Z3038⟩⟩,⟨⟨Z988,Z4184,Z988,Z988⟩,⟨Z1756,Z5064,Z1756,Z1756⟩,⟨(R u113 Z2508 113),Z6038,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3263,(R (R Z7157 u64 64) u128 128),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3357,(R (R (R Z7286 u64 64) u118 118) u128 128),(R u1 Z14 1)⟩,⟨Z1009,(R Z4254 u84 84),Z1009,Z1009⟩,⟨Z1825,Z5113,Z1825,Z1825⟩,⟨(R u49 Z2529 49),Z6090,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z164 u8 8),Z3616,(R Z7707 u118 118),(R Z164 u8 8)⟩,⟨Z1278,Z4520,Z1278,Z1278⟩,⟨(R Z1975 u118 118),(R Z5330 u84 84),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2742,Z6416,Z2742,Z2742⟩⟩,⟨⟨(R u1 Z408 1),Z3818,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1417,(R (R (R Z4921 u12 12) u76 76) u84 84),Z1417,Z1417⟩,⟨Z2183,Z5490,Z2183,Z2183⟩,⟨Z2965,Z6622,Z2965,Z2965⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4081 u12 12) u76 76),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1557 29),(R (R Z4997 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2360 109),Z5807,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3077 u64 64),(R Z6843 u118 118),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3430,(R Z7496 u118 118),(R u65 Z32 65)⟩,⟨(R u24 Z1107 24),(R Z4306 u84 84),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1846,(R Z5195 u84 84),Z1846,Z1846⟩,⟨(R u49 Z2586 49),Z6144,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z256,Z3671,(R (R Z7753 u64 64) u128 128),Z256⟩,⟨Z1329,Z4602,Z1329,Z1329⟩,⟨(R u39 Z2035 39),(R Z5359 u84 84),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u39 Z2801 39),Z6508,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z492,Z3861,Z492,Z492⟩,⟨(R (R Z1463 u76 76) u84 84),(R (R (R Z4939 u12 12) u76 76) u84 84),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u107 Z2235 107),Z5578,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2987,Z6660,Z2987,Z2987⟩⟩,⟨⟨Z883,(R (R Z4107 u12 12) u76 76),Z883,Z883⟩,⟨Z1606,(R (R Z5017 u12 12) u76 76),Z1606,Z1606⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5964,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3103 u128 128),(R (R Z6882 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3493,(R Z7547 u118 118),(R u65 Z65 65)⟩,⟨(R u24 Z1154 24),Z4354,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1862,Z5231,Z1862,Z1862⟩,⟨Z2626,Z6208,Z2626,Z2626⟩⟩,⟨⟨Z290,Z3730,(R Z7798 u118 118),Z290⟩,⟨Z1353,Z4672,Z1353,Z1353⟩,⟨(R u72 Z2076 72),(R Z5387 u84 84),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2840,(R Z6550 u118 118),Z2840,Z2840⟩⟩,⟨⟨Z550,Z3885,Z550,Z550⟩,⟨(R u93 Z1493 93),(R (R Z4957 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u107 Z2271 107),Z5636,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3017,(R (R Z6708 u64 64) u128 128),Z3017,Z3017⟩⟩,⟨⟨Z957,(R Z4128 u84 84),Z957,Z957⟩,⟨Z1729,(R (R Z5048 u12 12) u76 76),Z1729,Z1729⟩,⟨(R u49 Z2492 49),(R Z6010 u118 118),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R (R Z3208 u118 118) u128 128),(R Z7022 u118 118),(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3551,(R Z7607 u118 118),(R u1 Z102 1)⟩,⟨(R u24 Z1205 24),Z4430,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1934,Z5304,Z1934,Z1934⟩,⟨Z2662,(R (R Z6292 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨(R u72 Z334 72),Z3769,(R (R Z7842 u64 64) u128 128),(R u72 Z334 72)⟩,⟨Z1382,Z4732,Z1382,Z1382⟩,⟨Z2150,Z5427,Z2150,Z2150⟩,⟨(R (R (R Z2892 u88 88) u118 118) u128 128),(R Z6584 u118 118),(R (R (R Z2892 u88 88) u118 118) u128 128),(R (R (R Z2892 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R (R Z4065 u12 12) u76 76),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u29 Z1509 29),(R (R Z4977 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2316 109),Z5715,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3045 107),(R Z6801 u118 118),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z993,Z4196,Z993,Z993⟩,⟨Z1761,Z5071,Z1761,Z1761⟩,⟨(R u113 Z2512 113),Z6052,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3320,(R (R Z7214 u64 64) u128 128),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3375,(R (R Z7361 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u93 Z1070 93),(R Z4263 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1829,Z5136,Z1829,Z1829⟩,⟨(R u113 Z2550 113),(R (R Z6100 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u72 Z174 72),Z3632,(R (R Z7717 u64 64) u128 128),(R u72 Z174 72)⟩,⟨(R u93 Z1292 93),Z4547,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1984 39),(R Z5340 u84 84),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2750,Z6428,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z434 65),Z3843,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1424,(R (R Z4925 u12 12) u76 76),Z1424,Z1424⟩,⟨Z2187,Z5504,Z2187,Z2187⟩,⟨Z2970,(R (R Z6627 u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z4085 u12 12) u76 76),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u29 Z1567 29),(R (R Z5001 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2364 109),Z5845,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3082,(R Z6851 u118 118),Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3455,Z7515,(R u1 Z37 1)⟩,⟨Z1127,Z4314,Z1127,Z1127⟩,⟨Z1850,(R Z5204 u84 84),Z1850,Z1850⟩,⟨(R u49 Z2590 49),(R Z6152 u118 118),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3680,(R (R Z7765 u64 64) u128 128),(R Z270 u8 8)⟩,⟨Z1336,Z4615,Z1336,Z1336⟩,⟨Z2042,(R Z5369 u84 84),Z2042,Z2042⟩,⟨Z2815,Z6520,Z2815,Z2815⟩⟩,⟨⟨Z504,Z3873,Z504,Z504⟩,⟨(R u29 Z1473 29),(R (R (R Z4943 u12 12) u76 76) u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u107 Z2239 107),Z5593,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2991,(R (R Z6672 u64 64) u128 128),Z2991,Z2991⟩⟩,⟨⟨Z907,(R (R Z4111 u12 12) u76 76),Z907,Z907⟩,⟨Z1659,(R (R Z5022 u12 12) u76 76),Z1659,Z1659⟩,⟨(R (R Z2456 u46 46) u64 64),Z5980,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6931 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3500,(R (R Z7556 u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1164,Z4362,Z1164,Z1164⟩,⟨Z1866,Z5247,Z1866,Z1866⟩,⟨Z2645,(R (R Z6232 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨Z298,Z3737,(R (R (R Z7811 u64 64) u118 118) u128 128),Z298⟩,⟨Z1357,Z4704,Z1357,Z1357⟩,⟨(R u45 Z2090 45),(R Z5401 u84 84),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2846,Z6560,Z2846,Z2846⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4051 u12 12) u76 76),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1497 93),(R (R Z4963 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2279,Z5645,Z2279,Z2279⟩,⟨Z3029,(R (R Z6730 u64 64) u128 128),Z3029,Z3029⟩⟩,⟨⟨Z962,Z4140,Z962,Z962⟩,⟨Z1735,(R (R Z5052 u12 12) u76 76),Z1735,Z1735⟩,⟨(R u49 Z2497 49),Z6020,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3233 u64 64),Z7084,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3566,(R (R Z7617 u64 64) u128 128),(R u65 Z116 65)⟩,⟨(R u24 Z1212 24),Z4444,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1943,Z5311,Z1943,Z1943⟩,⟨Z2671,Z6362,Z2671,Z2671⟩⟩,⟨⟨(R u72 Z380 72),Z3793,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1395,(R (R Z4907 u12 12) u76 76),Z1395,Z1395⟩,⟨(R Z2157 u46 46),Z5454,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u49 Z2907 49),Z6596,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u80 Z710 80),(R (R Z4069 u12 12) u76 76),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1529 93),(R (R Z4981 u12 12) u76 76),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2320 109),Z5743,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3055,Z6809,Z3055,Z3055⟩⟩,⟨⟨Z997,Z4208,Z997,Z997⟩,⟨(R Z1789 u43 43),(R Z5075 u84 84),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u113 Z2516 113),Z6064,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3326,Z7241,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3385,(R Z7378 u118 118),(R u65 Z24 65)⟩,⟨(R u93 Z1083 93),(R Z4277 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1833,Z5153,Z1833,Z1833⟩,⟨(R u113 Z2557 113),Z6120,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3639,(R (R Z7731 u64 64) u128 128),(R u1 Z200 1)⟩,⟨Z1310,Z4556,Z1310,Z1310⟩,⟨(R u39 Z1998 39),(R Z5347 u84 84),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2755,Z6436,Z2755,Z2755⟩⟩,⟨⟨Z459,Z3849,Z459,Z459⟩,⟨(R Z1437 u12 12),(R (R Z4930 u12 12) u76 76),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u107 Z2219 107),Z5546,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z2976,Z6640,Z2976,Z2976⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4093 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1581 93),(R (R Z5007 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z5866,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3092,(R (R Z6862 u64 64) u128 128),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3462,(R (R Z7521 u64 64) u128 128),(R u1 Z41 1)⟩,⟨(R (R Z1144 u88 88) u118 118),Z4328,(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,⟨Z1854,Z5209,Z1854,Z1854⟩,⟨(R u113 Z2604 113),Z6164,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z281,Z3697,(R Z7771 u118 118),Z281⟩,⟨Z1343,Z4620,Z1343,Z1343⟩,⟨Z2068,(R Z5375 u84 84),Z2068,Z2068⟩,⟨Z2822,(R (R Z6532 u64 64) u128 128),Z2822,Z2822⟩⟩,⟨⟨(R Z508 u76 76),Z3877,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1485 93),(R (R (R Z4949 u12 12) u76 76) u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2253,Z5603,Z2253,Z2253⟩,⟨Z2995,(R (R (R Z6686 u64 64) u118 118) u128 128),Z2995,Z2995⟩⟩,⟨⟨Z929,(R (R Z4115 u12 12) u76 76),Z929,Z929⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5027 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z5992,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6991 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨Z88,Z3506,Z7578,Z88⟩,⟨Z1193,Z4374,Z1193,Z1193⟩,⟨Z1870,Z5257,Z1870,Z1870⟩,⟨Z2649,Z6256,Z2649,Z2649⟩⟩,⟨⟨Z317,Z3758,(R Z7818 u118 118),Z317⟩,⟨Z1363,Z4715,Z1363,Z1363⟩,⟨(R u109 Z2116 109),(R Z5412 u84 84),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u24 Z2853 24),(R (R Z6567 u64 64) u128 128),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z618,(R (R Z4055 u12 12) u76 76),Z618,Z618⟩,⟨(R u29 Z1501 29),(R (R Z4967 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2294 u76 76),Z5668,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u107 Z3033 107),(R (R Z6763 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z983 u84 84),Z4164,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1750,(R (R Z5056 u12 12) u76 76),Z1750,Z1750⟩,⟨(R u49 Z2504 49),Z6030,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨(R Z3258 u128 128),(R (R Z7136 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3582,(R (R Z7629 u64 64) u128 128),(R u65 Z126 65)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z4466,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z1951,(R Z5317 u84 84),Z1951,Z1951⟩,⟨(R Z2678 u84 84),(R Z6382 u118 118),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u72 Z386 72),Z3799,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1408,(R (R Z4911 u12 12) u76 76),Z1408,Z1408⟩,⟨Z2170,Z5460,Z2170,Z2170⟩,⟨Z2946,Z6604,Z2946,Z2946⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4073 u12 12) u76 76),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1533 93),(R (R Z4987 u12 12) u76 76),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2324 109),Z5757,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3062,(R Z6813 u118 118),Z3062,Z3062⟩⟩,⟨⟨(R u24 Z1001 24),Z4219,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1814 u103 103),(R Z5085 u84 84),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2521 113),Z6074,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3333,(R (R Z7264 u64 64) u128 128),Z3333,Z3333⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38317 ok38317)
