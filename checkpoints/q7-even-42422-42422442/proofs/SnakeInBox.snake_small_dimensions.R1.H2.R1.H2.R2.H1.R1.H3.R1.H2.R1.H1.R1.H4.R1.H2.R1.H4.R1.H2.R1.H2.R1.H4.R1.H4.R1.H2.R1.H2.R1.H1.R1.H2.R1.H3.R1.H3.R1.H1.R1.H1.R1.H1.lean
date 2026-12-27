import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s36824 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473693) (lf 1130500274633703462) (lf 57349)) (node (lf 819750800901554310) (lf 98964502765620) (lf 1062927584633028622) (lf 819750800901554310)) (node (lf 869299194305118384) (lf 954848888547246108) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101321375) (lf 864786794422992942) (lf 15101321375) (lf 15101321375))) (node (node (lf 918828892453707908) (lf 3457353) (lf 134149814779916) (lf 918828892453707908)) (node (lf 97318524477583) (lf 117658683949142) (lf 792724797103849504) (lf 97318524477583)) (node (lf 130305886871749) (lf 7896026205547059920926) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040911015) (lf 98964503232564) (lf 16040911015) (lf 16040911015))) (node (node (lf 30238650343447) (lf 3473791) (lf 96768163708966) (lf 30238650343447)) (node (lf 9002839869819446395028) (lf 774702707247513624) (lf 8781623053369664536624) (lf 9002839869819446395028)) (node (lf 134704738771155) (lf 98960878764072) (lf 134704738771155) (lf 134704738771155)) (node (lf 62129856946257) (lf 131948912164936) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 85837127663780156267462668) (lf 89620801503262) (lf 6493893502061884063756) (lf 85837127663780156267462668)) (node (lf 499755) (lf 7526983236581629083676) (lf 499755) (lf 499755)) (node (lf 6510288921) (lf 7822230229749414133804) (lf 6510288921) (lf 6510288921)) (node (lf 7986913337) (lf 1269792) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 7158066364012550996100) (lf 3408169) (lf 1130534360702631992) (lf 7158066364012550996100)) (node (lf 1400875) (lf 954868679756505152) (lf 9002803819577788989454) (lf 1400875)) (node (lf 97926681115941660810297348) (lf 8265096193911231774748) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 95665833754670) (lf 1892581) (lf 1892581))) (node (node (lf 5435940877) (lf 3424597) (lf 82473304375316) (lf 5435940877)) (node (lf 4362477615) (lf 8456732739) (lf 1098979471933243424) (lf 4362477615)) (node (lf 8707854109071898083468) (lf 86869740683294) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16108036324) (lf 7896125297933001785398) (lf 16108036324) (lf 16108036324))) (node (node (lf 118209782145171) (lf 918817891968114712) (lf 134152230699056) (lf 118209782145171)) (node (lf 101717107957911) (lf 8855247886883911794712) (lf 9002902928456405270596) (lf 101717107957911)) (node (lf 9003002018649834291348) (lf 1080969471201902632) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 132507191877809) (lf 954875276826361932) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 855771350710796430) (lf 100066497314856) (lf 972854491231813644) (lf 855771350710796430)) (node (lf 2056371) (lf 1008892084880736284) (lf 2056371) (lf 2056371)) (node (lf 778315) (lf 864785694777147436) (lf 778315) (lf 778315)) (node (lf 1024123) (lf 16846028880) (lf 1024123) (lf 1024123)))) (node (node (node (lf 2617434119) (lf 3244337) (lf 1130531064315183192) (lf 2617434119)) (node (lf 90673421184014633310388236) (lf 117660831105096) (lf 792714901499150356) (lf 90673421184014633310388236)) (node (lf 126457193447558) (lf 86866653413406) (lf 126457193447558) (lf 126457193447558)) (node (lf 7315726437) (lf 819754096684089396) (lf 7315726437) (lf 7315726437))) (node (node (lf 12013707411) (lf 3375457) (lf 91269531746326) (lf 12013707411)) (node (lf 131954281685166) (lf 711652306692849688) (lf 1108004263508508704) (lf 131954281685166)) (node (lf 62127843434569) (lf 8855401012569777553438) (lf 62127843434569) (lf 62127843434569)) (node (lf 110016382146554406048989228) (lf 1080963974449463350) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 48930482233367) (lf 819744752848519196) (lf 130855037943876) (lf 48930482233367)) (node (lf 9076653869361651826838) (lf 954846689523990552) (lf 9076897076931306881104) (lf 9076653869361651826838)) (node (lf 122610110881991) (lf 112158642372648) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577880243) (lf 1080981565829988430) (lf 16577880243) (lf 16577880243))) (node (node (lf 6509830173) (lf 864785697394393132) (lf 7674638245168773726220) (lf 6509830173)) (node (lf 12953559221) (lf 783712101901647900) (lf 12953559221) (lf 12953559221)) (node (lf 2056395) (lf 1008900880974069804) (lf 2056395) (lf 2056395)) (node (lf 8523751521) (lf 1130500272888872972) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 3020136461) (lf 3522875) (lf 1108019657007087732) (lf 3020136461)) (node (lf 8707709974640019669132) (lf 131948912164931) (lf 6789194535126662774806) (lf 8707709974640019669132)) (node (lf 1663051) (lf 783713201815928862) (lf 1663051) (lf 1663051)) (node (lf 9003074085041038983332) (lf 8855355988668131672116) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 86321931657349) (lf 3162479) (lf 14496235552) (lf 86321931657349)) (node (lf 93091568025198314593337380) (lf 954846689523728408) (lf 9076626837863919976486) (lf 93091568025198314593337380)) (node (lf 16309199059) (lf 1008900880973791272) (lf 16309199059) (lf 16309199059)) (node (lf 62129856700463) (lf 8855392024062220468288) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 118757524684948) (lf 107212853706780) (lf 127557845188696) (lf 118757524684948)) (node (lf 35737953443865) (lf 8265096191712208519192) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777753) (lf 123153624596520) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 1008923972731666518) (lf 2023543) (lf 2023543))) (node (node (lf 125906229436549) (lf 1080959579020197934) (lf 8781713105571002810380) (lf 125906229436549)) (node (lf 8523341855) (lf 7084369465202851627036) (lf 8523341855) (lf 8523341855)) (node (lf 15101304989) (lf 810743598760230958) (lf 15101304989) (lf 15101304989)) (node (lf 3375377) (lf 1130534358286712852) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204357) (lf 3408159) (lf 1130534359494672422) (lf 1204357)) (node (lf 26940786663461) (lf 107214598111286) (lf 6789140487533087719438) (lf 26940786663461)) (node (lf 106115490054320) (lf 85770363273244) (lf 106115490054320) (lf 106115490054320)) (node (lf 6510288977) (lf 963865983540854830) (lf 6510288977) (lf 6510288977))) (node (node (lf 5301985295) (lf 3457357) (lf 91268994875406) (lf 5301985295)) (node (lf 131403384938639) (lf 123156242071648) (lf 828759092217905184) (lf 131403384938639)) (node (lf 130306155323589) (lf 819742002056183838) (lf 130306155323589) (lf 130306155323589)) (node (lf 1908841) (lf 7822284278442500816950) (lf 1908841) (lf 1908841))) (node (node (lf 84023517546404981246148614) (lf 702645109250031640) (lf 118758396592166) (lf 84023517546404981246148614)) (node (lf 31339772698647) (lf 783709902878392344) (lf 9076897059339120836656) (lf 31339772698647)) (node (lf 121510599237781) (lf 98964368425000) (lf 121510599237781) (lf 121510599237781)) (node (lf 7584210993) (lf 1080980466318344264) (lf 7584210993) (lf 7584210993))) (node (node (lf 990895282651873428) (lf 1080971123556745246) (lf 8559928838321111941132) (lf 990895282651873428)) (node (lf 94905178124558540946620442) (lf 8855148809891132719132) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123709622509721) (lf 810742499248603180) (lf 123709622509721) (lf 123709622509721)) (node (lf 7986815033) (lf 11140382747) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 4630683653) (lf 3391789) (lf 1130531062973005892) (lf 4630683653)) (node (lf 15772000427) (lf 105564056027200) (lf 7674737325460087685134) (lf 15772000427)) (node (lf 1026937276964839618) (lf 963856090486456348) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1876131) (lf 8855401021365870575662) (lf 1876131) (lf 1876131))) (node (node (lf 3288604685) (lf 3408215) (lf 96766955749396) (lf 3288604685)) (node (lf 7583703085) (lf 6346382606463792283672) (lf 1044942872669356064) (lf 7583703085)) (node (lf 61028331806735) (lf 918821193724297246) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906726091) (lf 954863182198456374) (lf 15906726091) (lf 15906726091))) (node (node (lf 118209782145159) (lf 107212585271320) (lf 114361557975096) (lf 118209782145159)) (node (lf 101717107859607) (lf 819738699897421848) (lf 9002983993249698086980) (lf 101717107859607)) (node (lf 65426915254295) (lf 5235081256) (lf 65426915254295) (lf 65426915254295)) (node (lf 132506789224625) (lf 112158642389068) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 8191210140077751713934) (lf 112161125400616) (lf 6493992581253686394892) (lf 8191210140077751713934)) (node (lf 9224227824150015983770) (lf 6420241642551826022428) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827037) (lf 954857684640268332) (lf 1827037) (lf 1827037)) (node (lf 8389566573) (lf 16846225512) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 13355835527) (lf 3506485) (lf 1130533264412213352) (lf 13355835527)) (node (lf 97318390292621) (lf 10939777096) (lf 9002983966861419020308) (lf 97318390292621)) (node (lf 48933166964805) (lf 86869740421150) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852564549) (lf 864790092957876276) (lf 7852564549) (lf 7852564549))) (node (node (lf 14161436819) (lf 3514795) (lf 118757322850326) (lf 14161436819)) (node (lf 12282405043) (lf 711652308840333336) (lf 9076545771971115532324) (lf 12282405043)) (node (lf 5436448841) (lf 1008893186406088734) (lf 5436448841) (lf 5436448841)) (node (lf 132507057823949) (lf 105561572573248) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 48932092846101) (lf 85766739353628) (lf 118760544075846) (lf 48932092846101)) (node (lf 31339772813337) (lf 83571340017688) (lf 9076843038133824847960) (lf 31339772813337)) (node (lf 135804250415255) (lf 8322138152) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389566579) (lf 123153758814286) (lf 8389566579) (lf 8389566579))) (node (node (lf 303139) (lf 1080958479508570156) (lf 9002803818478277361676) (lf 303139)) (node (lf 12685058205) (lf 8264925057125391384604) (lf 12685058205) (lf 12685058205)) (node (lf 6510321749) (lf 8265096202707324796972) (lf 6510321749) (lf 6510321749)) (node (lf 1024065) (lf 1098955283147685900) (lf 1024065) (lf 1024065)))) (node (node (node (lf 95118293049483) (lf 3178821) (lf 9395503116) (lf 95118293049483)) (node (lf 26941189349391) (lf 13087244366) (lf 9076626829067826954262) (lf 26941189349391)) (node (lf 1053954476615417994) (lf 8855220868584682405918) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7047274535) (lf 98964368638004) (lf 7047274535) (lf 7047274535))) (node (node (lf 117108257235077) (lf 3252619) (lf 16375513120) (lf 117108257235077)) (node (lf 101716973740181) (lf 83571205537816) (lf 8781623047872106397734) (lf 101716973740181)) (node (lf 8929188018558074372242) (lf 864786790262095912) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 110620845065368920025317422) (lf 963875881829974080) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 237595) (lf 89620801191966) (lf 135254426697816) (lf 237595)) (node (lf 106115288719541) (lf 963853891463200792) (lf 106115288719541) (lf 106115288719541)) (node (lf 48934106603545) (lf 8456732712) (lf 48934106603545) (lf 48934106603545)) (node (lf 69826975031351) (lf 1080987064193646688) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1026919682161262724) (lf 95668451393582) (lf 6493929531958414721038) (lf 1026919682161262724)) (node (lf 12819292335) (lf 7896026204447548293148) (lf 12819292335) (lf 12819292335)) (node (lf 1826911) (lf 7527091332868290822190) (lf 1826911) (lf 1826911)) (node (lf 3490065) (lf 101165472088096) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204359) (lf 3522847) (lf 1130533260654116912) (lf 1204359)) (node (lf 57727649128487) (lf 100066497904694) (lf 7969741115451901263886) (lf 57727649128487)) (node (lf 680003) (lf 8265060165114212745244) (lf 680003) (lf 680003)) (node (lf 123709890961617) (lf 918829986730311726) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 783713206178758790) (lf 3408207) (lf 108861181181966) (lf 783713206178758790)) (node (lf 8781505959783715651726) (lf 123153758814275) (lf 1044931877552914464) (lf 8781505959783715651726)) (node (lf 130306960629957) (lf 7822284265248361283614) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129453998121) (lf 864791192469504054) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 87421443301511) (lf 89620398538776) (lf 135251071254566) (lf 87421443301511)) (node (lf 65424633258007) (lf 8264925054926368129048) (lf 8560262128882793775160) (lf 65424633258007)) (node (lf 134705007206597) (lf 963870381587218472) (lf 134705007206597) (lf 134705007206597)) (node (lf 7584194641) (lf 117656066375752) (lf 7584194641) (lf 7584194641))) (node (node (lf 18144022421519) (lf 89620801896478) (lf 6493920523659648335884) (lf 18144022421519)) (node (lf 1548443) (lf 783712100156768284) (lf 1548443) (lf 1548443)) (node (lf 119311374647448) (lf 8264961094718503436332) (lf 119311374647448) (lf 119311374647448)) (node (lf 958521) (lf 16845766704) (lf 958521) (lf 958521)))) (node (node (node (lf 13221601413) (lf 3359023) (lf 1107993270875504708) (lf 13221601413)) (node (lf 1417261) (lf 105561572532288) (lf 9002947934765865107470) (lf 1417261)) (node (lf 8412670172895966150788) (lf 1080949680798302236) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892515) (lf 1008901982499110958) (lf 1892515) (lf 1892515))) (node (node (lf 1225005489071439884) (lf 3539287) (lf 114359142055956) (lf 1225005489071439884)) (node (lf 91882494649641645491191848) (lf 7084252369413516525592) (lf 1071965570347876384) (lf 91882494649641645491191848)) (node (lf 100949364581849158054887438) (lf 1008893184392675358) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 9224444023324234301610) (lf 100064014483510) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7896026202252887867526) (lf 711654507528044572) (lf 130854232637496) (lf 7896026202252887867526)) (node (lf 135801968418967) (lf 819738703521300504) (lf 8560262136579375169606) (lf 135801968418967)) (node (lf 103366625961301253300994070) (lf 131948912115752) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1085498367919390896) (lf 1008918475039309900) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 2214846489) (lf 8322048040) (lf 8781388846397831544844) (lf 2214846489)) (node (lf 4362575901) (lf 7895981168451274506268) (lf 4362575901) (lf 4362575901)) (node (lf 1810587) (lf 94566322077740) (lf 1810587) (lf 1810587)) (node (lf 115457101795695841518534718) (lf 16846274670) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 891803995751956615) (lf 3424567) (lf 1130537662458789992) (lf 891803995751956615)) (node (lf 130304007577765) (lf 954875276826345539) (lf 792716001010778134) (lf 130304007577765)) (node (lf 57730333745223) (lf 7527046288075924013086) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241477) (lf 963869282075738164) (lf 15638241477) (lf 15638241477))) (node (node (lf 46731190542357) (lf 3342691) (lf 135249997512726) (lf 46731190542357)) (node (lf 16308953267) (lf 8855148807692109463576) (lf 9076590807967389319204) (lf 16308953267)) (node (lf 7583965257) (lf 783720896249823272) (lf 7583965257) (lf 7583965257)) (node (lf 1080994218402152652) (lf 918839885556187200) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 84628054252200188107210772) (lf 85767142006812) (lf 134153707094086) (lf 84628054252200188107210772)) (node (lf 31339772715033) (lf 918817895323631640) (lf 9076870068527682142312) (lf 31339772715033)) (node (lf 135804653068487) (lf 1080980466318344232) (lf 135804653068487) (lf 135804653068487)) (node (lf 7852433461) (lf 8265105231896812109908) (lf 7852433461) (lf 7852433461))) (node (node (lf 1400995) (lf 94568939765804) (lf 8560172032700990390284) (lf 1400995)) (node (lf 4362592303) (lf 7084360458003596869660) (lf 4362592303) (lf 4362592303)) (node (lf 6241820749) (lf 963864886713696300) (lf 6241820749) (lf 6241820749)) (node (lf 925793) (lf 1130494775464869902) (lf 925793) (lf 925793)))) (node (node (node (lf 112710479093893) (lf 3162439) (lf 101164465455116) (lf 112710479093893)) (node (lf 61026049777679) (lf 116559172304980) (lf 9076770944255903072278) (lf 61026049777679)) (node (lf 59928820162573) (lf 810734799177547806) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986798631) (lf 954862085371232308) (lf 7986798631) (lf 7986798631))) (node (node (lf 117110136348821) (lf 3416479) (lf 101166076067876) (lf 117110136348821)) (node (lf 101716973625493) (lf 6715389545532692463640) (lf 9002839867066505691184) (lf 101716973625493)) (node (lf 64327403610133) (lf 954858784151683112) (lf 64327403610133) (lf 64327403610133)) (node (lf 1080995317913796782) (lf 1080969472141819968) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1269907) (lf 810737553727979550) (lf 135255500439656) (lf 1269907)) (node (lf 864792845495992472) (lf 1008889887871205400) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 5973401673) (lf 783720898397323308) (lf 5973401673) (lf 5973401673)) (node (lf 135805928259766) (lf 10403020812) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 56628540153895) (lf 98960878886964) (lf 738668406630514702) (lf 56628540153895)) (node (lf 35737953509409) (lf 864776895597117468) (lf 35737953509409) (lf 35737953509409)) (node (lf 6510338079) (lf 819750798014988334) (lf 6510338079) (lf 6510338079)) (node (lf 3408153) (lf 127553751547936) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335435) (lf 3260711) (lf 1130511270958104632) (lf 1335435)) (node (lf 57728185999397) (lf 107215269199936) (lf 7674638246268285353998) (lf 57728185999397)) (node (lf 1728707) (lf 1008892084881047580) (lf 1728707) (lf 1728707)) (node (lf 123709958095056) (lf 954858784151945262) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 95668115988614) (lf 3539279) (lf 129751902421006) (lf 95668115988614)) (node (lf 26941189365801) (lf 131954482577520) (lf 891813885987192864) (lf 26941189365801)) (node (lf 8117504253868195217548) (lf 864777998329970718) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131957033582820) (lf 100063880216630) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 118207768879239) (lf 864774695835664408) (lf 114361021104176) (lf 118207768879239)) (node (lf 93696104730989123407855638) (lf 6715425574329711493144) (lf 9003083065844430651448) (lf 93696104730989123407855638)) (node (lf 8117540287063797563540) (lf 918839882200645672) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192107241) (lf 123153758814280) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 86441664369572614550798350) (lf 107213926793256) (lf 747674506507845644) (lf 86441664369572614550798350)) (node (lf 1564827) (lf 918820090991149084) (lf 1564827) (lf 1564827)) (node (lf 761939) (lf 864785691690139692) (lf 761939) (lf 761939)) (node (lf 860249) (lf 16845930564) (lf 860249) (lf 860249)))) (node (node (node (lf 882795696851353733) (lf 3506479) (lf 1130522267685158992) (lf 882795696851353733)) (node (lf 59926672416805) (lf 5235081283) (lf 8781713106670514438158) (lf 59926672416805)) (node (lf 98531217821732469624815622) (lf 783713199668396062) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990851) (lf 7084369478396991160372) (lf 1990851) (lf 1990851))) (node (node (lf 1225023082331373582) (lf 3473755) (lf 134150351650836) (lf 1225023082331373582)) (node (lf 132504104607917) (lf 8264843990133075312664) (lf 1071971067906097184) (lf 132504104607917)) (node (lf 44535523156041) (lf 8265096195010743402526) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129722466349) (lf 963870384137617462) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 18143619768341) (lf 774708756574732316) (lf 114362363281476) (lf 18143619768341)) (node (lf 7010591510958326464662) (lf 864774699660869656) (lf 9076870049835984470086) (lf 7010591510958326464662)) (node (lf 103367511432038389123694614) (lf 954875276826345512) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986913395) (lf 112158642765900) (lf 7986913395) (lf 7986913395))) (node (node (lf 6509830175) (lf 13087260712) (lf 7674593209172499939340) (lf 6509830175)) (node (lf 8389107765) (lf 774704906270769180) (lf 8389107765) (lf 8389107765)) (node (lf 1826971) (lf 7896125292435443646508) (lf 1826971) (lf 1826971)) (node (lf 8523849793) (lf 16846340214) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 11476787339) (lf 3391803) (lf 1130537662861443182) (lf 11476787339)) (node (lf 6936768500368374268044) (lf 112163273277516) (lf 1107967979624333334) (lf 6936768500368374268044)) (node (lf 57730333810761) (lf 774706005782396958) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906676901) (lf 98964502806580) (lf 15906676901) (lf 15906676901))) (node (node (lf 99516071190675) (lf 3178861) (lf 12348489760) (lf 99516071190675)) (node (lf 31339638579221) (lf 783709901133512728) (lf 9076843009546522525732) (lf 31339638579221)) (node (lf 16107839692) (lf 918828887084204072) (lf 16107839692) (lf 16107839692)) (node (lf 1080994217999302828) (lf 105561438404672) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 119307280507029) (lf 1008895937198424092) (lf 129756331606096) (lf 119307280507029)) (node (lf 4362543157) (lf 1080947480969461784) (lf 4362543157) (lf 4362543157)) (node (lf 9076798002144061571222) (lf 1080981565829988392) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 134706416484532) (lf 1080980467123880020) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 88253503491431971867082756) (lf 107214061240366) (lf 9076734909961325903884) (lf 88253503491431971867082756)) (node (lf 4228309023) (lf 7822230220953321111580) (lf 4228309023) (lf 4228309023)) (node (lf 6241755165) (lf 7084360467899201519662) (lf 6241755165) (lf 6241755165)) (node (lf 3449251) (lf 1071934784021946382) (lf 3449251) (lf 3449251)))) (node (node (node (lf 918820095354028164) (lf 3342663) (lf 118756651761676) (lf 918820095354028164)) (node (lf 91277957943850287122137102) (lf 116561319805012) (lf 828752495148040224) (lf 91277957943850287122137102)) (node (lf 100344827939109294114947084) (lf 810734802801426462) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257863) (lf 1008905280899776564) (lf 15638257863) (lf 15638257863))) (node (node (lf 7822230218758660702340) (lf 3359103) (lf 127554355527716) (lf 7822230218758660702340)) (node (lf 134702322458773) (lf 7822194189957278826520) (lf 9076689893756261417008) (lf 134702322458773)) (node (lf 102762974726248130400632852) (lf 95665833492520) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 131407344877742) (lf 1008918473160097864) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 85835946946058649289785356) (lf 864777994370547742) (lf 135256305746036) (lf 85835946946058649289785356)) (node (lf 105565532897432) (lf 711654505716105244) (lf 105565532897432) (lf 105565532897432)) (node (lf 53332287332377) (lf 783720901484331052) (lf 53332287332377) (lf 53332287332377)) (node (lf 1112522164304265398) (lf 10403086356) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 100617059360903) (lf 1080962877555081268) (lf 891790796242812942) (lf 100617059360903)) (node (lf 96716463925156082222497824) (lf 864776898684125212) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 8523604047) (lf 7822284274044454305838) (lf 8523604047) (lf 8523604047)) (node (lf 3522841) (lf 792723704772952100) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 548871) (lf 3490077) (lf 1130504672680280102) (lf 548871)) (node (lf 1035927981531652258) (lf 864791188510081078) (lf 1071934784021987342) (lf 1035927981531652258)) (node (lf 106115624304824) (lf 963856087936204828) (lf 106115624304824) (lf 106115624304824)) (node (lf 14967038111) (lf 918829986596061230) (lf 14967038111) (lf 14967038111))) (node (node (lf 1171471) (lf 3375437) (lf 135249326424076) (lf 1171471)) (node (lf 131403519221927) (lf 117656200593475) (lf 828753594659684384) (lf 131403519221927)) (node (lf 112713566560397) (lf 8264961087021922041886) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781959) (lf 864791188845625398) (lf 16577781959) (lf 16577781959))) (node (node (lf 47830836387863) (lf 3506559) (lf 101166210285606) (lf 47830836387863)) (node (lf 9002857884217955877012) (lf 6641611576436974796824) (lf 8707908134668730171440) (lf 9002857884217955877012)) (node (lf 119311307530389) (lf 918833285130780712) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129856946225) (lf 8322138184) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 103914386137229) (lf 86866653634590) (lf 7231763265011608305676) (lf 103914386137229)) (node (lf 516147) (lf 711654508266242076) (lf 516147) (lf 516147)) (node (lf 5973286937) (lf 7896017206044386557996) (lf 5973286937) (lf 5973286937)) (node (lf 974953) (lf 2056224) (lf 974953) (lf 974953)))) (node (node (node (lf 1089541) (lf 3424553) (lf 1130537659237564472) (lf 1089541)) (node (lf 3154485291) (lf 954870336271843392) (lf 9076590795872761413646) (lf 3154485291)) (node (lf 97926681115943859833552900) (lf 8855392004271011168284) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925349) (lf 95665967972398) (lf 1925349) (lf 1925349))) (node (node (lf 3288604687) (lf 3473749) (lf 9932374036) (lf 3288604687)) (node (lf 7583703087) (lf 13087260796) (lf 891820483057057824) (lf 7583703087)) (node (lf 61028331806795) (lf 86869874901022) (lf 61028331806795) (lf 61028331806795)) (node (lf 7449976939) (lf 8265060179407863906358) (lf 7449976939) (lf 7449976939))) (node (node (lf 100615985488007) (lf 83568118751256) (lf 135251742343216) (lf 100615985488007)) (node (lf 135802102669491) (lf 810731504132325400) (lf 9076689904751377694788) (lf 135802102669491)) (node (lf 1761367) (lf 105561438289960) (lf 1761367) (lf 1761367)) (node (lf 132507057856721) (lf 963882476215320652) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 999886538786652302) (lf 105564055535656) (lf 1044912086343483404) (lf 999886538786652302)) (node (lf 1400987) (lf 1080949679992406044) (lf 1400987) (lf 1400987)) (node (lf 1007711) (lf 864785694911365164) (lf 1007711) (lf 1007711)) (node (lf 1040507) (lf 14496784472) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4765048839) (lf 3375413) (lf 1130534362850115672) (lf 4765048839)) (node (lf 90673421238059478307651596) (lf 131954482479176) (lf 828743699054985236) (lf 90673421238059478307651596)) (node (lf 1035945575395639430) (lf 963857187447570462) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047258181) (lf 7822284277342989189172) (lf 7047258181) (lf 7047258181))) (node (node (lf 14161191059) (lf 3408225) (lf 96767089967126) (lf 14161191059)) (node (lf 131954281685164) (lf 6346391613663047041048) (lf 1071984262045827104) (lf 131954281685164)) (node (lf 5436465225) (lf 963857189998084126) (lf 5436465225) (lf 5436465225)) (node (lf 132507057873101) (lf 1080963974583681078) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 48932092846103) (lf 864780749122306076) (lf 134153572876356) (lf 48932092846103)) (node (lf 9076653868811560468630) (lf 1008889885857742872) (lf 8707908156658962727000) (lf 9076653868811560468630)) (node (lf 122610110881943) (lf 117653516173352) (lf 122610110881943) (lf 122610110881943)) (node (lf 16309182643) (lf 117656066375758) (lf 16309182643) (lf 16309182643))) (node (node (lf 4362346521) (lf 918841537910636588) (lf 7969786150348663422988) (lf 4362346521)) (node (lf 12953559213) (lf 7527055294175667142684) (lf 12953559213) (lf 12953559213)) (node (lf 1663131) (lf 1080958476085739564) (lf 1663131) (lf 1663131)) (node (lf 8523620417) (lf 1130531059214909452) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 5167620109) (lf 3350935) (lf 78074720927756) (lf 5167620109)) (node (lf 8707709976289488437388) (lf 131954482479182) (lf 9076590800270807924758) (lf 8707709976289488437388)) (node (lf 5302231115) (lf 7822203200455068467230) (lf 5302231115) (lf 5302231115)) (node (lf 1892455) (lf 918833288352202804) (lf 1892455) (lf 1892455))) (node (node (lf 99516339658901) (lf 3285391) (lf 15570108448) (lf 99516339658901)) (node (lf 93091568025198314593337364) (lf 963853888912687128) (lf 7674728331454972461094) (lf 93091568025198314593337364)) (node (lf 14295916691) (lf 1080958476085461032) (lf 14295916691) (lf 14295916691)) (node (lf 61030076637231) (lf 954868682440998976) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 972878684850667668) (lf 89620667678748) (lf 129756868477016) (lf 972878684850667668)) (node (lf 4362543145) (lf 954846692208443416) (lf 4362543145) (lf 4362543145)) (node (lf 53332287348821) (lf 123153758814248) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800663) (lf 1080981566635507798) (lf 8523800663) (lf 8523800663))) (node (node (lf 810742502000967812) (lf 1080971124630487086) (lf 9003074034455920082956) (lf 810742502000967812)) (node (lf 12953575607) (lf 819740898920677404) (lf 12953575607) (lf 12953575607)) (node (lf 14832804045) (lf 810743598894448686) (lf 14832804045) (lf 14832804045)) (node (lf 3408145) (lf 137998775877654) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335429) (lf 3440927) (lf 1130537658029604902) (lf 1335429)) (node (lf 31338833174565) (lf 963877534855512118) (lf 9002749776382260445198) (lf 31338833174565)) (node (lf 565315) (lf 918820091125661724) (lf 565315) (lf 565315)) (node (lf 6510223393) (lf 1080959575597318190) (lf 6510223393) (lf 6510223393))) (node (node (lf 43433863667727) (lf 3490125) (lf 96766553096206) (lf 43433863667727)) (node (lf 7010555477762724118670) (lf 123153624596547) (lf 882802288551657504) (lf 7010555477762724118670)) (node (lf 114912724033677) (lf 864777994706092062) (lf 114912724033677) (lf 114912724033677)) (node (lf 7047258185) (lf 7896071254737473241142) (lf 7047258185) (lf 7047258185))) (node (node (lf 87421443301523) (lf 878287699444989976) (lf 127554489745446) (lf 87421443301523)) (node (lf 65424767508519) (lf 7527055291976643887128) (lf 9002893914660080746552) (lf 65424767508519)) (node (lf 134704738771141) (lf 864791188308672552) (lf 134704738771141) (lf 134704738771141)) (node (lf 7584194665) (lf 116556554731592) (lf 7584194665) (lf 7584194665))) (node (node (lf 990895282651873420) (lf 89620801880094) (lf 8707502790911056789516) (lf 990895282651873420)) (node (lf 1564861) (lf 711654511353249820) (lf 1564861) (lf 1564861)) (node (lf 123709622493337) (lf 810742499382820908) (lf 123709622493337) (lf 123709622493337)) (node (lf 7986683961) (lf 11141341222) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 4630814725) (lf 3440941) (lf 1130533261996294212) (lf 4630814725)) (node (lf 11745452171) (lf 105561438314560) (lf 9076689875064563744782) (lf 11745452171)) (node (lf 954875284410613892) (lf 963856090620674076) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1925351) (lf 963865986091106350) (lf 1925351) (lf 1925351))) (node (node (lf 5436088333) (lf 3424599) (lf 101165002326036) (lf 5436088333)) (node (lf 4362477609) (lf 6420169582758764707864) (lf 936857579513495584) (lf 4362477609)) (node (lf 61028197523471) (lf 918821193858514974) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040943819) (lf 963870381587415094) (lf 16040943819) (lf 16040943819))) (node (node (lf 6715326495144419672198) (lf 89620399243288) (lf 118759604551736) (lf 6715326495144419672198)) (node (lf 135802102669479) (lf 8264961083723387158552) (lf 8707908145663846449220) (lf 135802102669479)) (node (lf 65426781003799) (lf 116553870278696) (lf 65426781003799) (lf 65426781003799)) (node (lf 1085498367919587536) (lf 954875279510765644) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 18144022470681) (lf 112163272884264) (lf 7231862344203410636812) (lf 18144022470681)) (node (lf 1548349) (lf 6715389547731715719196) (lf 1548349) (lf 1548349)) (node (lf 1810643) (lf 963864884029227052) (lf 1810643) (lf 1810643)) (node (lf 8389566525) (lf 15838961772) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 11208417415) (lf 3522869) (lf 1071984265065775208) (lf 11208417415)) (node (lf 130303739125925) (lf 8456306755) (lf 9003056024455457079316) (lf 130303739125925)) (node (lf 57729259987013) (lf 86869874638878) (lf 57729259987013) (lf 57729259987013)) (node (lf 6778560549) (lf 918833285130944564) (lf 6778560549) (lf 6778560549))) (node (node (lf 7748434236364146507923) (lf 3539297) (lf 127553416003606) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 7526983234382605828120) (lf 7969786163542802956324) (lf 12148170899)) (node (lf 6510223437) (lf 1080950780309930014) (lf 6510223437) (lf 6510223437)) (node (lf 132507057823917) (lf 918839882334961728) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 48932092911641) (lf 918823944650850332) (lf 127556637229126) (lf 48932092911641)) (node (lf 3825655861) (lf 918817892102406168) (lf 8781713147352444665944) (lf 3825655861)) (node (lf 135804116164807) (lf 8456355880) (lf 135804116164807) (lf 135804116164807)) (node (lf 7852679221) (lf 131949717749838) (lf 7852679221) (lf 7852679221))) (node (node (lf 319523) (lf 94568939749420) (lf 9076590794773249785868) (lf 319523)) (node (lf 12684992669) (lf 8855220867485170778140) (lf 12684992669) (lf 12684992669)) (node (lf 6510321741) (lf 954857687324721196) (lf 6510321741) (lf 6510321741)) (node (lf 8389533793) (lf 85221680873486) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 112710479093899) (lf 3195205) (lf 90169349013516) (lf 112710479093899)) (node (lf 26941189316623) (lf 8456355907) (lf 9002893895968383074326) (lf 26941189316623)) (node (lf 1679437) (lf 783713204902936606) (lf 1679437) (lf 1679437)) (node (lf 7986864231) (lf 98964502855732) (lf 7986864231) (lf 7986864231))) (node (node (lf 117110136316053) (lf 3449251) (lf 16509747232) (lf 117110136316053)) (node (lf 134702591025331) (lf 83571339755544) (lf 9076897053841562697766) (lf 134702591025331)) (node (lf 1744981) (lf 95662343831592) (lf 1744981) (lf 1744981)) (node (lf 132507192090799) (lf 1008911877969543232) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 253979) (lf 774708756708950046) (lf 129757942218856) (lf 253979)) (node (lf 101717107974297) (lf 963853891597418520) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287348809) (lf 7084333445201925619756) (lf 53332287348809) (lf 53332287348809)) (node (lf 135805995245751) (lf 1080987064327864416) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8412526040113556504708) (lf 107214061682734) (lf 7674521152677973508110) (lf 8412526040113556504708)) (node (lf 12819292319) (lf 8264961085922410414108) (lf 12819292319) (lf 12819292319)) (node (lf 6510338135) (lf 819750794927980590) (lf 6510338135) (lf 6510338135)) (node (lf 3522833) (lf 138001057775648) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335431) (lf 3195173) (lf 1130534360165761072) (lf 1335431)) (node (lf 57728185999399) (lf 100064014393398) (lf 6789194530728616263694) (lf 57728185999399)) (node (lf 1614019) (lf 8855355975473992138780) (lf 1614019) (lf 1614019)) (node (lf 1013431976714764496) (lf 7822338317239982850094) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 86871016292486) (lf 3440975) (lf 114358739402766) (lf 86871016292486)) (node (lf 8781505959783715618958) (lf 123158389571680) (lf 1062946276330831904) (lf 8781505959783715618958)) (node (lf 121509793800333) (lf 8265006123018195828766) (lf 121509793800333) (lf 121509793800333)) (node (lf 7047028777) (lf 100060793208886) (lf 7047028777) (lf 7047028777))) (node (node (lf 100615985504407) (lf 774708756306296856) (lf 101166881374256) (lf 100615985504407)) (node (lf 65424633159703) (lf 8855220865286147522584) (lf 9076770962947600744504) (lf 65424633159703)) (node (lf 121510330671253) (lf 1008906378532012072) (lf 121510330671253) (lf 121510330671253)) (node (lf 7584194609) (lf 117656200593480) (lf 7584194609) (lf 7584194609))) (node (node (lf 86440483642843358226989070) (lf 86869874860062) (lf 7305577262904345001996) (lf 86440483642843358226989070)) (node (lf 2056381) (lf 810733698323644444) (lf 2056381) (lf 2056381)) (node (lf 123159866687640) (lf 819749698503360556) (lf 123159866687640) (lf 123159866687640)) (node (lf 7852597337) (lf 12349300792) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 11074183301) (lf 3408175) (lf 1130538759554515012) (lf 11074183301)) (node (lf 26941055131685) (lf 107215269642304) (lf 9076734911060837531662) (lf 26941055131685)) (node (lf 1630279) (lf 1080949680932519964) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 1080959576402952238) (lf 1990891) (lf 1990891))) (node (node (lf 1225023081257484300) (lf 3359067) (lf 118757188632596) (lf 1225023081257484300)) (node (lf 106114751783085) (lf 702645109585575960) (lf 1098987168514752544) (lf 106114751783085)) (node (lf 100949364644900102929465358) (lf 1080950779504345118) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941613) (lf 954863184882860086) (lf 1941613) (lf 1941613))) (node (node (lf 7896026205551489900678) (lf 878288799225069596) (lf 134152767569976) (lf 7896026205551489900678)) (node (lf 105015642742935) (lf 7822284261949826400280) (lf 9002983994349209714758) (lf 105015642742935)) (node (lf 103367511432038939215151126) (lf 8322089000) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1085498367650955440) (lf 1008918475173527628) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 35736342749209) (lf 13087244328) (lf 9002749775282748817420) (lf 35736342749209)) (node (lf 8389140541) (lf 8264916049926136627228) (lf 8389140541) (lf 8389140541)) (node (lf 1827027) (lf 94566456295468) (lf 1827027) (lf 1827027)) (node (lf 1040509) (lf 16375832692) (lf 1040509) (lf 1040509)))) (node (node (node (lf 9597722763) (lf 3473719) (lf 1130538761970434152) (lf 9597722763)) (node (lf 103915728511117) (lf 954875284275494988) (lf 891795194289324054) (lf 103915728511117)) (node (lf 48933703852101) (lf 7895981169550786134046) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241445) (lf 1008905279020531764) (lf 15638241445) (lf 15638241445))) (node (node (lf 46732801155093) (lf 3178857) (lf 11006148640) (lf 46732801155093)) (node (lf 8929043885775664726162) (lf 711652312329994264) (lf 9002839860469435924516) (lf 8929043885775664726162)) (node (lf 101553901350691461298487368) (lf 819749693805658152) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1080994218402152620) (lf 954868679756595264) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10330573028833030774806) (lf 954848888547205148) (lf 135253218738246) (lf 10330573028833030774806)) (node (lf 3825655849) (lf 954846689524039704) (lf 9076897090125446414440) (lf 3825655849)) (node (lf 135804116066455) (lf 116556554731560) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329169461) (lf 963886876812034132) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1466531) (lf 810743601377476654) (lf 9076680866765797359628) (lf 1466531)) (node (lf 4362592287) (lf 810733699665920028) (lf 4362592287) (lf 4362592287)) (node (lf 8389369941) (lf 1008900882853265452) (lf 8389369941) (lf 8389369941)) (node (lf 925761) (lf 1130500273023090702) (lf 925761) (lf 925761)))) (node (node (node (lf 112711552835717) (lf 3211591) (lf 107761535320076) (lf 112711552835717)) (node (lf 91276186993368266130636814) (lf 116556554731587) (lf 9076897045045469675542) (lf 91276186993368266130636814)) (node (lf 59928551661581) (lf 7822230222052832739358) (lf 59928551661581) (lf 59928551661581)) (node (lf 6912794663) (lf 954862085505450036) (lf 6912794663) (lf 6912794663))) (node (node (lf 6641530511650192507012) (lf 3441021) (lf 108862657576996) (lf 6641530511650192507012)) (node (lf 134702591025317) (lf 7084324427007554584600) (lf 9076626843361478115376) (lf 134702591025317)) (node (lf 64327135043605) (lf 963865983540641832) (lf 64327135043605) (lf 64327135043605)) (node (lf 1080995317913796782) (lf 105561572999232) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1269899) (lf 810734798842003486) (lf 130857722298476) (lf 1269899)) (node (lf 105565532897460) (lf 1080947481775046680) (lf 105565532897460) (lf 105565532897460)) (node (lf 48934106505241) (lf 7895990184446622285868) (lf 48934106505241) (lf 48934106505241)) (node (lf 135805928128694) (lf 16845471756) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 88859811084653856798556166) (lf 918833290969448500) (lf 747675606019473422) (lf 88859811084653856798556166)) (node (lf 4362543153) (lf 7822284264148849655836) (lf 4362543153) (lf 4362543153)) (node (lf 6376054863) (lf 819750798149206062) (lf 6376054863) (lf 6376054863)) (node (lf 3424537) (lf 130852286480416) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597579) (lf 3309863) (lf 1130517868027969592) (lf 1597579)) (node (lf 57728186064937) (lf 918839882200670272) (lf 7969786151448175050766) (lf 57728186064937)) (node (lf 1613893) (lf 1080949679992717340) (lf 1613893) (lf 1613893)) (node (lf 123709958062288) (lf 963865983540903982) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 783713206178758790) (lf 3244369) (lf 130851414065166) (lf 783713206178758790)) (node (lf 3288719405) (lf 131952335110256) (lf 972878680487821344) (lf 3288719405)) (node (lf 8707800064226900869260) (lf 918821190503039006) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131957033582820) (lf 100064014434358) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 118209782161559) (lf 878307490654584856) (lf 118759067680816) (lf 118209782161559)) (node (lf 93696104703966975552176150) (lf 7084360455804573614104) (lf 9076870042139403075640) (lf 93696104703966975552176150)) (node (lf 9003002018649834406036) (lf 105558351282216) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107217) (lf 131949717749832) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 86441664369572064459407374) (lf 95668450738216) (lf 792710503452639244) (lf 86441664369572064459407374)) (node (lf 2056383) (lf 85767141785628) (lf 2056383) (lf 2056383)) (node (lf 761931) (lf 7822284272944942678060) (lf 761931) (lf 761931)) (node (lf 860217) (lf 13288824902) (lf 860217) (lf 860217)))) (node (node (node (lf 1105927) (lf 3522863) (lf 1130531063778312272) (lf 1105927)) (node (lf 59926672416781) (lf 13086867528) (lf 9003083042754686468110) (lf 59926672416781)) (node (lf 127008023044231) (lf 864777994169024542) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990819) (lf 819754093060210740) (lf 1990819) (lf 1990819))) (node (node (lf 1225023082331373580) (lf 3490139) (lf 135249863294996) (lf 1225023082331373580)) (node (lf 105564995961004) (lf 8855139800492854706200) (lf 1044953867785797664) (lf 105564995961004)) (node (lf 53331750412365) (lf 8855392005370522796062) (lf 53331750412365) (lf 53331750412365)) (node (lf 68726792233005) (lf 963870384271835190) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 31337759301653) (lf 774704902311346204) (lf 118760409858116) (lf 31337759301653)) (node (lf 9076653869361651925158) (lf 864774699795087384) (lf 9076897071433748742214) (lf 9076653869361651925158)) (node (lf 119311441748167) (lf 1008918473160097832) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577896691) (lf 1080980466318344270) (lf 16577896691) (lf 16577896691))) (node (node (lf 2214830105) (lf 783720904101576748) (lf 8707610877302113878028) (lf 2214830105)) (node (lf 4094009373) (lf 6641611578635998052380) (lf 4094009373) (lf 4094009373)) (node (lf 1728715) (lf 8265060173910305767468) (lf 1728715) (lf 1728715)) (node (lf 1040497) (lf 1130481581190922252) (lf 1040497) (lf 1040497)))) (node (node (node (lf 13624270987) (lf 3440955) (lf 1130538762373087342) (lf 13624270987)) (node (lf 8707709976289488486564) (lf 112158642372675) (lf 9076536757075279380502) (lf 8707709976289488486564)) (node (lf 99135754527527676485877828) (lf 7084333437505344225310) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547845) (lf 918833285265195060) (lf 16443547845) (lf 16443547845))) (node (node (lf 117108257235091) (lf 3244397) (lf 13153894432) (lf 117108257235091)) (node (lf 31339638464533) (lf 810731499300388888) (lf 6789194543922755797030) (lf 31339638464533)) (node (lf 16107962577) (lf 94563234840616) (lf 16107962577) (lf 16107962577)) (node (lf 1957999) (lf 105561572622400) (lf 1957999) (lf 1957999))) (node (node (lf 119309428007063) (lf 1080949679992627228) (lf 130855843250256) (lf 119309428007063)) (node (lf 31339638497305) (lf 83571205849112) (lf 31339638497305) (lf 31339638497305)) (node (lf 9076770979996205891734) (lf 117656066375720) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1103514964915290292) (lf 1080980467258097748) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 88255274414891845003001860) (lf 95668451000366) (lf 8707836057283482812428) (lf 88255274414891845003001860)) (node (lf 8523341879) (lf 8264952078723155656732) (lf 8523341879) (lf 8523341879)) (node (lf 8389369885) (lf 810743595270570030) (lf 8389369885) (lf 8389369885)) (node (lf 3482023) (lf 1071941932995690510) (lf 3482023) (lf 3482023)))) (node (node (node (lf 918828891447050372) (lf 3375433) (lf 127552744914956) (lf 918828891447050372)) (node (lf 97318524510375) (lf 117658683932758) (lf 1044925280483049504) (lf 97318524510375)) (node (lf 114912724082885) (lf 7084369466302363254814) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638257831) (lf 1008905281033994292) (lf 15638257831) (lf 15638257831))) (node (node (lf 7822230220957683957892) (lf 3383707) (lf 129753378816036) (lf 7822230220957683957892)) (node (lf 6936804533563976614036) (lf 8264916047727113371672) (lf 8707800048277673082928) (lf 6936804533563976614036)) (node (lf 102762974708232082422267924) (lf 95665967710248) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1974385) (lf 1080976068271767624) (lf 1974385) (lf 1974385))) (node (node (lf 85837127537679366701088780) (lf 86866250981406) (lf 639588115048153100) (lf 85837127537679366701088780)) (node (lf 105565532881048) (lf 6346391615862070296604) (lf 105565532881048) (lf 105565532881048)) (node (lf 5973385289) (lf 783720901618548780) (lf 5973385289) (lf 5973385289)) (node (lf 974965) (lf 16845537300) (lf 974965) (lf 974965))) (node (node (lf 127005875364007) (lf 98966986260532) (lf 936826793187606542) (lf 127005875364007)) (node (lf 106115691389105) (lf 864776898818342940) (lf 106115691389105) (lf 106115691389105)) (node (lf 6375989279) (lf 8265006131814288850990) (lf 6375989279) (lf 6375989279)) (node (lf 3375389) (lf 1130500274499485732) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 1106053) (lf 3522845) (lf 1130511269750145062) (lf 1106053)) (node (lf 1035923583015338118) (lf 100066497462326) (lf 1098956382188863502) (lf 1035923583015338118)) (node (lf 106115624304816) (lf 1080949679992668188) (lf 106115624304816) (lf 106115624304816)) (node (lf 1843297) (lf 95662746697774) (lf 1843297) (lf 1843297))) (node (node (lf 3154370575) (lf 3391821) (lf 9529720846) (lf 3154370575)) (node (lf 131403519221903) (lf 117660831432790) (lf 972868784883023904) (lf 131403519221903)) (node (lf 130305886871693) (lf 8855256897381701435422) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577781927) (lf 7527136373262611120182) (lf 16577781927) (lf 16577781927))) (node (node (lf 47832447000599) (lf 3539327) (lf 108862791794726) (lf 47832447000599)) (node (lf 9002857885867424645268) (lf 6715398552731947221016) (lf 9003074054247129382960) (lf 9002857885867424645268)) (node (lf 134704470319301) (lf 954862082686615592) (lf 134704470319301) (lf 134704470319301)) (node (lf 7584211049) (lf 8456355912) (lf 7584211049) (lf 7584211049))) (node (node (lf 846763051944411276) (lf 107212987547678) (lf 7305550241306580729868) (lf 846763051944411276)) (node (lf 1007679) (lf 7822131141761518780444) (lf 1007679) (lf 1007679)) (node (lf 123709622509781) (lf 8264952087519248678956) (lf 123709622509781) (lf 123709622509781)) (node (lf 974937) (lf 11007123492) (lf 974937) (lf 974937)))) (node (node (node (lf 2483134469) (lf 3457321) (lf 1130538758749208632) (lf 2483134469)) (node (lf 11745468587) (lf 963875879145463872) (lf 7674674275065304383502) (lf 11745468587)) (node (lf 125908377247941) (lf 954848891231698972) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990885) (lf 954858786836348974) (lf 1990885) (lf 1990885))) (node (node (lf 5436088335) (lf 3539285) (lf 90169885884436) (lf 5436088335)) (node (lf 3288703017) (lf 5829873772398985314328) (lf 936856480001851424) (lf 3288703017)) (node (lf 61028331806791) (lf 918821190637289502) (lf 61028331806791) (lf 61028331806791)) (node (lf 7315742763) (lf 918834387863830582) (lf 7315742763) (lf 7315742763))) (node (node (lf 118208171532423) (lf 89620399226904) (lf 107764488110136) (lf 118208171532423)) (node (lf 105015777091751) (lf 810731504266543128) (lf 8560226106682844512324) (lf 105015777091751)) (node (lf 65426915254343) (lf 105561572507688) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507057856689) (lf 1008918473160114252) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 999903581552459926) (lf 10939334696) (lf 1062926485121400844) (lf 999903581552459926)) (node (lf 2056363) (lf 85770228793372) (lf 2056363) (lf 2056363)) (node (lf 680011) (lf 918828887084433452) (lf 680011) (lf 680011)) (node (lf 2056435) (lf 16846094424) (lf 2056435) (lf 2056435)))) (node (node (node (lf 10134610055) (lf 3391797) (lf 1130537661385048152) (lf 10134610055)) (node (lf 90673421238059478307602444) (lf 8322089027) (lf 1098959680723746836) (lf 90673421238059478307602444)) (node (lf 1035945575395639430) (lf 1008893184392364062) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047258149) (lf 8265006135112823734324) (lf 7047258149) (lf 7047258149))) (node (node (lf 12013723795) (lf 3473761) (lf 101165136543766) (lf 12013723795)) (node (lf 1466419) (lf 6420178589958019465240) (lf 1099005860212703264) (lf 1466419)) (node (lf 6510223439) (lf 963857190132301854) (lf 6510223439) (lf 6510223439)) (node (lf 132507057873069) (lf 100064014860342) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 31338296188949) (lf 864776894858919964) (lf 135253084520516) (lf 31338296188949)) (node (lf 1515577) (lf 1080947480969412632) (lf 8781695132953935151192) (lf 1515577)) (node (lf 135804250415303) (lf 123151745400872) (lf 135804250415303) (lf 135804250415303)) (node (lf 9224480056519836713138) (lf 117656200593486) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6509830169) (lf 94568939372588) (lf 8560081960708442816524) (lf 6509830169)) (node (lf 12953559197) (lf 783712102304301084) (lf 12953559197) (lf 12953559197)) (node (lf 9224371956932425629850) (lf 94566322126892) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1024113) (lf 1130533258238197772) (lf 1024113) (lf 1024113)))) (node (node (node (lf 5167751181) (lf 3375425) (lf 81373255860236) (lf 5167751181)) (node (lf 1433647) (lf 10939760718) (lf 7305739397988488773654) (lf 1433647)) (node (lf 15772262603) (lf 7895990176750040891422) (lf 15772262603) (lf 15772262603)) (node (lf 7449944167) (lf 963869282075787316) (lf 7449944167) (lf 7449944167))) (node (node (lf 117108525703317) (lf 3309935) (lf 15838576672) (lf 117108525703317)) (node (lf 93091568025198314593222676) (lf 1008889885857480728) (lf 8707745999584586399782) (lf 93091568025198314593222676)) (node (lf 16309215443) (lf 94566321848360) (lf 16309215443) (lf 16309215443)) (node (lf 69826438094895) (lf 954868682575216704) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 118759605084310) (lf 85770363232284) (lf 130856380121176) (lf 118759605084310)) (node (lf 4362543129) (lf 954846692342661144) (lf 4362543129) (lf 4362543129)) (node (lf 48934106603593) (lf 131949717749800) (lf 48934106603593) (lf 48934106603593)) (node (lf 8523800631) (lf 1080981566769725526) (lf 8523800631) (lf 8523800631))) (node (node (lf 1026919682631049378) (lf 95668451377198) (lf 6493920524759159963662) (lf 1026919682631049378)) (node (lf 12953575599) (lf 7527091322972686172188) (lf 12953575599) (lf 12953575599)) (node (lf 14832803997) (lf 7084369475098456277038) (lf 14832803997) (lf 14832803997)) (node (lf 3440913) (lf 1130534358420930582) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1597573) (lf 3473695) (lf 1130538757541249062) (lf 1597573)) (node (lf 57727112241189) (lf 100066497888310) (lf 9076536752677232869390) (lf 57727112241189)) (node (lf 581699) (lf 7822338307344378200092) (lf 581699) (lf 581699)) (node (lf 106389051217826615441096736) (lf 95665833705518) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 96217938911371) (lf 3539277) (lf 101164599672846) (lf 96217938911371)) (node (lf 8781505959783715651750) (lf 123158389555296) (lf 891809487940616224) (lf 8781505959783715651750)) (node (lf 130306960662733) (lf 7527136360068471586846) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584161865) (lf 8265006136212335362102) (lf 7584161865) (lf 7584161865))) (node (node (lf 100615582834835) (lf 734173610880778264) (lf 129753513033766) (lf 100615582834835)) (node (lf 65424767508503) (lf 783709903281045528) (lf 7969885253729721565240) (lf 65424767508503)) (node (lf 119311307415701) (lf 100060390408232) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129722695761) (lf 116556688949320) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 8117414155484147122316) (lf 86869740642334) (lf 8781289767206029213708) (lf 8117414155484147122316)) (node (lf 1548467) (lf 711654511487467548) (lf 1548467) (lf 1548467)) (node (lf 123159866687700) (lf 7527091331768779194412) (lf 123159866687700) (lf 123159866687700)) (node (lf 958569) (lf 16845684774) (lf 958569) (lf 958569)))) (node (node (node (lf 10000375941) (lf 3457325) (lf 1130534361507938372) (lf 10000375941)) (node (lf 15772016811) (lf 107215269625920) (lf 8560226076996030562318) (lf 15772016811)) (node (lf 1026932878448541828) (lf 1008892086760243228) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990887) (lf 963865986225324078) (lf 1990887) (lf 1990887))) (node (node (lf 5436219405) (lf 3473751) (lf 107762072190996) (lf 5436219405)) (node (lf 7583703081) (lf 6641530511643681980440) (lf 972886377069330464) (lf 7583703081)) (node (lf 100949364644900102929465414) (lf 954849988058923038) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943787) (lf 1008906378532208694) (lf 16040943787) (lf 16040943787))) (node (node (lf 7895918115861830975622) (lf 83571339976728) (lf 127555697705016) (lf 7895918115861830975622)) (node (lf 135802102669463) (lf 8855256894083166552088) (lf 9002947965552190685254) (lf 135802102669463)) (node (lf 65426780905495) (lf 117653516124200) (lf 65426780905495) (lf 65426780905495)) (node (lf 1085498367919587504) (lf 963882478765523020) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 2214846493) (lf 123156241842216) (lf 7969732107153134878732) (lf 2214846493)) (node (lf 4362575925) (lf 774704902646890524) (lf 4362575925) (lf 4362575925)) (node (lf 1810635) (lf 1008900880974020652) (lf 1810635) (lf 1810635)) (node (lf 114852565098911132447113276) (lf 16846258284) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13355901063) (lf 3359031) (lf 1130534363923857512) (lf 13355901063)) (node (lf 103915728511141) (lf 13087260744) (lf 9076843000750429503508) (lf 103915728511141)) (node (lf 48933703852103) (lf 7084324430306089467934) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906709733) (lf 98961281581108) (lf 15906709733) (lf 15906709733))) (node (node (lf 1220629) (lf 3162467) (lf 129752439291926) (lf 1220629)) (node (lf 16308936883) (lf 711652309242986520) (lf 8560081973902582349860) (lf 16308936883)) (node (lf 7583965261) (lf 1080950780444147742) (lf 7583965261) (lf 7583965261)) (node (lf 132507057627309) (lf 8265060184905422045248) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10330428900450345598996) (lf 918820090991370268) (lf 129755660517446) (lf 10330428900450345598996)) (node (lf 35737953558553) (lf 8855355973274968883224) (lf 9076897081329353392216) (lf 35737953558553)) (node (lf 118211661586583) (lf 963886874261880872) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566549) (lf 131949851967566) (lf 8389566549) (lf 8389566549))) (node (node (lf 1351843) (lf 94566322036780) (lf 8707691942095406694412) (lf 1351843)) (node (lf 1564735) (lf 783712105391308828) (lf 1564735) (lf 1564735)) (node (lf 8389402717) (lf 8265105209906579554348) (lf 8389402717) (lf 8389402717)) (node (lf 8389533761) (lf 137998239006734) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 112711552835723) (lf 3227973) (lf 91268860657676) (lf 112711552835723)) (node (lf 61026184060967) (lf 13087260750) (lf 8781587010278994346006) (lf 61026184060967)) (node (lf 59928820162629) (lf 783713205037154334) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449927719) (lf 7896161325630509187124) (lf 7449927719) (lf 7449927719))) (node (node (lf 99516339626117) (lf 3187075) (lf 91270471270436) (lf 99516339626117)) (node (lf 103916265447589) (lf 6420241640352802766872) (lf 7231952435987167510576) (lf 103916265447589)) (node (lf 64327403610181) (lf 918829986595848232) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192058031) (lf 1008911878103760960) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1286299) (lf 783715955963707422) (lf 130857453863016) (lf 1286299)) (node (lf 106115288719513) (lf 8855446045267516456984) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510288983) (lf 783720897994670124) (lf 6510288983) (lf 6510288983)) (node (lf 135805189939383) (lf 123153759043680) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1368103) (lf 819754099167117364) (lf 8781325797102559870990) (lf 1368103)) (node (lf 12819226783) (lf 819740902544556060) (lf 12819226783) (lf 12819226783)) (node (lf 6510338127) (lf 7896026214343152943150) (lf 6510338127) (lf 6510338127)) (node (lf 3277079) (lf 108862053597216) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1597575) (lf 3162407) (lf 1107982275759226928) (lf 1597575)) (node (lf 31339370061861) (lf 107214598553654) (lf 7231916388498450808846) (lf 31339370061861)) (node (lf 1630403) (lf 918820094212669468) (lf 1630403) (lf 1630403)) (node (lf 1013431976714764496) (lf 8855355985369596788782) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 95667109314694) (lf 3457359) (lf 118756785979406) (lf 95667109314694)) (node (lf 8781505959233624260750) (lf 131952335093872) (lf 1098975073886666784) (lf 8781505959233624260750)) (node (lf 130305886822541) (lf 8855301933377975222302) (lf 130305886822541) (lf 130305886822541)) (node (lf 108807456308923179341512744) (lf 963870381587365942) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 118208171548823) (lf 783715955561054232) (lf 107763951239216) (lf 118208171548823)) (node (lf 93694038668630720082395158) (lf 783709906368053272) (lf 8781695115361749106744) (lf 93694038668630720082395158)) (node (lf 134704470204565) (lf 1080963973643681832) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129722499121) (lf 1080987063388209224) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 86441664234464075638292494) (lf 107212987940894) (lf 8707529812508821061644) (lf 86441664234464075638292494)) (node (lf 1564851) (lf 864776894657396764) (lf 1564851) (lf 1564851)) (node (lf 123159866671256) (lf 819749698637578284) (lf 123159866671256) (lf 123159866671256)) (node (lf 7852597305) (lf 16845832248) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 13221666949) (lf 3440943) (lf 1130517868967493702) (lf 13221666949)) (node (lf 59926672416811) (lf 112155286896707) (lf 8781623034677966864398) (lf 59926672416811)) (node (lf 47834058006599) (lf 85770363699228) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925315) (lf 1080959576537169966) (lf 1925315) (lf 1925315))) (node (node (lf 1225023082331226124) (lf 3391835) (lf 127553281785876) (lf 1225023082331226124)) (node (lf 132503030849709) (lf 7526974227183351070744) (lf 1107994367903711264) (lf 132503030849709)) (node (lf 100949364644900102929432590) (lf 86869740732446) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930637) (lf 8265105215404137693238) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7896026205551422750854) (lf 89620666974236) (lf 135252279214136) (lf 7896026205551422750854)) (node (lf 135802505322647) (lf 8265006119719660945432) (lf 9076770970644182138950) (lf 135802505322647)) (node (lf 103367511405016791359471638) (lf 8456306728) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1085497268139327664) (lf 1080976069077368908) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 53328528793625) (lf 10939777064) (lf 6494001588452941152268) (lf 53328528793625)) (node (lf 4094074925) (lf 8855211860285916020764) (lf 4094074925) (lf 4094074925)) (node (lf 1827019) (lf 918828887218683948) (lf 1827019) (lf 1827019)) (node (lf 8523849841) (lf 16846323828) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 11476770955) (lf 3506487) (lf 1130534364192292972) (lf 11476770955)) (node (lf 130304812884133) (lf 1080976073842098252) (lf 972859988789952534) (lf 130304812884133)) (node (lf 57729796874309) (lf 8264916051025648255006) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443613413) (lf 1080962874132201524) (lf 16443613413) (lf 16443613413))) (node (node (lf 46732801187861) (lf 3211625) (lf 11140382752) (lf 46732801187861)) (node (lf 1482805) (lf 711652312464211992) (lf 8707745998485074772004) (lf 1482805)) (node (lf 132506252353741) (lf 864785690750451752) (lf 132506252353741) (lf 132506252353741)) (node (lf 1080994218401956012) (lf 1008911876090347584) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 10330573028833030774804) (lf 963856087936163868) (lf 118761215164496) (lf 10330573028833030774804)) (node (lf 3825655833) (lf 963853888912998424) (lf 9076897093423981297774) (lf 3825655833)) (node (lf 9076798002144061571270) (lf 116556688949288) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 134706416615636) (lf 1008922873085821012) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1351717) (lf 819750800632234030) (lf 8560226075896518934540) (lf 1351717)) (node (lf 8523358271) (lf 7527082315773431414812) (lf 8523358271) (lf 8523358271)) (node (lf 6241820701) (lf 1008900882987483180) (lf 6241820701) (lf 6241820701)) (node (lf 794689) (lf 1130504671069667342) (lf 794689) (lf 794689)))) (node (node (node (lf 112711552966797) (lf 3227975) (lf 108861046964236) (lf 112711552966797)) (node (lf 91277957943850287122169894) (lf 116561319788628) (lf 747687700647411744) (lf 91277957943850287122169894)) (node (lf 100344827939109294114947140) (lf 8264952079822667284510) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040927463) (lf 963869284625989684) (lf 16040927463) (lf 16040927463))) (node (node (lf 7822122132367603810436) (lf 3473789) (lf 114360215797796) (lf 7822122132367603810436)) (node (lf 134702591025301) (lf 7527046284777389129752) (lf 7969876242132420296752) (lf 134702591025301)) (node (lf 102762974726248130400632900) (lf 1008901980485435432) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 131957436268718) (lf 112155421147208) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1286173) (lf 819744752982736926) (lf 134156257230956) (lf 1286173)) (node (lf 864792845495992472) (lf 1080947481909264408) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 5973401625) (lf 8264925065921484406828) (lf 5973401625) (lf 5973401625)) (node (lf 1112522164304265398) (lf 10403037198) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 88859811120682653817520134) (lf 954862087988478004) (lf 792711602964267022) (lf 88859811120682653817520134)) (node (lf 4362543137) (lf 8265006121918684200988) (lf 4362543137) (lf 4362543137)) (node (lf 8523604055) (lf 7527136368864564609070) (lf 8523604055) (lf 8523604055)) (node (lf 3473689) (lf 134150821412896) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1335443) (lf 3326247) (lf 1130522266074546232) (lf 1335443)) (node (lf 10920724719606218145828) (lf 918841539252813888) (lf 8560081961807954444302) (lf 10920724719606218145828)) (node (lf 46734412161093) (lf 85770229104668) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709823844560) (lf 1008901980485697582) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 2214715405) (lf 3375445) (lf 134149948997646) (lf 2214715405)) (node (lf 62125695688749) (lf 131954482593904) (lf 1044936275599491104) (lf 62125695688749)) (node (lf 8707854109071898132620) (lf 86866653675550) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15638249700) (lf 918834384776822838) (lf 15638249700) (lf 15638249700))) (node (node (lf 100615985488019) (lf 83567716098072) (lf 127555160834096) (lf 100615985488019)) (node (lf 93696104730989123407757334) (lf 810731500642664472) (lf 9076897063737167347768) (lf 93696104730989123407757334)) (node (lf 9002984002601856041108) (lf 954868679756480552) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192074449) (lf 131949851967560) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 105014031999119) (lf 107214061027368) (lf 828739301008474124) (lf 105014031999119)) (node (lf 1466539) (lf 954848888546983964) (lf 1466539) (lf 1466539)) (node (lf 1007709) (lf 8265006130714777223212) (lf 1007709) (lf 1007709)) (node (lf 729145) (lf 16845946950) (lf 729145) (lf 729145)))) (node (node (node (lf 2617368583) (lf 3178801) (lf 1130537660848177232) (lf 2617368583)) (node (lf 59926403915789) (lf 116553870278723) (lf 9076870019049658892302) (lf 59926403915789)) (node (lf 126458200121538) (lf 86866250760222) (lf 126458200121538) (lf 126458200121538)) (node (lf 8929278100447367282850) (lf 8264961099116549947444) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1543675923) (lf 3539291) (lf 10066591766) (lf 1543675923)) (node (lf 131953275027628) (lf 702645113075236888) (lf 1071975465952673824) (lf 131953275027628)) (node (lf 62127843434573) (lf 954849990743326750) (lf 62127843434573) (lf 62127843434573)) (node (lf 110016824881924623630630988) (lf 1008906380411404342) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 48929945346069) (lf 783715955829489692) (lf 127556503011396) (lf 48929945346069)) (node (lf 9076653869361651925142) (lf 918817891968155672) (lf 8781713142954398154832) (lf 9076653869361651925142)) (node (lf 135804250415315) (lf 1080976068271767592) (lf 135804250415315) (lf 135804250415315)) (node (lf 16443662547) (lf 116556554731598) (lf 16443662547) (lf 16443662547))) (node (node (lf 53328528777241) (lf 810742501865848876) (lf 7231916387398939181068) (lf 53328528777241)) (node (lf 8389107757) (lf 6715398554930970476572) (lf 8389107757) (lf 8389107757)) (node (lf 2056403) (lf 918828890305691692) (lf 2056403) (lf 2056403)) (node (lf 1040481) (lf 85221546655756) (lf 1040481) (lf 1040481)))) (node (node (node (lf 7453250302387237781643) (lf 3473723) (lf 1108019656671526939) (lf 7453250302387237781643)) (node (lf 8707655931444491223180) (lf 112163273293900) (lf 6494001593950499291158) (lf 8707655931444491223180)) (node (lf 12101460473106039095364) (lf 783713201413275678) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16443547813) (lf 7822338320538517733428) (lf 16443547813) (lf 16443547813))) (node (node (lf 99516339626131) (lf 3309933) (lf 13288128544) (lf 99516339626131)) (node (lf 64324987297813) (lf 819738698689347608) (lf 7969786164642314584102) (lf 64324987297813)) (node (lf 5839167571) (lf 954857684640038952) (lf 5839167571) (lf 5839167571)) (node (lf 69826572574799) (lf 7896161332227578953792) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 119309428007061) (lf 89620667662364) (lf 134154378182736) (lf 119309428007061)) (node (lf 3825639465) (lf 83571340066840) (lf 3825639465) (lf 3825639465)) (node (lf 9076798002144061472918) (lf 117656200593448) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1103514964915290292) (lf 116556689277012) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 99517413499013) (lf 107214061289518) (lf 8707908114877520871436) (lf 99517413499013)) (node (lf 4228243487) (lf 810733703155580956) (lf 4228243487) (lf 4228243487)) (node (lf 15101305045) (lf 7527082325669036064814) (lf 15101305045) (lf 15101305045)) (node (lf 3514795) (lf 1130534357884059662) (lf 3514795) (lf 3514795)))) (node (node (node (lf 918828892453707914) (lf 3408201) (lf 129751768203276) (lf 918828892453707914)) (node (lf 97318524510351) (lf 117656066375747) (lf 1098968476816801824) (lf 97318524510351)) (node (lf 130306155323595) (lf 7527091324072197799966) (lf 130306155323595) (lf 130306155323595)) (node (lf 16577847527) (lf 1080962874937835572) (lf 16577847527) (lf 16577847527))) (node (node (lf 7822230220957885309060) (lf 3408255) (lf 134151425392676) (lf 7822230220957885309060)) (node (lf 9002857885867424759972) (lf 8855211858086892765208) (lf 8560262124484747264048) (lf 9002857885867424759972)) (node (lf 102762974726248130400518164) (lf 819754091852234792) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129856946281) (lf 112158508154952) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 85837127663781805736280084) (lf 107212987498526) (lf 6051171644292049518604) (lf 85837127663781805736280084)) (node (lf 516157) (lf 6641539521041959993372) (lf 516157) (lf 516157)) (node (lf 48933972287513) (lf 810742495758942252) (lf 48933972287513) (lf 48933972287513)) (node (lf 7986913385) (lf 10403102742) (lf 7986913385) (lf 7986913385))) (node (node (lf 127005338427527) (lf 98964368547892) (lf 972855590743441422) (lf 127005338427527)) (node (lf 106115557171377) (lf 918820090991411228) (lf 106115557171377) (lf 106115557171377)) (node (lf 8523603999) (lf 8855301942174068244526) (lf 8523603999) (lf 8523603999)) (node (lf 3391773) (lf 1130531060825522212) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 1138821) (lf 3359007) (lf 1130531060959739942) (lf 1138821)) (node (lf 1035927981061849222) (lf 100060390514742) (lf 6493992582353198022670) (lf 1035927981061849222)) (node (lf 106115624272048) (lf 85770229055516) (lf 106115624272048) (lf 106115624272048)) (node (lf 6510321745) (lf 954858784151896110) (lf 6510321745) (lf 6510321745))) (node (node (lf 5301854223) (lf 3440973) (lf 90169483231246) (lf 5301854223)) (node (lf 96218744414351) (lf 123153624596515) (lf 1044926379994693664) (lf 96218744414351)) (node (lf 121510062301381) (lf 819742001921966110) (lf 121510062301381) (lf 121510062301381)) (node (lf 15503777959) (lf 864791189248278582) (lf 15503777959) (lf 15503777959))) (node (node (lf 47832447049751) (lf 734172511369134104) (lf 114360350015526) (lf 47832447049751)) (node (lf 1499191) (lf 7084333434206809341976) (lf 9076870037741356564528) (lf 1499191)) (node (lf 117112149942421) (lf 1008905279020367912) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856913457) (lf 1008922871206674504) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 990878240020267148) (lf 963857187447791646) (lf 7674485122781442850828) (lf 990878240020267148)) (node (lf 417835) (lf 8264852999531353325596) (lf 417835) (lf 417835)) (node (lf 119311441764505) (lf 8855247897879028072492) (lf 119311441764505) (lf 119311441764505)) (node (lf 974905) (lf 16845668388) (lf 974905) (lf 974905)))) (node (node (node (lf 4630618117) (lf 3375405) (lf 1130512371275055172) (lf 4630618117)) (node (lf 11611234443) (lf 963877535526600768) (lf 9002839848374808018958) (lf 11611234443)) (node (lf 117111747289221) (lf 8855401011470265925660) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876163) (lf 954858786970566702) (lf 1876163) (lf 1876163))) (node (node (lf 5436219407) (lf 3359063) (lf 91269397528596) (lf 5436219407)) (node (lf 4362477613) (lf 702645107438092312) (lf 972885277557686304) (lf 4362477613)) (node (lf 44535523106831) (lf 8265060166213724373022) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040960235) (lf 918834387998048310) (lf 16040960235) (lf 16040960235))) (node (node (lf 118209782210711) (lf 83571205759000) (lf 108863999754296) (lf 118209782210711)) (node (lf 135802505339063) (lf 7084369463003828371480) (lf 8560262135479863541828) (lf 135802505339063)) (node (lf 48934106488855) (lf 112155286896680) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507057660081) (lf 112158508171340) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 999903581552459918) (lf 13086818344) (lf 1098955282677235724) (lf 999903581552459918)) (node (lf 2056347) (lf 85770363011100) (lf 2056347) (lf 2056347)) (node (lf 104576584825608356753915930) (lf 94563235069996) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056427) (lf 15570526312) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11208351879) (lf 3424565) (lf 1130538760896692312) (lf 11208351879)) (node (lf 97318390292645) (lf 13087244360) (lf 8560226080294565445652) (lf 97318390292645)) (node (lf 44535120453701) (lf 1080950779504033822) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693637) (lf 864790092823658548) (lf 7315693637) (lf 7315693637))) (node (node (lf 14161207443) (lf 3490145) (lf 107762206408726) (lf 14161207443)) (node (lf 3691421747) (lf 7084261376612771282968) (lf 6494001601647080685604) (lf 3691421747)) (node (lf 7583965263) (lf 1008893186271871006) (lf 7583965263) (lf 7583965263)) (node (lf 130307900154029) (lf 105561438355520) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 48930482233365) (lf 878307490923020316) (lf 114362497499206) (lf 48930482233365)) (node (lf 31339772813353) (lf 83571205799960) (lf 9003056061838852423768) (lf 31339772813353)) (node (lf 119311441649815) (lf 131948912164904) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007157) (lf 123153624596558) (lf 2007157) (lf 2007157))) (node (node (lf 6510092321) (lf 1008900885470511148) (lf 8707655913298387664908) (lf 6510092321)) (node (lf 12685058221) (lf 7895990175650529263644) (lf 12685058221) (lf 12685058221)) (node (lf 1810525) (lf 94566456344620) (lf 1810525) (lf 1810525)) (node (lf 1024097) (lf 1130534357749841932) (lf 1024097) (lf 1024097)))) (node (node (node (lf 42334217805837) (lf 3547567) (lf 82472767504396) (lf 42334217805837)) (node (lf 26941189349415) (lf 8322138179) (lf 7969822184643240591382) (lf 26941189349415)) (node (lf 13758980235) (lf 8264925058224903012382) (lf 13758980235) (lf 13758980235)) (node (lf 7047274567) (lf 1008905279020580916) (lf 7047274567) (lf 7047274567))) (node (node (lf 99516071190661) (lf 3482023) (lf 15972810784) (lf 99516071190661)) (node (lf 101716973740197) (lf 1080947480969150488) (lf 9002893904764476096550) (lf 101716973740197)) (node (lf 14430134419) (lf 94566456066088) (lf 14430134419) (lf 14430134419)) (node (lf 110621361578709332567834670) (lf 963875881695756352) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 118759605084308) (lf 107212853723164) (lf 134154915053656) (lf 118759605084308)) (node (lf 3825541145) (lf 8265105198911463276568) (lf 3825541145) (lf 3825541145)) (node (lf 5973401685) (lf 131949851967528) (lf 5973401685) (lf 5973401685)) (node (lf 7986667575) (lf 117656200904790) (lf 7986667575) (lf 7986667575))) (node (node (lf 1026915284114751620) (lf 95665833664558) (lf 675618011578810382) (lf 1026915284114751620)) (node (lf 12953575583) (lf 819740899323330588) (lf 12953575583) (lf 12953575583)) (node (lf 14832738461) (lf 819750794525327406) (lf 14832738461) (lf 14832738461)) (node (lf 3457297) (lf 137999849668640) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138823) (lf 3490079) (lf 1130531061630828592) (lf 1138823)) (node (lf 31339370061863) (lf 100063880175670) (lf 6494001589552452780046) (lf 31339370061863)) (node (lf 614467) (lf 7896125283639350624284) (lf 614467) (lf 614467)) (node (lf 123710025179345) (lf 95665967923246) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 96217938911367) (lf 3359055) (lf 107761669537806) (lf 96217938911367)) (node (lf 8781442908838841073806) (lf 123156242088032) (lf 936845484885409824) (lf 8781442908838841073806)) (node (lf 130306155323533) (lf 864777995108745246) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584161833) (lf 864791192335286326) (lf 7584161833) (lf 7584161833))) (node (node (lf 118207768879251) (lf 878288798956634136) (lf 134151559610406) (lf 118207768879251)) (node (lf 30239992635415) (lf 7822203197156533583896) (lf 9076689898154307928120) (lf 30239992635415)) (node (lf 134704738771093) (lf 918834384642424872) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129722695729) (lf 1008923970718318664) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1302559) (lf 107212987924510) (lf 666609712812425228) (lf 1302559)) (node (lf 1548459) (lf 774704900767809564) (lf 1548459) (lf 1548459)) (node (lf 1008925627905638552) (lf 7896026213243641315372) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 958553) (lf 11812429872) (lf 958553) (lf 958553)))) (node (node (node (lf 11074117765) (lf 3506477) (lf 1130537660042870852) (lf 11074117765)) (node (lf 8633859947400709554314) (lf 105564056043584) (lf 8781587005880947834894) (lf 8633859947400709554314)) (node (lf 1026937276495052932) (lf 1008892086894460956) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892547) (lf 1008901982364893230) (lf 1892547) (lf 1892547))) (node (node (lf 5436219425) (lf 3490135) (lf 108861583835156) (lf 5436219425)) (node (lf 7583834161) (lf 6715317487938654404632) (lf 1044943972181000224) (lf 7583834161)) (node (lf 100948774286038799349235726) (lf 963857187447881758) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15772246187) (lf 100063880265782) (lf 15772246187) (lf 15772246187))) (node (node (lf 7896026205551489900690) (lf 734173611149213724) (lf 129754720993336) (lf 7896026205551489900690)) (node (lf 100617327796375) (lf 819738703387082776) (lf 9076734941847163109446) (lf 100617327796375)) (node (lf 103367511432038939215151174) (lf 123151745351720) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8892402629997261095088) (lf 963882478899740748) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 53328528793629) (lf 10939760680) (lf 8707601870102859120652) (lf 53328528793629)) (node (lf 4362575917) (lf 7527046286976412385308) (lf 4362575917) (lf 4362575917)) (node (lf 2056413) (lf 1080958476085690412) (lf 2056413) (lf 2056413)) (node (lf 8523800687) (lf 15973179502) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 13356032135) (lf 3408183) (lf 1099005862830047336) (lf 13356032135)) (node (lf 97318390243469) (lf 112155421147203) (lf 9076897043945958047764) (lf 97318390243469)) (node (lf 57729796874311) (lf 774706002158518302) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443580645) (lf 954862082686779444) (lf 16443580645) (lf 16443580645))) (node (node (lf 29139004497941) (lf 3228003) (lf 130851950936086) (lf 29139004497941)) (node (lf 12282388627) (lf 8264852997332330070040) (lf 9002803831672416895012) (lf 12282388627)) (node (lf 6510223433) (lf 86869875327006) (lf 6510223433) (lf 6510223433)) (node (lf 130307497500845) (lf 918839885421969472) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10330573015638421454868) (lf 918841536836894748) (lf 130855172161606) (lf 10330573015638421454868)) (node (lf 4362543159) (lf 918817895189413912) (lf 9003083092232709718120) (lf 4362543159)) (node (lf 135804116164759) (lf 1008922871206674472) (lf 135804116164759) (lf 135804116164759)) (node (lf 8389566517) (lf 8456732750) (lf 8389566517) (lf 8389566517))) (node (node (lf 1368227) (lf 107213927448620) (lf 9002839847275296391180) (lf 1368227)) (node (lf 4362592311) (lf 783712105525526556) (lf 4362592311) (lf 4362592311)) (node (lf 6510321693) (lf 963864886579478572) (lf 6510321693) (lf 6510321693)) (node (lf 8389402689) (lf 738668412469018638) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 95118293049477) (lf 3293509) (lf 96766418878476) (lf 95118293049477)) (node (lf 61026184060943) (lf 1080980466318344259) (lf 9076734915458884042774) (lf 61026184060943)) (node (lf 44535388872717) (lf 7084360459103108497438) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798663) (lf 8265096207105371308084) (lf 7986798663) (lf 7986798663))) (node (node (lf 117108525670533) (lf 3219847) (lf 96768029491236) (lf 117108525670533)) (node (lf 103916265447573) (lf 6641602569237720039448) (lf 7674674293757002055728) (lf 103916265447573)) (node (lf 48933972254741) (lf 95662746484776) (lf 48933972254741) (lf 48933972254741)) (node (lf 131957436268774) (lf 1080969472007602240) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1302683) (lf 878297595452440606) (lf 134155988795496) (lf 1302683)) (node (lf 106115288703129) (lf 1008889887736987672) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332287348761) (lf 7527055302971760164908) (lf 53332287348761) (lf 53332287348761)) (node (lf 135805928259798) (lf 131949852065904) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 30239724216359) (lf 864790095440904244) (lf 9076473702282449567758) (lf 30239724216359)) (node (lf 1581121) (lf 7527136358968959959068) (lf 1581121) (lf 1581121)) (node (lf 8523620447) (lf 8264961095818015064110) (lf 8523620447) (lf 8523620447)) (node (lf 3375385) (lf 138002668584992) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204363) (lf 3211559) (lf 1130538758212337712) (lf 1204363)) (node (lf 57727649128485) (lf 105557948653632) (lf 7305703364793423233038) (lf 57727649128485)) (node (lf 1663171) (lf 918820094346887196) (lf 1663171) (lf 1663171)) (node (lf 123709958095064) (lf 918829989951537198) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 95668115988618) (lf 3490127) (lf 127552879132686) (lf 95668115988618)) (node (lf 1450033) (lf 131949717749827) (lf 882806686598234144) (lf 1450033)) (node (lf 8707854109071898132676) (lf 864777998195752990) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131957033582820) (lf 1080963973643829302) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 100615582834823) (lf 819744752580083736) (lf 108863462883376) (lf 100615582834823)) (node (lf 93696104730989123407855654) (lf 783709906502271000) (lf 9003056044246666379320) (lf 93696104730989123407855654)) (node (lf 9003002018649834406084) (lf 100064014286888) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7584161873) (lf 123153624596552) (lf 7584161873) (lf 7584161873))) (node (node (lf 86441664369572614550798358) (lf 94568939094056) (lf 738667307118886924) (lf 86441664369572614550798358)) (node (lf 1564843) (lf 85766739132444) (lf 1564843) (lf 1564843)) (node (lf 778333) (lf 7527136367765052981292) (lf 778333) (lf 778333)) (node (lf 7852466233) (lf 13154607172) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 13221798021) (lf 3457327) (lf 1098987171132375110) (lf 13221798021)) (node (lf 26941055082509) (lf 112163272884296) (lf 8781695092272004923406) (lf 26941055082509)) (node (lf 98531217785703672605851654) (lf 774706000279437342) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925283) (lf 95665968349230) (lf 1925283) (lf 1925283))) (node (node (lf 10035389090458612383756) (lf 3440987) (lf 129752305074196) (lf 10035389090458612383756)) (node (lf 132504104607919) (lf 702645109988229144) (lf 1044949469739221024) (lf 132504104607919)) (node (lf 1712209) (lf 86869874950174) (lf 1712209) (lf 1712209)) (node (lf 68727060930605) (lf 8855401025763917086774) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1253401) (lf 107212853018652) (lf 108864805060676) (lf 1253401)) (node (lf 135801968320663) (lf 8855301930079440338968) (lf 8781713137456840015942) (lf 135801968320663)) (node (lf 103367511432038939215052822) (lf 112155421147176) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1990771) (lf 1080976069211586636) (lf 1990771) (lf 1990771))) (node (node (lf 4362346527) (lf 8456265768) (lf 7231871351402665394188) (lf 4362346527)) (node (lf 4094074909) (lf 774704906136551452) (lf 4094074909) (lf 4094074909)) (node (lf 2056415) (lf 7822338316140471222316) (lf 2056415) (lf 2056415)) (node (lf 8523849825) (lf 16510050422) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 13624254603) (lf 3359035) (lf 1130537662727225452) (lf 13624254603)) (node (lf 130303739076749) (lf 112158508154947) (lf 1098960780235374614) (lf 130303739076749)) (node (lf 57730333745221) (lf 774706005648179230) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676933) (lf 98964368588852) (lf 15906676933) (lf 15906676933))) (node (node (lf 86321931657363) (lf 3228009) (lf 11811553312) (lf 86321931657363)) (node (lf 31339638579237) (lf 774702701744554008) (lf 8707836070477622345764) (lf 31339638579237)) (node (lf 15034097868) (lf 94562832187432) (lf 15034097868) (lf 15034097868)) (node (lf 1067481769849749676) (lf 1080969471202017344) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 101715094462613) (lf 963877533110681628) (lf 127557308317776) (lf 101715094462613)) (node (lf 35737953542169) (lf 1008889885857792024) (lf 35737953542169) (lf 35737953542169)) (node (lf 8191327264458147414166) (lf 1008923970718318632) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 134706416615604) (lf 1008922873220038740) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 29140078370853) (lf 864786790463569966) (lf 8707800028486463782924) (lf 29140078370853)) (node (lf 4228309039) (lf 810733700068573212) (lf 4228309039) (lf 4228309039)) (node (lf 8389369933) (lf 94566456721452) (lf 8389369933) (lf 8389369933)) (node (lf 3187075) (lf 1130531059349127182) (lf 3187075) (lf 3187075)))) (node (node (node (lf 774704907278172292) (lf 3293511) (lf 114358605185036) (lf 774704907278172292)) (node (lf 91277957943850287122169870) (lf 116556688949315) (lf 792723697592205344) (lf 91277957943850287122169870)) (node (lf 100344237589254090412032012) (lf 810734802667208734) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577798375) (lf 963869284760207412) (lf 16577798375) (lf 16577798375))) (node (node (lf 7822230220957885309074) (lf 3539325) (lf 118758262374436) (lf 7822230220957885309074)) (node (lf 134702859460773) (lf 774702704026288152) (lf 7969885249331675054128) (lf 134702859460773)) (node (lf 102762089264516544363790356) (lf 1080959575597105192) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 131957436235950) (lf 954875276826345544) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 18143888187405) (lf 819741998096760862) (lf 135255768875116) (lf 18143888187405)) (node (lf 101717040857240) (lf 83571340443672) (lf 101717040857240) (lf 101717040857240)) (node (lf 6510288981) (lf 8855220876281263800364) (lf 6510288981) (lf 6510288981)) (node (lf 135805122822326) (lf 16845488142) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 88859811120685952352403462) (lf 1008905283517022260) (lf 828740400520101902) (lf 88859811120685952352403462)) (node (lf 4362477601) (lf 8855301932278463594524) (lf 4362477601) (lf 4362477601)) (node (lf 6376054815) (lf 864786791201767470) (lf 6376054815) (lf 6376054815)) (node (lf 3490073) (lf 747687706351681572) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1597587) (lf 3375401) (lf 1130531062167699512) (lf 1597587)) (node (lf 10920940896786848227364) (lf 105558351306816) (lf 8781442890692871716878) (lf 10920940896786848227364)) (node (lf 97926681079912863791333380) (lf 85770363322396) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106994141370981130044981282) (lf 1080959575597367342) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 3288457229) (lf 3391829) (lf 135249460641806) (lf 3288457229)) (node (lf 3288719401) (lf 10939777148) (lf 1071957873766367264) (lf 3288719401)) (node (lf 8707854107422429315212) (lf 1080950779504295966) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16108036326) (lf 7822338321638029361206) (lf 16108036326) (lf 16108036326))) (node (node (lf 118208171532435) (lf 107212584845336) (lf 129754184122416) (lf 118208171532435)) (node (lf 101717107957927) (lf 8264952076524132401176) (lf 8560181070686570725444) (lf 101717107957927)) (node (lf 9003002017000365523092) (lf 1008911876090232872) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192074417) (lf 8456732744) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 122606218043535) (lf 98966985670696) (lf 936825693675978764) (lf 122606218043535)) (node (lf 1466523) (lf 963856087935942684) (lf 1466523) (lf 1466523)) (node (lf 778323) (lf 8855301941074556616748) (lf 778323) (lf 778323)) (node (lf 7047159865) (lf 13959913552) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 4764852231) (lf 3211569) (lf 1130538760359821392) (lf 4764852231)) (node (lf 90671650296583557193433100) (lf 116561319460936) (lf 9076897040647423164430) (lf 90671650296583557193433100)) (node (lf 117661100425350) (lf 918821190502776862) (lf 117661100425350) (lf 117661100425350)) (node (lf 1876069) (lf 819754096549871668) (lf 1876069) (lf 1876069))) (node (node (lf 10134659219) (lf 3318163) (lf 90170020102166) (lf 10134659219)) (node (lf 1080969475564880044) (lf 702645113209454616) (lf 1098997064119549984) (lf 1080969475564880044)) (node (lf 5436465229) (lf 954849990877544478) (lf 5436465229) (lf 5436465229)) (node (lf 110016824881924623630630956) (lf 1008906380545622070) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 31338296188951) (lf 810737553593761820) (lf 129755526299716) (lf 31338296188951)) (node (lf 9076626847213796245654) (lf 83568118792216) (lf 9076870055333542608976) (lf 9076626847213796245654)) (node (lf 119311441748119) (lf 112158508154920) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880275) (lf 116556688949326) (lf 16577880275) (lf 16577880275))) (node (node (lf 4362346525) (lf 819749701120606252) (lf 7305703363693911605260) (lf 4362346525)) (node (lf 8389107741) (lf 7084333436405832597532) (lf 8389107741) (lf 8389107741)) (node (lf 1728667) (lf 918828890439909420) (lf 1728667) (lf 1728667)) (node (lf 1040449) (lf 137998104789004) (lf 1040449) (lf 1040449)))) (node (node (node (lf 1155085) (lf 3506491) (lf 1108019659154571380) (lf 1155085)) (node (lf 8707709976289488486540) (lf 123156241842254) (lf 9076545764274534137878) (lf 8707709976289488486540)) (node (lf 12101532535098593321028) (lf 7527055295275178770462) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 15369543845) (lf 8265060178308352278580) (lf 15369543845) (lf 15369543845))) (node (node (lf 117108525670547) (lf 3342701) (lf 13959299104) (lf 117108525670547)) (node (lf 93089501971846011145191444) (lf 864774695634141208) (lf 9076590809066900946982) (lf 93089501971846011145191444)) (node (lf 14430150867) (lf 963864884028997672) (lf 14430150867) (lf 14430150867)) (node (lf 69826572574767) (lf 8265096213702441074752) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 101165338640532) (lf 85770229014556) (lf 135253889826896) (lf 101165338640532)) (node (lf 3825639449) (lf 7896161310237346398232) (lf 3825639449) (lf 3825639449)) (node (lf 9076798001593970114710) (lf 1080987063388209192) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 134705476960436) (lf 1008923972597448790) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 125906229502117) (lf 1008901984982138926) (lf 9003056020057410568204) (lf 125906229502117)) (node (lf 8523341871) (lf 810733703289798684) (lf 8523341871) (lf 8523341871)) (node (lf 15101305037) (lf 7896017207143898185774) (lf 15101305037) (lf 15101305037)) (node (lf 3547567) (lf 1130531059751780372) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7527046286980775231620) (lf 3424585) (lf 130851279847436) (lf 7527046286980775231620)) (node (lf 105015240155303) (lf 117660831416406) (lf 1107975676205760544) (lf 105015240155303)) (node (lf 114912724082829) (lf 819741998834958366) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911047) (lf 1080962875072053300) (lf 16040911047) (lf 16040911047))) (node (node (lf 1237015) (lf 3441023) (lf 135250937036836) (lf 1237015)) (node (lf 9002857885867424759956) (lf 774702707113295896) (lf 8707836077074692112432) (lf 9002857885867424759956)) (node (lf 119311307530437) (lf 864790088797028392) (lf 119311307530437) (lf 119311307530437)) (node (lf 7584211053) (lf 112158642372680) (lf 7584211053) (lf 7584211053))) (node (node (lf 85837127663781805736280076) (lf 918821190502998046) (lf 6124958620587021942796) (lf 85837127663781805736280076)) (node (lf 499763) (lf 7084261378811794538524) (lf 499763) (lf 499763)) (node (lf 5973385241) (lf 7527082324569524437036) (lf 5973385241) (lf 5973385241)) (node (lf 7986913369) (lf 16845553686) (lf 7986913369) (lf 7986913369))) (node (node (lf 127005875298439) (lf 98966986276916) (lf 1044913185855111182) (lf 127005875298439)) (node (lf 869299194305118384) (lf 85767142047772) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101321431) (lf 864786794288775214) (lf 15101321431) (lf 15101321431)) (node (lf 3440925) (lf 1098968476816801819) (lf 3440925) (lf 3440925)))))))
set_option maxRecDepth 524288 in
private def p36824 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x193c34e549383961fb2471c009000a04aa40cc00502591fb6334804103e910f620a843c8883206447187ec860b01242204301860a0e3418054918bba17fc30a48af809e22baa47c1150c0615623e7c0e50bca146a3e1c545087904ce09987cf0f8635a2099cd610f72358a097c133002204baa46d0e321b20864869548ba14643a416e90d2a913073401781e28ebf0d9c1b18b1a8eb302fc07946d98ebe18943ac46d58db2188c36a548791ea20b6473882ca90b1d3c3a88ee2a907088c13b54818cbe07aaa3fc5070b8951f60298076a8f71cec3ab43278e76196c3ab41a787220e2c30081a686470c9c19183a8a8f30fa419c5477817e04b2a3ac88511e22242a39d473036207146335473962206e4562545587ce100a90cc0bf01f146068c09455230e02a490c547180a60252a37c053012151b6029807a8eef4e9c1d4874105a51dce3b9862d0eed51ae1f38404a73305bc9cc85c4a8bb037ca2e541ba83606ec55d81ad15a150861f29420a8d30254113805304c1519e77694658f663baa59dcb390c3b1ecc59d461b8c3a16a430d5463920a21861c4886710c1518647f885191d62142a2fc7670ec62cc2218c4130cb610c42f2851526b151762f29358958f5174a2f81c703722b1aa2fd45d159e06dc59a545d836207140e18c92a8b70cb42ab418b82da062a204c409038e07140e08ab0a8b3180430a5457a8ae070c0db81bf1549515ea2b8ab1035a2b1aa2bc1b103762dfaa2ac0a3013a4702a29c05300f151460b9816d00f1513e0298092a303029405580af2301513617480f2a89707441138020a8930f941ff5447802618f2a22c673086f103421b5443881a010c21c544185920ea2a1fd0e3287b455c0529096a87700d407a5439839e1a0431e5437818e14fc274484191d22102a1ac69503e623b637b88d2907b23b441e543384224442a18c011002e024a948c2250515228647588a09977308c0d68cbaa50f18f43d2873f0b89107e205841e90e323b4438527ba52250c4943820924f550c610b821124e94a4693b9291041a4a027bccf7d02723de2a17c6750d2d1cf63d2873ca85b0bac1d4542b8816190c22a841e8e7b1cf42e25429a85202b404f91faa85345ec053919e810306941f686f480fb01f40038080a84f132c0dc80b6a6fb0fac9be542582d60f640808196a84705ac1ee808b033106960b781a4a84308941598290a83f14cca0ec7d91015506e55d81b117113dae3e287b31ed52db65b68b6f0f6a2dc2204c409157206fc59a44098376070c5fa40fd856e1cb207bc0f7001203f2203c4090716101aa0cc0350855505e273801f002215642ab8683088150563558468a75f015c23f807a888b013422247f385664eba2a9c8eb0fe5111620a85530d061112a09c651085150460e79410a7f710549fd54118652081aa07c7210de91446394869e8a0b141428885c4a81b073c33d8204a8170cdc9ff540985a20ea2221c4150cf2110aa03c2c90675501601a80f8a7ef05b49fb443f882a10faa01c413039a00dc010540189be1712470c8ed11c13f6e7ee8fdb0b8923be32f8037085921be45f886e902723bc40953ff8e761dd221fc547087d4ff633c93f2a7f7151c221427f81820ea202ec17300b909ee13f827b07514fe602d8092a7ef17141c9818ca7eb105421f53f3882a11029f8c67f27d71a1c14653e5882a4faa403d3e5100d4fbe257937b8fb6203244ad37b11294fb635386eea7d71a1c22053e98d0a081a9b1c5e126c54f9e1e58188a7cb23ec46053e381de037c01053e181b603a401041898bca06229efc68327bb105422253db8d0e11129e9c16d27a54f661e28404a7a305b49e8488f91f6223a46dc8e911b54f5e39d8754a7ab3da43668dd29097177c24c47df8fbe212a435c8ef10d522be3438206914f23ec45347db8fb62252414c8f110511f663ec88aa90ab22bc4648854a7a7179c9e8c3c503154f3e1e193a4a6cb179c9b253cd908e23ac3ff53cb822a05929e4c86b11de23529e3c16f02e6024a9e2c84711d623ca9e1c67d0ddd4f06112828ca77f19dc34b529d8c421dc2350c6a10f261e5494d46a1a53a1e5c95d469f8d3e188435053bda5424afc3cf92c4a77718b431986eea773188431186eea76f19f43b853b5855a435a9d9c1ad19394ec60d68ca2a75f0f0c1ff53ad86de4da29d5c343073a0a529d4c07103154e9e0e881d307514e96112825ea747119c2e253a1808a024a3fec7db0fce02da3f4c8f10ff91f763ee87e8a73f123c12d539d878e09629cdc08f034d4e6606381a4908b23c44225397882e10642e25395858e0b8a9c9c56709ba13e29c8c3bd0bb64d7a9c7c4dd0a654e3603981dd04c14e2e781808719414e261649387844a0f1c1d4538582d2176c0be53838792038c9ac53818316061c1e480f8a6ff0b1c18c537d82de044c0d248cd8cb610ba37bc8ed10291bd637a862b0ded026604291f4812f025c007809890771f7c41d47d78fae233430f537b91ce24029bcc27726ef240441bc8e7106d20c647d8830a6eb02fc010537382de069a9b8c4df0a354dbe432936d91f6201a9b5c903101f232440748f991f623e29b4c3c107fd4d9e1e3825aa6cb05b403a93638796062a9b0c7dd10054d7e0b4806102fe4d7605b935b8ffa23c43f1418982da03940c4535982da06229abc465092d) (ReplayFast.packedGroup 6 0x22e2a4cc66d2931558e329956185e207a2aafc04d27f9557633c8304aab71194358555985920cf2aabc72905855556329869caaa719e434e55518d0e0812aa7c247075152f632994bcaa9b107c9e48694aa9713e445088b6aa9319740f4554785920fa419e55458b521562aa1c62127e555061e393a4aa7f16cc30a553d8cf6194c103820503d2218c0f3553b8cbe07a2a9cc39704bd54de32f81e6aa6b093c0f3553381c60f242f393588943213c18c449b893616b425053818ce6010c13684a5270153d6366872e85130a2447d4509a9ea50aa281c5090a05502e342940aaa630db41ff552f905a2172a96c0bf280954ae16482faaa531a141025527845a18f2a92c62b0da1548e3568055045d51fe33e947ea7db19d49f655218bce5432a8fc265057954761908130aa370f9420155198cfe4f72a8bc5dd0a3154562ef8496a857009ca1555138c921082a88c3eb0351543e328842caa1b0f149ac550b87ce0682a84c05700f1541e16580caaa0b19dca6555038bce061aa80c5b50c2953fe30081a2a9fb145433754fb88ce01729d5c3e927554ea69d491f10142465aa7ad3c929a110de3338436a9a3190c34a542b88de50aa9c0d3812889533e32b842ca8ff4eec3b7544da77250baa1ac60126e54ef62f08186a7530294055917ca737177c30c538190f220740f9535f850623ee34082048e7b4e5c39e48f182da4e02475c3bb26bd23a633494348213190408448e78cfa51fa350c6a12779234620994f4919f19d4a6848cd8e06533a1a0c04306812326060944c82fb05a40be419382d6064a0ccc16b03311eb62f393a883b31e843d641c9839207620edc1c903b505fe0b4817e830305a40c0417982d205e20bdc16902f5108e2058422833705ac0cd419782d6065a0cac16b032907de0e581f683e7072c0f948c787da4e6a3d8c7a30f61219e22b88cc9023219c408480590ce20123fcc8670ff11fae43387ea916b232445a48bd9192231a44bc8c9112d222e464888a8fef23243fb488991ce2222440c8e71101209647388248fcf239c3f3487f91d621fa423c8eb108d208e475882290b723c442d485991e22162442c8f1110922ce47d88b2909b23ec426489b91d2226a30fc8d10c3d22ee467861e8b4f22f42d348b7916e169a45cc8b90b4d22ce45985a6916b22ec2d3485b916a169a1c4c85b0711217642e838890b321641c454f98ce6010c2538436a98f05b4a6354f78cfe10f2a48c58529210c1620a8304a9030734a405437883250daa22c0432889505620b9414a84717eca115419882650623f9c3e50fe510fe026843ea827104ca095411809650429fdc04d27f54d8e0b69362819705c406547458f4a1d12117c1d1045d08160e782048407073c1014469882e11a20c2c16d0309061e0b68186831b05b40c641eb839a07aa0f4c1cd03d107960e681e483cf07340f34201839e0802215c41308551ac63d386b085a7074c16944e9883213a20f1c1cd03c5068e0b781a2835305bc0d441a182de0682216c413085910a62098428a7d3012c9f454a78096529a477c41311dd53d6245842ca9e70ddc1e08378a9e30084317820490bf137c2aa47ed82160082131c5e501f1097612e838f04c511062d3838910be22ea05ec041039602f422087eca9df1a0c9f948cd80522332a76c0f329d7005c03b5435842250d2a74c67f27e552ee32b94baa7130b049c382c290c70fa49c4480390060e2442fc8c910bd2076431881c8213086c08454e78b561552a72c4670939538e18f83a8a86b072c1368707286923b64768694a9c304c400b8094a9bf016c04a53e9839e0cdc9f454b1839e0cac3428202a93b073ca5847c38d061f0a44fc8f1113d2336205864311991cf639e85c5018e13a2a3fd49d0edd144e289947e8843102c21053db882a013c9ed41f5839607d2a6ec32d0ee552660e59498a9b714340ae8590915f073c19588aea9b314bc455c5a7115623ac45b54d780924f72a6ac6430cca1c1c34a54d387821012a58c685296152e63b28b4882131c3c34a40bd817a04f408445518aa252e2a54c04d2951140e28185c4a9a31c7c34d54cf8476191c23986c0a99b142c2c854ab8ca21434a55485791f6215c1c454cb8e761dba290c1cf115d147628e85ab0a4153263008618885f104c21754c78bca061a379c6230de520f61ce828a902b20f440a54c5871e0a2aa61c3e306720e341ff54bb882600c4a5d54c185ea143c3ad54bf84fa0ea2177c6770d390ba617782e9075152f633d869c8d831a8c36054a98cf24fea43bc62f0c62008240dc32107510d062068313068252a440d8876a977125421644938926120c2e254b98a961712a5bc50b0ea952d62da8618840f073c10346e78f5e1b9a472c679117f194434e46e990ee1ba445f88e4a967193434c54b18656081a9f6c71927d952ae20994aaa92f525c36854af8fd22022a56c18301f519c60e58671062607d2a55c035085d52a60e5867303e9529e33d9410a94b104c328842ea947001400a865b0a1610baa50c50d01e9527e12982490751206e45f881aa93b18cc378549b8c661be22a1c5430a7e1712a4cc26d03e5525e31987548abb102c32484ed0841156e2ad85b30ab94f9602793e4a927137c2ac48cd89de1082337c413119910e61899492868319bc2968438867f0cfc1ca8340a92b)) (q (ReplayFast.packedGroup 6 0x1d941638843108e0e2447c884d0442088c3d883171c161b6c0f68a4987ca0a32502c4070bc24d6407180e103c606245028daf1a6256847848e550ea2075c36c92d2940b0a5c2f0935901c6038406b80cd2b32017c15b9591012e379c26a806b0c3618642c481590b6a1dcc5028a491c761cac3598d009c771c94a55849694935854a7b8050940b292471d8021134a5a3c5024e3b934e5a3c5044a49949a29240104de7ab2217849ac80e301c2035c066959900be062403d800f1bce0564b0681349bcf564414b81650b125a2a680cd011b66396469a96071d3534066f38d0119d634b468682c706960214b0d4de7ad1e38ec74a8de71d260d743b186e526355a3e1a9876522695a2e3b9968aad1b1dcc14b968bab46396469a8eff1d363c7c6d986bb2c0d5a26413883104e558e6b1c823ead0f0db42035685ad063c5c3d98f18ad071ef43e38f1ead031a14101567f8f76598ab3ec1ad180d4ece1e2959097ff4ecc5ff567b8d1e34cab3cc5ff0bfa0f8413b8839106e203c480819b0f6203fc3b086172cef16ac2ac565d8bfa0f843b4965caceb0f041b78402ace7011c1005671972e0624695566f8b16186ab36c84705c159ae1da81d706ba0b92b34c0e30309599e32c81e6907709dc41d84b2accb0eecadf8753100a23dcb1d56638f8a3c7a981c68f260508ce11982deacc31d04ac4565f8782100ab2ec10726d71ec49b5819aacaf595cb2dcb492cb31ecc5a35657836258aab2ad64f04ed594e0258200ac0f0ed4163834703ae0b7cb1c82449c1319640f2485d83de0f640b5838910ba214441b96069adb38246d98d6d1b5607bc3b4925e9c13594c0f78bc11c1e376c704959903ae1da4a44925aaca7497c92e82991c1e1da4704565190b2213c18a564f901e20e2b26c1ef04e5592e3729238ac930f04ac853c5a78a0b82b15d62b1941591e3a782e4ab731774adc5645870e0b82b21c2c706960b82b20c3c5080558fe1f282b7080958f625b9630ac771aec2eb81d8ac73211c415563787060b8ab1ac46308f158ce26e85670a6558c62ff8618a8f307e4a3c562f8d961b1431e553187c654c2584cb0919422c24b15562d86de101ab15c7b3194558a615c8406ac4f19ec34b562585920bfab11c5b50939588606682e4aafb0b1cabe561f8cae10ba3efc7df11492c260db8b08aafb0f642b085890b16300c60085f7020e1d9c26e957cac3b17849b19359005a01a406b802096132c24763561b87b217dc083876703360c64b0cc8511015585e2c4861aac2b1a0410156138bc24d62763cec90f663b1ab08c0470521583e27180caac1b17fc30b560b914a1f7c1725609900a2292b03c315032209cab02c7c51e39580e2fd808b0335580612c8b3d8cb207a2584cb09167a5804afe83c32762383c6048085031217849ac80e31cb23c3478f87532bfa383c36c87c51e3a0ae404b8d35053e4882b00c1b91e3157fe07182feabfb0f0c15995d2abef137c2ab4b3d967a57daafdc4630a5557e60f78316abef06e43d98f16abeb03349ac4b3d967a06b43d98c06ab471b643d995a2abe71d9474a55a39d32395c7888f0b0eca041c3a89272aa0317fc2c48616a973540424e538b808e008298bc6252b452cf65848b3d0bc20f0c9ac8189080a101c1f2815d0c2e17fc3d980971c1a3c2c6998f1127160a7c2b3921a967b17841e1935901c64d940c482b9262e057434f95d70f6a2cf298bc4d90c352cf636c8e571e1634cc1ae87510d1e4c5a594c74d0e9e393a584c1b116122d143dd8b4896130f0c0d882b916920f842fe81ad15664d9459e8405167e0f941f1808708c612fc5848b290dca12cc3ed890129721ec29bdd37b096557c6300937cabdf0b1c0f795ed90ba09d641b8274a8c71e8c3b482c728c557ae33e876e91331a0c21e452b811617ec3d186e50966224444c87db10b62044480819b0a561ec2af4c7650f61579e2fd8107086a4fbc0cd55ddabba12b2af2c0cf02f9578e6a386e519ed57861ce825aabbf0e5c12d55dd912a1ec2aedc0f126b1576635d8c30abaf1ecc78d48b5916a240aaeac8a109e9518ea3187b0aba70f9420255d18ae24cd2ae7c3e505213cde3d98f36ab9b0334ae5c5e12a1957262d98616ab8f041418c55c5858e215aadcc5ff2b71570eab28474ab8356d423b55bf876a174403395bd81aa0602addc5dd0c2d56e62c28616ab6f19ec101483b90762262adac889100156ce32e81e4ab632e8c57381ab188d56be66595ad8f663332ad5c4690b8956a647a888908f1569e3f487f0ab4b19543ab95a38c661b429b4c3e306d24da2ad0cd3106ba3952acfc03303c547368e691db0f2e478aacec7db095d566e32981e4ab3317849e855978d263c02acac5e10315564e02693f4ab230f8c1b68402a84f0194042829b0332509cac7c7e7101956361f494e305294dd60229374ab1719cc0f9558981820b4aac3c277106e2172ac2c02d00f5560e33a871d27721a6aac0c04929d1544e27995128513011c144557f805e079aab8c65f2ae155f618c88550a65558e0199562aaf7180c9b954ad805a52b2abcc20510c6081a17cc0330cba0be40f45577915214baabac031085555ce17981e8aae300dc21745418a8214ec2e2556f8e0a5342ab6c50d283155ae32f88d0aad3194446854fd806a53f2468c03111a1559e23c95659112) (q (ReplayFast.packedGroup 6 0x7ae32c81eaaa6f00dca9b5481806e5202b73c3e72b415916b22823ead271764b4956e38c02162c30b56e191de52ec12c56c7a6b2062c02993e2ad73174c06883bf02f95ade2ef84d50c2512462ec84908a971a0c2a593dcac3b0f2cb0e541fa83e065ab5ac1992b1e02e2b57c5f70206065aaf0c11307d60ce29c5c28d0522014c9c555a9878e578417e54978bb605fa9f5c5e703151246031817e84af1b6c39841eb805e095c0f5431d890212442e2431b863a0e0c18d53818be61374ad485309f5f42248458211212d3e6e8448209210d3e3e0b881732d8d3e2e33f86ee9a531954a4b48ed800a4fca0f9c8ed03e51a5eb5c88dd1f5652ec7c78d290d2e3e9cb5a96e11f020014a7493eb01463dd234bc8dd0c9a19e4b7196f30d2d34a67d5816f1a522374a5d96b72d5d34a67d38fab0c9a34a4b138d291f561934a178f851f563e3c46e94bb2dce3e2a694cfab0e321c8c7c288dd29763e6c7cf8faf1f2e12942238d289f173e6c7cf8faf1f2e3e2c2239380ade705b40b980772de31b3403c56ef80924f1ab76c047289d511e00a9446adcf2374391848f891e1362b71c00527f95b1e0e6802f00415a662358643083d584624488ee9f0b3eacb638f7d9efa23747c78fa72962085c7c24f7d9efa2374a58c02f2dc53df632685b90b7e5a6433d8f8f1f0a08547c994a71efa1a649f687231f5e52c47cf8fb70f5e554c7cd855f0a5a12947a254b187460e64a58961129395a66b4c8f8eadcb00dcb6e56c7ad8e3eaa7b8cf71013a3e02b6fcf932dca3e9ab64cfa71f16084c7c956c7adce5b1cb6f96c8add701dc002944ead8f170c2d896dd04a200bc01b84992d8e1b52b64d6e92d923e7c7c080a51ee9528601a94a0add35ba47d356e7adce3e02b74cf8b041a3e12b73c16f11f214443498fa6adcb08647c256e38cb2095c0f356e1891e5142b5fc17102e65afab6fc7250d3d5b761289666adb7506cb6cc1bb03625b5e3e28b8aaae71974ab956d5927a01844dd56b38cb65acab69c3a3072205b40b9807900fa00bc12d56c985025b22b68c04b06520802b67c58908795b362fe8198ad97001404d56c982e605bc023809aad8f3e0446e87271f3e02ac7b85551809e5542a50c17102da5282b62c4731add5b0eb5b8fa6ad8305b40b79456ad7f189c3148020ad7b018c66c56bb8f6636c2b5cc16f2d5d5ade7cd844b1f2d5ad67cf84551f2d3ece3c68fb2a7d70e8c1cc817302de026c9f58304ad67142c21456b18c661b5ab57c8f91f015ab601a8758ad571a9ca1c56a982e205bc2a3812cad4f195c244842cad4b265c030893490ef05c40b98876ad4709c470856a18e461a7ab4fc62b0dad237646e8f8e975b2eb40318da4ad3b1c7426c48dd9ee202a47c0486f91ba21bc20f569b8652238ab4ccf8504123e2ab4bc043089623a29bcc1030329071e0e39378ad2b0bcc0f2569380ce05fa361c6c30d9218f2b48c7a70d561712b47c1d1039e0a2ab46c5e500b6014c2e2839303155a2e2e795e4acfb047c0928020acf3104c20b8496ace30a9405d566b87d6180c09381a4acd318b4310875aacaf173c0e093b0ac2b0fac08981a0ac1b180c08a81a2abf71d8c21a852f2b5312bcad1c7db1159568630181150349232e3f588caaafb01c40c642458b7616d42ac4241848a0e0412053b1877601840bf5379838206e45bf52d38c5a18bc318875b28ba0082784c447224d3a4e35484689cab13742b484f89bcf175cad4963a8527211cb35428f85260e5c1474d6d81ca531a680c3c92cd123e647c8d011d8d349e2f086189a0306dcb154c038f923c7a5ffc7632c652f8e2f093829783022c13bc6e504ed2e5e0839272961317fc2c4861491f358ac58496572cfe5a1447c83ab078a0f045e08bff068a0db4b3e8b97180634043a7861b09aa06b45d68be317fa075c16393c52c7534066018345035a379a602c74f0ea23c2a5ffd62b2cae59fc47c83c517825a142038b970782300c6b682b706ba2ffc2c58e551a012e5e0d68b96980706b45e94bff91f20f0436c962b078a59fc5e084072cfa2ca46b682b717fe025c045922697830f1474948f9ac5606b4b2b8d2706de23e4584962b2cfe5a145d68c05172e58fc20395912cea2f0414b8be3079a088c0f78d01010a09cc2fe8839101e066c0838c030b1259e43728bfe9d2f0b1cb0d4d2791f259fcb158d271d2706b46024d2791f22c24b15965702d658fcac88d010f460f846938bff0dca06b45d68b9717a62f8c111829b076a57ba72ad62b0c361c843948bff012e022c37292350f3248da6f3d57d17c535b615b8d27835a2f02680d3b11811281637293790f6123e6584962b2cae59fcb4281890bc256649ac80e3140a23e40ab815d06da033402f86170c3617fc6938d011e39349e066805f2bae340626a968c91f3595c584962b2cfe5a142f09359140a05741b6834501c603340c4817502d623e4b1f84050c2e186c1e685ff096e1354680967119d6349c69a8d2d1a521744afd4d01961258acb2b967f2d0a06242f09359019a038c502834506da23e4b1f815d0c360384acc84d500f6003c10086170bfe1dcc0ab81751a023a6c78981071ad93406584962b2cae59fcb4281890bc24d640718a0506da057430b85ff0ee6055cad148f982d636bc6988f091e3a395474b87a307c217f41da87512cd6) (ReplayFast.packedGroup 6 0x1efc6175769800a51f26fdd7311dda60746fd97a32e120184bb49701303f1efc775576985365da2bd1d7311bf6022476a8f490f723d1a6fdd7a31bf560766ce8dd30f72375213bc3df011209dac0dc5d501a215fc27e581987ce4dcac0bc7ff0aa6053ac0ac36702a5604e1de963b290e5beac08c7b316e15cc6b2f9730aef7180c09381a8aef31a0c3b8565f87ce597ab98d731185a1ecc6175731aef26014c0580611dda0a6cbbd973101615de61e08eed2ef2100ac07c3d707be3afac06c6e12ca9168e9b685a32e6e3afa299c76709ba159c0838532b0173bb4c04cdd30f663752bbcc3e32ef123de40288f6b00f0b24bee97c5af8a0cf2c02c3dd07be3322bd0cdd300c230b2bcacc2f00c23752bbfd10321da086488557799c5e37bc63397791c3a0f64bca577b8fc24db4bbd97a11ed95dee3f187e90fc24db4bbd97372efd600e2de85af0a31600640080612fff088c416823eafbf5f7c6b057fbaff65ff614d829f19c15fee67a82a51ae95fe607f8150afef227c27c57f5811202dabf9d35b0175569ead38154afe31754bf857edafda4472bf8c0d102f95fbe08b9478ae535ca468f829f1bf55f361e382e72f995fb6877820d22015fae0688e54af670f1c0ee97b2af9318bc31a86ee8de31a0437857bd8c0604940d45281872a100a0bdc06302f53bb6bc897bd25020f9477657bf877e1242bddd7bf10155cce04b91e6a70b0efc9c25281af223bb4bde97bb07c60f9cbe483fb2fbe5f6414f92812ce65cca940d7bb2f925ef41f197df07f65fa494097d8afd31ecc75f57c9880e5f24bdd5429810a50a2bf3c769020a4342a0fc4dd283d5d4e0439752afcb16bcb7c57e38ec63ad2bf0c44b228d5f7e3d98d62afbb0b2419c57bf8aa6054abded7bf2f795f6e14f81ef220123de47b81d8afb31ecc71857cd84960ea2bdfd7cd2f7d5bc6b788258afaf06940229372afab0f7c13c57d39f223e5410d8fa8afa31d5417e57cf83de0d4c96d57cdaf765f24be5c7b32e115f2615c8f6aae071794b8157c78fce1fd2be2c685008e0812be1c6770ee15f0686a820b21a50b2e16583a8a6ef42743d4909884f31b942fc827926ee1ec2bded7911ddb5eec3d98eecaf775e447758d612f765f041f297bcaf835e4477597bb2f7f0f1c20257bd9c5e0a7c86b57bb85723da67b487bb1ed956a61f1840283bf077cad457b9801204c2bdbc1fb05194a0e1a99282af6b4c0497e86fd25fd4e1e1f69386adef1b2cb7b57b380de09629c7c569271d5ec607f81a8af5f2034042883704e509e63728278af5b1efc7b657ab82020c62bd4c58302a95c7e2f2971eaf4f17f4a1257a5898602e213cc08904f15e8e3e48e2eaf435cdc663579f84e60e1c18a579d96de38bc66397131d795e36bc68ebcaf3720b440657918f7e5e42bccc6cd04b9168e9b68085061f0c3c2d18198af2f52bc2485795a95e5c92bc9c39704c15e463e48f6caf1f1b3412d578d9ac207bc717578b8b0e1472bc4c0310a315e1e0228160af0b056c0d25783a7ca156a9c8cce1174234bc9c88d44af03074cba656238b52588a187c16b26da20c41878856aedb30bcbb68f48ae6f17f4b9b577f9baa5c0461747ed82221fb29c8c4c327211ff63fe880caefb1f74417577b98aa5c045c357799aea5c045e45777898610d42575775812e47d2bb9c693043d5dc61ee8198aedf05c41659386aea3023cba8557d81da55f2bb6c08905365dae03097012ed320043f380b0ae2f02141ee9716aecf20b4400576583ba514aa37d46f000a51b2bb1d37300a65cbabb0c75505fd5d7e06e80ed00415d76444971aae3b175c35d971caeb7006c049575988ce5cba379c6210de55d5e02f9496aeab0e741c783a32a4d5d4e26380b8aea302340105399834a4e64098574f85fa0bfc01981e6ae9b0b2c010574babb63b7ab2ad42307ba5952187c273061e064aba4c5e703195d1e3f49700ae8b0aac1538ce0ae870a34b9d8290ae831194233822eae7f47cc8f8820d23fd5cf69ac95850315549e9d3952707515cee0238206ae73062c9ac802d28d94a060f7829f250150a60f791f2a51f50a48cd928f014247d2166c2cd07515cde0428198ae6b18943108774adff5bfc1815723878e5c8ab99d1f52e635cc470e808718cd5cc6042808919615cbe0d293732e5b011404a536fa6de0fe2aa7c3c705ce553ab95c01702615ca615582a119e95c9e02c822eae4b021c2fd8198ae47096cb90c2e707515c7e078818cad8f1794b63571d80ca5c6e25f9634adf71aecb7d555b8452556ab8cc7c91c895c5e2fb8198ae2b0f2c03a825eae270214b88c10103255c3e15a872cae1b0fac1d4570b84521ac2b84cf6d0f923bb2a9ac02f2a69576e1e495daae0f041c2fb8196ae0b16ec24b5703878e03c403a818cae03176c9d856ff873a0982b7ec25d04c2089416056fb80ca090a445c88b105d5be61e49358adef0f1c15a81df044a096ab46c0652ce11bae37586ed0c7938ee3948e3aabcf0f64af3542787ba509ab45c16d2d19142622a8508837b06f4b4553798bee4de2affc3c92bfd57961db95e4aa3b0314a8e569387765a4aa4bc3bf292d562e021958aad530134b5456958cba5a52a89c0292a2558ee1de963aabb71794aed540b8a92502a3e1c4150f855bd61f394348f5b05b43d648c782de231ab79c3c50311)))) (q (q (ReplayFast.packedGroup 6 0x24ac5bc01700220242c5ad44700360242c59c65b0eb9624e16983a8a59b4b2c3cc92cc848301841204741818a1d04169561987b25862bb6c5f90112624aa30c3db0ed25db4a3095f8ab7b0edc2ea95bc970f05a40b58b86b143179c07098a0b16362c40df81b7170d62c65fa81ad192562be63381ad17916186111986085b3038c6809675072a55fa16bc16905ae0b640c041ed820207b2120c1d7055a0d6c12058ada6ca397ac55c20d22ad62a61ed976cb14f0214b5a573787be5cda610c0cf18416296ad98e0929125204c19d59f306561563a68e6eb0630f6c2fe81010fbb60c40cb4241b0aa0904415882f10461f7410f87172ce161563858711043e6154b3858a3a33a522493c58a180e2061ac4fc03128d90c56c36873b309d099e1338314a50f1a0c94357598b6a5d62c4ec0d31ca95eaebd597a6b137625c40457ab901621443b297aab1330f641f08ebeb12f088c1da8858b12b0f14a3557158d9a5c52bd5c2c706925eaac49c6e5096507661dc81d8b12318b4a4d588f800e005c07c5797af2e5c92b47c01900265a3ac46c6590da1622e1db984702f96226a579716b10f00640098090b10b005c008809491bf207446f431986920c62c41c6230ead62063a88f54ab8b0f5cae253cda79a5792c3fc74309ce0b4aa97d87f2a5e3912c3fc35906963a32c3ec2c705c15f8e3b297e291ef1d3c47b587b802e002403c5879802e01e2bb6c5f52ed961de36f965c9843034c61044b388c612fc259584781aa611ac3ac0f701a2490ac39c3e71ed70f0c2024f699ed63da2bfcc5612ff159b6b368388b0e30e3cb76586f810e4de2c36c73b0ee161ae2ec971a85c703543a882e2b0d319e431e58678dc212cabbdc38d067954be1a78e3c85b70facbbd42d985b60b64a97823ea95b00b4a7594ac85af0ed416b5865acd60ddac31c847071107b61ec884d26da0c540c981ed01060a2aad4d5a90ffd612e3a0984aa9db00b4a76586187ae1b7c2fa946285af1fec4008857105a0e1c16b823ea987044ca6157c58f6639eaaf0d61502265f14af0585f83f20a2ac2ec225274a616e12d9859805e615e32981e8b0ab208c3f2576b854a5daac29c65304b9614633d973a82fb0edc2ea80d502f95c1e1ec9706b09f18843ab584d806e54eab0cc1070bee0c64b0c8196b09700241695849856e5122c23d3cd05c523de2ed83bf11ee525ac22c25f04b655260179548b08700bc01682fab08360fcbf18ebeb07f1d943b38f60a347468c3cc91a0b07b034485157b9b06e5ee403d583b800a03d2b76c2912dda0a32c1bc00f000a01eac0fc0612e255f2e00d800d00ed5da6bb4944ead9b0f84b664279af963da4be582791eda607cbe5cf6b04f25f2ac1ac3c12c7d60ce2f1849f0b76147ac16c3c130570da42015829b052160c2bf8f06b0532d842bd8b4284f30f04b1f8278b0170f94b3a58099f6a1ea47d65805845601aca7d57fd8caa1b5a6cecd9d054a347abfdc04b051d5fa60e881cf05195e86b0c8314ad1f024cb47579585f651940f357918cb21b4abb6c7690f615c4e04384c70ffa4e42a91c123023a0082a00d2c100960a2a9c8c3d92e490b363d282cca5830a441458dfb8d02081a13ccdfb04f20da4a334f578bc65002776d0e321aa083486945a3800a0252175d76928e109e613c83c128cd09e613c8eed3012168c834806505d6179cc168f308b47062c83482ebaf421eccbca427980be168c13c94670b520f9cbb14279a8ce017c2d183e72e26604417582792bb65d8c30187730b1e3d5c2bf92bf0ef64b0213cceed30125cc4bfd9791301e4e447b6978d1e8e1d9413c53918f665db2175c05f0b4637ec776973107ce5fec17a82eb26b25e440b78f8307520154a918077000a080487390d52f1a07bc13893908b473bb4bfd97313012088cc1483bd0b4660d27a8c57f1ea15ec604197b0af3f1d243eb557d8bce0f24abe579d8e764a743aa5791afd23af27abcf550f663d5ab89cdfb06de519ebc89466ab8f1d9cae3570d89ce1712b84c80b2b53154c0a8557fa8ca55fc17d546585f6197417f4dfb9bf65c246fd94650f7256a2a32cdfb28c9521e1ef80890dca17e425f84631075090e1de8243290e0762affc2c92e1956a6bd68eeaa83f17dc2b4941e9bf737ec1e494552b525e7a502c5f9140956a66fd83c908065cc40428dfb07925154c02980b044656a4aff97fd30560e541f182fd2e265e740ea8809101a202c1de8829106e2144c1b823f306660e602f93d2b06f019435d8240b063202c2a9814cb05760c458857fd85365cc2befc9030f6157feaff83952ce95d06ba083a8ab5337ec1e494552b525e7ec1a8cc6ab53602cb9897fd1bf660ac1e494552b52021411198052e265f7c406880b106e2144bcf8ebf04ee3ab2c19cd3b2f3e3a8ab89d7372e263afabcfc10103de0d44bcf57fdae623bb4bfe582b9dda60ac1e4945515f60a6cc1958358f6633222d1c085300a168c3f080b0b05360146638f6d2e6e5ebe0429828af3b331cbce978d2f5d60ce7768afb30632dc45678223010a2d5c3729654b05f088cc09582d8f663ccac08d81116dd60ae1e480e31a0259d41ca82fb0cba55fac14d58f0161609e03e91a4b04b5d9c1215823808a04aac10c36702a96076111823eafb300c4a3e57a387ce59d2b98d7d91c5d37eeb988dfb17ea) (ReplayFast.packedGroup 6 0x66863d286850edd666e3d2999aaef31e94bbc599fb1023ed2ccec78d1f69666e34185450edd66663be9176aad700dc1d283932ad562063d282f33101665e3d383a5073619fcac0828b0df155aeab596a704bd61a63d387a5082a61a2ccac02f049e51b2bc8c7272f21409e3d385c1074e16dc2d79033204e105494359938f66293220fc473083d5e463d39790b3231e9c37d86fd1f5a5e4612897909bdb37b43b18df2941728543b18a0ab31f155c3b958b1a07e1e2480d41c7838e62c2812c79b0f064092cc6c1a5012d662e3d2876ea9a318843b750218f4e1e940e684130cbe18f2084c7a70212400c80c866929aa534481086fb1f15042620a87a70b821e941d385b70b5e073408492870c7a19fccc587892065662ea6a878920b5662682a94d52055042632c865d021219a43ca900a821304243ca9056b30b1e6c80c4cd78e3a335c26a807d20f5335e26a807d330a335ccc490632b0241d4225845120e641e4b59878d21016626051906899af135403e8cd711f241a20f9c211008607caae4d5c90a35661e3c691e2807b00f4108826b03e546b611c91acb30b1c8483759838c221502cc0c65b26e1335e26a807d20d2135403e872120de028c831958120ea0fdc38d907d0e3a41ec32086fb051241b4108804319ae08e414d906b03e623bc225907299af18045c78cd719aa06ec22883e7080e2b5cbc29078b2ff03d4b3a80fab2fb0f140c2597b8f1a438a0f9c66903e55f7e2fe83df28461b9440797deb2f30344ad497f0b2ef0f0c15c8404b2eb06fc24859738d9a1cc2cb8c60107ce0692aa4c2f32a912056021826d29322054158596f849e54daa21c673288521be239802710de2332cb6c23d21c965ae2ee8516b2d3082c88359678f5243f2cb2c3c53185658ea2a840707860af2cb0c5ff2bed657e2f18516b0770044c1d595d878264cc20146e78d723392335c66b0dcd656e2f0818ca6e317742c29370b2b34e14a578196b2af5794a5796aeb2ab19e421e595381164deac06c08b30196546023940ca9871d8c29b528f86da530a299c5f70a6505ee2ec817aa3034604947592b876264aa0cdc3d90335653e1e29454adc71774b7141bd876e06f2bf2c3a30d2e1acc1c8825eabf717e4afd52d38c424b4aaf7c3d72bdd4e2ebf4938aac8b0ed4b22546387b6518a295c3e10a554c060b682f12fca0bb26f2c3db1bc94ba6c86911a83bf193c0ef52dda27611548b0521b85fa53f417d5211a5ba484491a826d24354b76974930125b9653600b80f4b2970eec0bf592b877664aaa78c1cf29e117be2f785f10bd63312ca4c50b05fd651e052909eb28b012ca3b5771810a5dc2ca1c04d27b96506007800500ed64fe343863cb1fb435cc7e9084b27b00c42165935a23664d484a53e9a7d21552c82d9052109639ec739094adff5bfc21558e5a27663948b0593ba2c208448845939809a068ac9bd11d222a112c88b590bb216147ac9ac09f20f164ce1ca838b05f964c600b800900f564be06180f4b25b08248835923839a648abb2c3c704b65d9412f544987825122c95c3bf1b41491e923817723a95c7e1e4971eabff05bcaff5929aae2093c24d5927aebe4d62880d9112201649612d802f00f1648e0e8825ab1cb112c8a44c4d989a0aacc7259218cb21b5ac8fc6b30d2d647647784292832196c180591bae9e18b43aa59198c9e194c17e5913b22610aac8bcbfb00c63b42b7fc0372dfd2fa63b28be8b22b41c488980ad2251644e1e480ed00620612c78d8f1317b62f405580af20dd63c6c7890d6b2236444108821b22056446885820f2259643e07a9794ad631894b58590da212082487b590b91de0c025bdc06316f56426216800b0c79641e31486370dad5a7e310969eb20b435c05390deb20717342e785cb18295b2e00396cab203195c21458ff872a0e2c18158fd813e41a21d9d6d311b90ebe1d883af07662edab90d0852e42437a2b6c5810ad95c86050906896bf01940308b808adb15b42bb8b5e85db0bb4b9058fbae6a4f5ac7bc16105e2059256ecadd069e2b7abbfd8f731f243c4106977eb1f363dc109977eb1ef43e4896820b2efd63d68b090f7041a4422c79c65b0ea95bfe1e38031006a5bfac78d0df015a41a2c77c39d071e0c0a880d101223a084c88958eda7ba63ae31684e8b1d3194c17757dd808a011cbee58e5854e30dac6ed8dd31c95d361e4816d274e5d341d458e7814e4552c72d8e5053e0a6c66a58e59ad60a9467452e984de09ac974530184e24c02c71c62d0c421d52be8c1cd03a65f42c70d8e105420aac61c58e198b60a7c61d57d18c7618a4be85761a38608f49654c4d98760a9462655f987ae57e2a32d4652ec1637e15082ab15b1637615382a105563342b95c00f2e55379e35d83bd1bcd636e008800501f5066e2fb8107033563661e298d7868a100ac6ac6250ee1634ea9b8e092912126ac45c751311563462ba81032e125abac67c2c7312d63360db8c74b1975224acf8184863f0ea418f828ab1934de42ba98c782065eeac62c35502a5620632e8756a7ff1cec3ab862127fd6156c2a98811cf161563a79854b18717940c558b58e0a480ac43d887316a18f2c60c045025962fe91b870b24711d0603780e103090cc61988740b17b41dc0549118b1771d4c06a90b8ab0f0b1cac345a3800e168ac5cc007000a)) (q (ReplayFast.packedGroup 6 0x59ac9ee44d3852e1b6c1d2839b051a578a21cc2970db61cb21d3c03f1f39009e01f8f9d30d23ea401381f5a7ca665a013c0272f223eb2013c02727ca600c084c2111f19009e0848027074e404421c93c903e90e9e7d8800329aa23544358fad03eb000cb3384d300465a62084c03f039a40ac32c861f204d009e20a80030f4e17041d385b70b5e073401384393312535432c993f250e042482d988103e910e600190130cca55ba013c4150f4e17041d385b70b5e073401390110cb24a1c3c19016804f234c37b88d510d6105400187a70b820e9c2db85af039a190c82a94b10cb23f1cc9f9287004e402482d84391fca10fc82188670aba3f82321c0030e0e34c420a87a5039a190c341962f1f59190e38388d7108208c41d2839b27ca0a34321900d04da33ec67c87b90561190e1d2839b051a61a47e9826d0f5e33ea0fbc03f206a61a481d81f7007e40d4c34903b082a1e9c2e083a70b6e16bc0e6865d250e6204c5844d38f4e64820fbd03d0efa1e4c81f999b207100fe01f81f71f410a2651687b3146500fe7cc81f7334e1e9c3d281cd0cce00fc32986750c7a0a247d6846d13710a263d387190da100fe7cc803f08da11bc144904929623f0a144c4d30cce3e6401f846f0512190ca588fc1014e3eea321cf99007e11b47d644d39f3200fc236846f03ee669c21b90491f8a54d432e878d20ad00fe3338f9903ee669c001803f0d16134c82486430e2a403a321c68b2092190c14286f48c871bc4803864700063f5c9dc94f92a6a21cc7e1886b083d134e01f81f7334e000c38b8efa807f199c0fb99a700061bec43884d3296210dc7e1803f1f760a261448f8d0c8608447c844d390e21bec333864303ee669c00187a70e6a1a04699803f09a666547b944d3874a0e6c7e88fbb0426093c7ea9489260201f201fc4a7007e3ca443a889b0f7a134a699d0491f8600bc127953528da19747eb9051094e1ea4793487183ee34cc39a8fa90f4e199c3408f99285621a443890028d030a0c34086f8a007000c3d28fd32886148c7ef95eb20493f7ec40999c9a6707dccd384370cb2199c6998fd30c863e441088fa89fa7401c3c6879b201662048014d439fae3f4c1088fd09a671e94b5589b994ba1ecc52c46678cce3ec238ac7151df51a2e3d3988c8ccf12940018f030f663c12324ca690f6629b221bc7a70cb2094436b403f807e129c21b4643800634ca279c9b30f6626e2210cd4b0ec6350a20fc027083d07decd584f3205210842b080030b5e16f482c851720a230143cb84ed0efe393c80f905305e207dc7ef44f3884215843c990591f691086279878d084104ce0998d1e89e766ac7d44421b3563ea427984210c866612210c64911aa234c43590451f6a1a2c00181cd0cba408c210903310e21bdc3d387a5134e34d431e86850cfa401481694450dca562a210c2f90cba000c3d2875509d610840148f7a8c93411433384f3000619248118695209b1f143dd8d68a04713cc3458f950dc7084c7c682f90cba000c3d387a5039a3ee47bd940b0d0a1d54cd08f7f0c7a161c09d891e8c931e6c81144f3b102668c7da41f7a0521924cd79007008619cc0e5840d0b5e16f406684f32a26147c43486f710e266a4a2194450cfa148c8268773060e07dc37286e32f3e3d72cd7c7a5335b1a141958770b3531e943b787710a460caca219006b34766ac3c68fa8a08b411482cc65d20b1347e6928d1f0f6e348a378c7a705061bc2c01cfad2f223e42345c68b3352668aab0c0332ac11a2ecd5980331021a2acd4d8813351668ecd598038f06668a82cc7a505f2600a7f0d05905f23f82699cd350f6634cacd5d6a11f5a66ac34f5803b0061d52cd5cf990c8e194c00187290e3a3e447d8886f1ee66164cd582ef1f7166ae7cc85af0b7a1ebccd5956305e6147c7bd8fb5301213cc7ae40038006194c1778fb90ef63ed4c4099ab8f0e3e52cd3c5c10b5e1264a588496b34b17042d799a52a6e1264391849eb34b0e942e083930b5e1b3424e872904bd000e0018fa8a05f1df47dc400380064064ab88f9d08a23e94285999ca0333e742258f988d831b0447749b784de387a39cc26d19ed1b062e085af2dca65bc24e468b8f0e407a30fc7890efa4064c40902e83eb1df482c4003b0d23ea4345861f1f3216dc20a81cd0b5e1e9c2e083a70cbe4a1c7dc957130d23ea400199a51f41000e39c861f1f3240842db8415039a16bc3d385c1074e197c9438fb9327e3e3433198691f521b0446c86f70d26000c0fa8765136d1ce60e6861f1f32197cc9f8f8d0396408433f8fb10b6e10542d787a70b820e9c9438fb90cc600dcc348fa9334e3e84b0886c11f5a236c35188bb0e723ed4ab999a98f123e52cd3d571334b11647d2850b33231df47da46c1a04219fc7d888ef08d654dc118865f30d23ea41d283932c22234412f8fad33221b0230fd9a5039a187cc9f84571f1a1e943d384150c7a19fc7d885b70b5e17041d392871f723e941cd83a1087e3dfc1a183130d261ebc68b461fb34a115422b8fa10077197432c86210c86102c1829543007601340278f7f1f1a3e947d68fb51eee19a4ccb8fb10d4609c430f999b1f71187e0e587390626187c40ec81d03ed66967d49869839a194cc3459a38ef64142ccbc7a70cfe665c39086eeb27f1e9c3d28415327d6526ab8850d3291) (q (ReplayFast.packedGroup 6 0xbfa4c4c2c906d20f8c19c49579216255c081893292fb0c0c0ae82fc923f12cc44787fa91d35f0486c48d78f7e1f2455148d590c60dea469c1bf12cd0e9e31383a70c5e1a72457c5b90c2d226e17988f890eb0034a2888dc8a57118c25f852a90e7447c054907c90e3027483e486fa78e3dc47ba484185664f3a3cbc79710822a623cbc7bb10822a8a3c5d33d266e129c91c468b8c6a189c331848da6ca1b4a1d3c3a70d162864345848d148d1d76044917a891b1a2c3dc8a4c874f1a2c3178627002a00341d3848d080e0ae415b81e7040a5dfc4d3448d874e189c00686390c361e2c3cb96f50c020f9cca794530c2e100c2ee848d07860f043ae8841153229644b089cf00c61ae48e6486d835a45ea434c989010a278a433c995010a27aa3cbc01b002a1e2c04997c90c6a189c368879710831f143d98a9c8f2f2a8c4c78a9914d21b7404398be8f17177c30b87970c021c521d3c3a707f60ff4345878b0f3f290c52687b5148d1e5e34596f512fa23e43458a431476021c8ff97c931691e2e3178627002a003400d963f32ee28ec4d389d9040a02540f380892dea23e4b9f46fd807a4952284c5ff0aad0e9e345862f0c4e005400683a706de0db44d381e9040e49ec47c96e732e229040ab98f50ace1bf451f43a78d1618bc00a8639134e0e9c9b48207141229343b8876522e250cc89143a78d16269c313800d03d20e9c345891f0c4e18e42bf8a3f0eae14223a4c3e72af5123631a8627091a1b4239cc36f28911c5e1f292908e2b0054bad43f387e60fd41fb92ec87e74a5c1f9928a8e1b1804380c5e10c2d1bf620984192a2d1bde1f695a08de3287420e8a228dd316a49ac4237846e476a34ac62f0c4e1a72345c62f0c4e1a5434e868a8d2b18bc313869d0d291a2e20a84130d161b8e224845122791b0654687b315251af63e387bd15451a5620a841331c91a2e89b868188ae452a333c3ed26e5199636e92b88cc7177cb3c465d882a104c32e92a3089e4aa232ec44708aa4aba321c2b52a81190604396cc8c3f0fb40d2455d8e9a294a284c413083265aa269cfbf272d10e6a238094864b0c94a71443781a6033c5ce441f9a0a2e4c0688ada874f458487b821722350d061e2963e85e7180430b41f7a23643840fac0a3212900fe1e296c6807b00f49298529256900f6293852524b1000e0018d5f0d1a34ba001c68f0d263c52000c03f007a000c81c8001204261340fb901b05e640f43c9877f03e907de3c5879f03eb40fc33b903a80070004c26865f00060bcc0fa88ef11a207dccd2869e83ef1e743cc901e83eb000c000984d007e0bcc80e90210f0e1e6c82386772081000e01f80010cbe16bc2de80032ac2146cab84003807e000ccce81f48007000401f9021000661a47ca83a1073619dc33d833b0b6e16f42aa8f8d1f723e747d2830b0a4a3a520fad051203e1e5c820403f800261341c983a1329200f400090212a6e00fcab58fdf207619d447799730d3d00fe000984d05e600fc0f9d99d1f5100fe00085110d8100f601e8001007e5b947d6403f807a3eb47c894b1015a3dca01ec4b70002408432f81cd0d6600fc1d38fa90e1a07cc01e8f9c83e73e447d483a5073664fc33f8f8d0e5e3ec414682110e7100f600095370d660e941c9803f04be000c209865f20420e9c7d4870d0c8200f40298f910cc610cc0fb8f8d03ea08440f9867d04ca3ee41a0972d1efd07de1d38fa90e1a0004a9b86b3074a0e4c01f825f096e408432f84130f4e1e94a1c86850e5e3ec47dc84a51a8e5f4caa49990807b3e447d484b70f4e0e943d2839b1eee00f47c6868728723e743978fb1052207dc4db43a780021acc01f84b7204219d4398869e83ef129c2528fdc83eb3e747c88fb11f1a1a8c252826d0dd2511201fc4b70d82000201dc5b70b5e1862013d72f11f1000601f8027007e3e7400084b7334e073401d81f51f5a3e64a588659086e1a2c1d38f73327e3e4437d866503ee3e321d3c415000212dccd387a70f4a0734a588659086e1a2cc9f863d0df6198c33f8fc7202640240fbc2110a1107d601d8001096e669c82494b1086e3f0c056900e807700ec20a87a70f4a07347d48fb10cfe18f432e8fb50efa1e4c7dc999b1f4900ee00086a30e023ea47cc86410cca11b401d8f9103ea3dcc284942b10d221b446d86bd01423ddc0fb8f8d050255420fbcf990816072c10987d71f2a1d24ccf41f580023e6423686db096e669c1d2839b2a6a6654310865d1eee3ed425487931f4a07d49ee804f1f1a0a54b5141f58a8a40ba01dc0011f3211b47d487010db61acc25b99a7074a0e6c14b84d30e5e385469e803b051a5f4c024949d310266447dc403b9a7a0a5c36d83a507360a44aa88e1504de350a000c03f00023ea4013d8691f39000600081f7074e07d47d8400180023e440fb8fdf074e199401386fd004e19040018f950076235434a87950f121e7c7da86e31f4900ee7cc80270c82000c435841f1ee654d43cf803a80033e640fb83a7004e1904001886f08723dccaa48fb5000221ac46a94d502121df4cd78fb88003000ca898f7b2ac200ec2ae877d00023ee447488af1f1910e60fb8027000619044378f73052e1a24be9843889a7099413695511f1910e60018d3503ee009c37e86db074e0a5c34486b3074a0e6c21c84d32aa21a1c290804f2dda) (ReplayFast.packedGroup 6 0xe2c9ac46bd89be161428b4695801a0fa411282c910c65dbc0b997e530860084bee985e8d1700dca9b95412a7515e686c90ab0272431221bc43715be0d6456d443786be0d9467f441f886e107a2b1c5630af2353c2b78d4c8af315e42b48d568ac72b84572856315c5198e0068f8f11b9197600488188c93435c871821121a918e61b59546851314b4956409ba572026c955400d801a0a2231ac52d251918be15680b8882b0f8c20a462786d2501a279c3e505664f02269d35525d609b498444a387ce65da246c3e332ed003600686bd0d811066465860c882f0eecbf8441586d25562209c3e12d5d0e9e15296b480ff0a0403f409b895647ea03fd77b2a61007e1e295308037112caa64015874a21e2006c00d002a0ae43cb401580fe0e9c00f86110bbe18d431786270dae1e5c34e872a801b007c2ef85e10036003403c83a70c22026c00a801b2bfa02548c0409b80fe18d431386d70e621e5a013c44f226d007e1d3801f0c1e105c3cb83a7003e026c00d800d09aa01e43078015004e21bc9cb402780360e6c1c984132c7e009a00fc6490c3217fc2f487972992026c1d385610c5e189c00f80150c7210642c5876f0eaa246c2468135141610545518995150a29e450a874d172d1236317801507c656441b6838d080e0cec15b8204882b1e8c0b4807f082a1ecc53a8a7f148e175421a84dd265e4ce429784a31155106630c85ff2992026c269841909e6123448581b1126513ce03f8415255647e425492b089a7532438a4419803e0054096807f0832129c25291ed09a6480a20cc01f002a04b420c91eb23f6134e4ab848d837606b44874419803e0054096807f095649b495c8957032206ec4874413882a104c1cd83931726144420244179f063e049cb409b8c6a189c04d8417091a1b4220bc09b2b3205b41d38415001a104c00d84172bfa01ec331869f0c1e4e5c5c9879e882f134c04d807f074e005420b841900360254b7a84f3153a298c4f188690dca3f6c307868b245e12fc52a44f38036005404a96f509e627ac53688670dc21972279c01500360254b7a877909e61974044808712dd19761d3807f082e10647ed860f0e2248ba279c7b514d1134e04d816d002a006c279865d012a5bd434a84d30ef31b7c36e89dc89a70e9c03f90550f6a4e5c534860f09a51a5600d8015012a01fc53189e310d2592a32ec09b2b3205b41d3807f082a0034209801b2bfa01ec331869f0c1e4e5c82a904917261c1452144f382da0f149ac809b2b320e9c313800d0c72006c54e8aa309e60f94afe964100f65304331860f30124e5a279c9eb00fe005400d8a6d012a1b84044923889a701fc20a878b0dba1b944f1409b802a006c1a0816d09a64e5c300809b074e183c2ff862f0c7213cc15c997707c61de4505865d082a4be491580a7265d13ce0b684d3272e0e9c307807f09e61a54399465d802a006c04d807f0cba4c1c91e80a7267d197600a801b0136427c2558a231309157687a992d223113ce1d3816d09a64e5c3079599001a006c03d866306820054300809b078a4d6400f84172dba38eca78855d07f65dfc279455d874e59040ae865d0aba13ca32ec929131e291c0d8865c8abb664c349943e89a75664006801b073616dccbb861909aa01ea03fc6350c5e5f2403f8cfb051112661f581a48513235c144407f8d7a1b0403f97c909aa198c3668413082e177cbe5849880ff1af436097c909a621d403f894f11a61c7c15c89c300c215742ee89608abb26ac00d800d00f2296431386390eaa157451b869323bd234e26988750036003403c98f090eb5f2435e86c1074e1844307872110ea4e5c1cd86f18726101203fc4d30c6a18bc469807e8487082410b910a80ff246c37897c909a6189c00a800d0826006c03f98f1052e1c7c15b935f03ce018c1218d3308da266452e4243801a189c0f386350dae006c03f841323ae24dc1214961af921af436084d30c6a18bc006801b29921be415b95fd00fe005400d89478126460248dc9670f662582469d5fd0df11bc637885d70bb22582378c94f0bb62962269c6bd0d82003400d88d3143a251c03c80630de2246c26984c914311bc651983a70c5e18e420985890b16289c3b786f10ec6474a4cec00104b126668e891b7041a46aa49bc9371332083496a846f235d2666995846f23b924de972846f2375090e006801b00fe26ac4ce893713662664033822304861e348ee4d33801a189c0f390f508262974699823d138611cc971820d264934ce8dc820d23a929764d589b30d762662469c6bd0d82003400d80790f7e234c52e84d30f9234ca52ec7bf14ba12fc5364d3394b2018c4b044d3874e467c308860f1f7a134a378c6f1143134c615281d7235133ee1a086f8973b1ea485c491b8376246a505ca0b0eca1d9c54248798002096a40ec81d10f12e4e80c8fa8953300041d283930566096a549c3dd151b1ff40cc471785661c5a32ec65d082a104c95292ab08964ada529c2c92f292936bf880d12b4d23ae2e781c111d512ce04484b2900f201c306451f8bc6147a520c32d080d28fe1ee99569477033c0a84a2d87ba629a511c08513b928262ea8751272513e60be960909f12766111808b2ca912f625e9634939f618c16f42ff87820bfa4dcc2c706961d9cb0c49b786a607bc97049a786964c7217fc2c906d2))))) (q (q (q (ReplayFast.packedGroup 6 0xdb44a186310c5218ec0e687a9126a27ec3a8877b0f1a0b7453885870d3a1dd496c49478f5227ec4ae80cf124923de005801d128623dc079815d126b073c0e687a913f626bc3c781d7321a4b2a47bc1cd0f5227ec4d781d721491b4e4fa874f138919a610890f88c1743f46c3912088731ecc4da41d184865fb204ec7b313fd006e34b93a7078a0f0400d809d0016006403b81cf03a2073421c82ad054a0a7c4e489bb051a63c438e927a88735a9449a899f11ee26ba04ec6370c6218a400992930da6641c04e872309124fcc0e781cd2fda64dc4d2409d878a002c00c807731e1006e34b93a7078a002c00c80770782251c4a58873274e0f14005801900ee18dc31486d3320e006c04e98bd08d61bec31881cf03a2004c0e680190e461c6c244828d27e6025490b9215240e483c90e86730896192c015820d2a99006e23586fb0c62073c00981cd235246d421c8723091247148de93f30c8a19a4106802b003646fa21cc6370c6218a40e781d10c7600648c091c10c160a3421c460b839e46d40e691a90e324714305820d1359252e34b93a707820f144a3800b003201dc31b86290152028c4a586d3320e62f431881cf03a2004c0e680190e461c6c244828d27e602548bf9189230a45f48c1918d0c8a5a5a4a5c0af0152475c72a894b09b539560e780a92376074414691e104da277c0e0893c92971c748ee86290c761d5ccc349478016006403b8629039e0744009863b0eae39544a3894b015202bc05191e323ae462c4fc8cd7051a02524a3c6370c52004c00c86d3320e177c26a94c9128d252e72a86290c761d5c005801900ee471c98280ab13f2250c97d806500c213544a54e558c5218ec3ab800b003201dc31b86fb0da639548e393051286018449f8e618e9e257272ac6370c521bec369863b0eae02a4154894323c538ee0e881d30786648cc8f83a893f327e43a78a949c2b27dc3a78a889b0f08248874d4d828a428269ecd3d028e052c8554d3da25605148594a29945242cc09c90c89453051c0a090a093b70f0c00581d1039a006415c96f1324527061c993589353177ca5c487190e242624d1c5d10a5526064c0896d010e276a4c7ca290f7e2a7a4a1c9bd0e9e272a1fcc943001600641fc807720d10fe64d18d3d068a265c00581d1002600644d489c10556435c6a682bb12d60fa41fc837b1f06263a69ed0d91a7a265a4f7c1cf039a465c8cc820b2339268e4a190690016006403b89a913460734869800b003201dc4d48d870792075c4f787c913f5361e005801900ee26a40b686310c5218ec0e98d87054a435c15d83e91f0625826c3c9a3135305b40e881d307c60f147c183a89287250c6c380652d4a26a41e289a293030214044898081330a6c04c4d898be217f42fd8f489347268c4da87b9135d361e4a189969a8742f4699c14321c133ee11e823b24ed26a602f96a527d626a24fac9fb0ea229c24e2c74d13e9250e69e89c5054a435c4e290d912860db467d82c29287250c1bd83e307fa3e0c7c093a699f7073c0e68eed21a61c94cb6494380c2017c1b48d3319f6250a4e2c05f1a8643647c18f81138a34cc4e049c587c621961fe93a687f30a5c1b5836d137a27041e983ad07f221949b69725138935361f5966b02de18c40e78013039a3e0c77693a707fa0b0c394871f27ba271486f90e7094a43726a1c1cf03a2073493d90d7053e0ab46a189bb13920fac146871d31e1350e155829f138226ec1f2968e9a7b07340e797c09a670fbc15581cf039a435c77690d305861c943e490e5047a272a67dc3c92b2a09e43ea87c714510c661638318995301940318bb892670a44499828a972f14842794b938dc644da594c2912fd2259a571c00f000a01e2551d5a927092a76083834b0ece0f649bf4a85886a574253fc7a10ba6216a2d2c4770b4a13da53cc3ed2869247e48f849094eb17cc2618a6d886a12d2534c3ed146d298e5318ec08a5705ac2954a638f663b0a52cc3c50bc2565452c935894bb4dccbeb894e94b365c450c96f484ab395412a96ae94ab146cb568516948f18044634a4383625cda51bc601286a00340d24a33ae12065a513d953284513e62ea80d509f1288e081941e84ab2284405424b849609541d44a1d8f723592186c30d06124b7a185d2630616497250cc053005a003250ad3730716062a505c37b251127ae02493f493c7651c8af417f81624d6c0bf49dd8936520487a49c3835a5efa42fc5ff10bd26ce354805708d100360069374807f003401f49ab801a64224ccc00d324d26560069780931f0034ba64985801a5d7a4b7c00d2a451fb600687ec92cf0034ba84961801a549a4abc00d2ea9253e00696c6926f00349c54933801a5aaa494c00d2c39246e006962e8dd70034375490f801a59f2485c00d27c11b0e00686c291af00349f148d3801a512a31ec00d0c790086006802091974fcc315846890f314340ac952c90eb587c24e842a90d354a419e820090cf16dc2de9779331d0c9e36c83270a31206640c88671afe1ad46c348678d761adc73048199cc6362435c8e7c8f3f00047ca82151f0d1e5e65483bd18a11e2e3d2865b296d1de610b8209200d1d564b4896d053225aa38ac2091f191c4638887151c521b7471647158dca1b847b247119e8a386c36f8f408daf1e9433b876e8da330145948e568d83) (ReplayFast.packedGroup 6 0x4c492863b0c5218dc318988708720ae40d881ad010a241c49c81d30c5218ec0e6893f03ae39843ab920a924b24f40d6896c922b1bc43ad80130c7618a431b82b70c62621c21c82b9039a0f1449289bb12da06e40d889df122a2f8cac8898113a61dc44ea81d70eca4832492c75b078a1e8c378801308720ae414b87b31396262c111816b037206c4544892517c6564453289fb141a1b941da95ee80271bc43ad82b90c6218ec00983f912ba26d44d0877112c71d94875495d8de21d6c15c801307f20f9c0b782b7039e002c00c895d00ee21944a096d503de3f9c9d383fd250525761f3816f078a3e0c9d3495980c207bc8cc40138eb61bc415c82b707ce05bc31b86310016004c0e68019012a5cbc37c94350b6e4e9c1e083c500ee25744ef89ad138e297c54789f712b21b940eb8061236125760e0895d0f6e258a3adc75b131d3f6e3b190ea945f135430c475b8eb61ecc51741d38782074a432cfbf10ca27ba7ebd4370b893f361f686012f0a1c327e5cfcb1f9a4e9a7eac4df0b0a15627e9d537006614724cac52127d11a9e39986a70e690cce0ee8994865f0ccc19783a89fa31bec3e88f688dd31ba40d24319909e0c627e3c6750d393f163288fc3806a10b27e0c48b09b13eee32f95609f6318842164f8f8a8227aa7c6c00527e93e1e02b847f28293dee15a93a49ee30db43b94f41885a10bc243c48708f613fc2e24f15801200140984e9584ba613424d4e638f8a348272ac7c9174938ee71d8d250f9235a271dc7b30f7e348a70ac5f52985361e0c194ac928f13144a3424b8002092a504c0d5141133ee0b79386953f1154bf049ab8be226aa54ec0012a79217e2c2885e8c4f0f8c31346bd8bba1af21d8c3b132e926ce327947a92af0e5c4ab4485890a26ca00ac39300292a6e363955a952b00047c34a7b80023fea16bc3bb05ad29c6beb9398863f0fa418f4a058ae257ea4fcc3b530c127d6b9597b893e717d4a3149edb2025bfa4ccc3c913310946128992893cb0f64bd549e186aa571a4e4c0012f9927162f99776937f0ef4b7d49bd8002553a4d7c3df140926ae0dc9426934b576cc8941df8c9a077a176c00105d9267e1a298f892af0e944ab474585a21d124cdc2252e2922be14d88ae8de31bc454a87b315351bc63e286f0932f27944f087b513d125a671d801a92971314bfa4947853602244754941928201844df4943876e1242269c75109a524d627495aa922f13fca1b49138e361c9c147491187f647da457c399010a1ff2084c3c3039e13cc15983e5324638ec9f6810883a70dbc0e94803acee184a130c2610e4e09623bcd8892e010c362d888ae83a7074c0e6830c8eb71efc3e48a9e8eab08347c6430d85f603acbe8423999f6465c11c919a861703fc298409d8afe65e2048c06102f100762a4859280370274048801b07ca0f8c1f386310026007431d8771061a27444c889e905360c2cb16812a8617073c185836f136a1de4495430d8c76006c1f186310ee2027404883e507ce0f340e78013003a101c1b7812b061a1d542fe875b133624443b2810124be09ac136936a8eb7073c0e687650eb62454080925b0412497a3adc1cf053207bc489810124bd0c3618687650eb51de60f7810124b91d6e0e792df24c607bc4b6810112290c364b489110eca0404931430b8eb60c341859260861b0c4c18692da8eb74bcc1869262813b006c1f18a110f662832048c01b07ca0f8c314863b039a02743ab8091137e27b44ea89a10532075c967409180360f9404889ff0ef22742048c7b30121134e3b284d28123006c1f283e307ce02444b5897112ea25b43ad89688123006c1f283e3012227fc4e88a110ef327a44da875b839e073414c81ef03ae4b1a048c01b07ca27943ad801d00360f8c00983e702560f9400c8091079a18c431d87710ef226fc48b829b010a06c48fa4779839e02143bc829b137a244c0d897aa8ef3483c911831323d11d6e3bc801b07ca004c00c83e7012202741f186290c76200c4df829b010a47d491081ad0eb65bcc4a048038c76006c1f186310ee21de41f2801300320f9c048808510060a6c14f899690071d94911477980360f94009801907ce02444dd89d307c60f944ea86310c7607343b887650ef2075c4cd4779a41a4b44051927e8da71b94045965c873317c40dc977084af200cadf409d8e8e006c1f283e307ce0f344a186d304ae641c04e8a9f13f6262c50689e50f460b1c0b59897109e1ef454e8e15073229ea04ec74f01390e662f1839b0732137c35e85ff0639095e31d83e30c621dc412b89f90de21adc3bc46f18f762a7a12bc3e707c60f941e686f104ae24d470a87bd0e9e27fa49ac6370c62135437c8730920b13fc24948618e9e25c212bca9f04ae13543de8e148de3241436987470c6e18c4314863b1356218470a86bd0de22a7c4fd898b141a279453d83b502d617f411194630dca2992482c6d30bc6177470a886190c21bc631d86310ee21bc2430c7bd153d1bc637886bb0ef345dc3a789ff0eca27b2378c74f13e5095e54f89fb131628344f287a3076a05ac2fe82c70eca088c430890504ae1ec2084c1cf039a04248078ffb041a4002084c1cf039a04243bc8ffc80371bc400d48f78376491200dc01b080a101c1e283c111ee18a40e7863b039a1d5c3058439887226ba47bc8f7128e)) (q (ReplayFast.packedGroup 6 0x177ca8680cd11ae169c2b0840b0822174c27b88a3110258f422e85d311f225ec0b58385870a28e243fc4b70c3120165408a1710fe2012448ca81142e21fe2618a1e900b2a0450f8a81100a25e42d385891232161451085612cd6280c43f85f9146121fe540840b0822103420788b9286a020c2578891112621fc44f899890ff2a042f08a2b0ba621fa45cc40d081e0f341f68a3113ae1d9437295dc900b169c2c48a81123206c45408a1b14610e16208840d081e276c04385fb070a26b22d3c5a715024004402488d8816104420785d71ff9201654085a714611fae25f8a388b4f17fc380898b0b4e22e42ff840b081e2014b7a96e7010656e44e3890900c611dc44687eb016524264a48953121215f48704805938e20143d189ef13aa24c41f089db130527562058411081e05a403189d4900b264c4b288051541260e23589bb12a2299c4c188058816103c03195c11385169e2ff86170bbe296c2ff86170bbe295c3d085e1129a05a4adc8a510b8e22e4208840f149e17e44b585a71012201432096b9200d02f618980bc94370f844ed49df8b06438245cc5ff0e0222e2491c88900be11da45ccfe70bfe2a042058411081e271c4ef87a31172251450b8a1b02d213240318477110622cc2fc8a1e9173277c2ff8fe7138e40140b481bb035a401c03187a30816104420789231172186c44484b708ed248e2fc892313dd401e4bf96e7124140164ef90038f66257a4efca81146225944ef81ad2dce264a800c7b314553ff635a95c29ff705a44a849bb9376257c2ec8a569fcf17fc7ee49df93be25927f2c4d5273527fe208840d13fd3f862ef82f2942328445414fdf8cb623427eec5df0c2d3f562ff8fd49f9729f42b98a449f7b00c43374e61925a29ac5098a4b2cd60fac54185f31cc13e36440845c9cc31044206840f0ae6117443d888f114e12bcbd885309c3f10f49fa8621000a10b2600c42d0d792f4e02693f296835064aba995a93df17f44f74b1d8aae2c263418304921b0f2c9b1806926b201bc4864ab3800a550a4edc08713b52a3ea648992951325acabb445d8816103422e4a818f7e1f245504a698c4611a243fc40b0822103443f88a109ee033406996f908ba27c2532c77321d52986205840d0176117443f87e494bf001c2164a5d9f1a10aa52cc16910b528de2f083cb26c6002c9ac4a198ea213e2508ca130ee6082a506c7e92ead248eb73892293ff25ac45485309343176c2058411134127eeb0497f093ef176c20584110e9a13d24d0c74d03762684b5c49ef8bf2260a4f4c99311ae25924efc1bb1259276e206840f0bf64fbcb924539882210343b1853893b31eec53049d5aaca11da4e5c5f702d61044207856914fe272a4e9c411081a1da429c49d182d6104420785f70aea216c4e5c8a9131d271e2e386169377176c2eb894c936b10342078087095d26b6ace88b8934357543ff49918ba626424ccc9450baa034427b49978e9a174c27a49918816104420787a10e9a575445b498f882210340818530931712dc30d49858c0657da2ccc35b02a913f61e0944089f713ec2cc84fc9303260404480851965260670f808718d11f56a3387d528ce1f1c3de8ef292eb0b6c3b749718dd606a24b7c1532f8e02ea4b6c225071a0b3c12d8f7b005e0082139c3d703de0a7c139496b881e104442d49698b32165c3b1852e92cf06644aec80d0fce02ca1a7c34f06aa0d2c58d4959805a61e407a494f8c021fb40d249418912640249fc6d9254124f636688409273088c14d948691170a6c111971d111626fa497c5290a4a4992495c2791ca524a6115805c924b008407980f900d2630a48dc3cb031524561128294903b010c40e944492234994934852524cd243e4878911156603545a04911819e034c600490f97a62c740688e4e91bf526446f88cc8017002c50c490d801629a2485c00b146d241e0058a5c91af002c52c469580161a52006c00b001900fe005803e90cb002c4cc4861801626123f6c00b12dd1d6e00587ec8dd7002c4b346c38016253a34cc00b123519c600586ea8c7b002c487463b8016242a31bc00b0d8518c600588d68c53002c4944439801618f2010c00b004101060208670839f118c4e241cd854206fc55541098b52069200dc6e513b1002e34c800b0eb6006c21c86370c6218a40e7863b039a04244309895310e26047cd486180161d6c00d84390d3204244ed8439053e265a34cc00b0872073c0e697ed0c6218a434c800b0eb6006c1e199230c6e18c431481cf0c761c642798f9112d20f9cc43898121151bc609e90c287f3180469342638bc22c22105c76721d5074e87d916b041a443200cc1d705c9004e131818480171bc43ad82b9056e18dc3188629039e002c31d80190026621c21c81d307f2082c03b886110ca2504a1496d490cb3ef443283fb13dd21861fc81cf12d625b4497895912e9082e378875b03a6004c31d86290c6e0adc318988708720f144c081cf039a47cc8f88fcb041624420e9c75b03a60f1437880130c7618a431b82b70c62621c21c82b9039a24544f489d1132206e40d88085151e24ac2f08be32b2254044ff877114222a040eb87672419074e378875b002618ec31484390572002c0e6801900ee241c4c5896b125e06ec030890d03a625c443081d70eae46ca0e9c1d30eb5241e378875b056e) (q (ReplayFast.packedGroup 6 0xe144bd856706150e1622d82ff0aca264c185c2ff0a62117422d840d081e5bd4cb8808301fe4e0453542ff88ba116c20584110f46224c2fa830b02d2175424c889d070a11d42b28923130613dc27a80ff0ed2033406a874732e225dc17f897288eb17d43d1896b1152117422d897b32e203fc49189d30ad2281caf8891c870b224c2fa87a308b60c2c2ea816912d6202424c87fb08ba063c1f088ab070a23e448e970702fa281cb2489f0870b0c2c449845b0baa05a42b289528617224c2fa845b095a0e144a489510aca20144a4845d081e24c418596f5115a020c3ed89c4870b11d42ef84ad112614c422e845b0816104446b950d019a0e144bd856509ee3e34451438588ba11d42ef950d019a12b4449853108b6102c208816b0932227427b85610aca226c1c24475895a224c2fa853108ba116c29c8475146a25342b285e111ae14bc4bf89cb124111d625688930bea117422d840b0822171c0b584751106221c45388a10616178446b950d12f603342b284f68617117422d8411081a25244988565061665c223ac53108ba102c207847508ee1ad435d805f2b32256c49d84a31261171e25688930bea1e8c298845d0816103c24c888d110611d423b86b30d76017cacc895b12760f0c15c953932ed14e622e840b081e295c4af959911ae017c4c6847702d6126444144ad88b6174c2e88a5708ba116c2e984ad14ce171c44985f50a62103c26a895f29924d941a0898d139a279c1f0808705361b94111883a895b2764449888108b6174c2fa8531081a103c29c88ad0fb612b436e8a969103116c2e98565148914e6449840d12d114c622d85310ba629142618a668a6314c44588a4a8a6312dc30d856108b614c430c85e90c0214e44c9816b13222a8229cc4b70a62186430085e90c36158422d84eb0b4e14e42c8852f110205a44a94881926220160b589528a5f117422d840b08221034a8683c5019a564427b889d114e1264297816b0ed225da29cc7a308b6169c208840f130e05ac45b88a1121229f2298c5a70a7220142ef84b70c36158429c85e10a62254a29cc5df0a7212e452d487b8f421d844c145398bbe1324527453182d2253425c8ffa88bb116c2d38a81082210342078a17144a159422e891914621e8c2fa853112f21804af88a030ed214bc4548539096e0fe430c89450b8e296229cca81143e2a0451885a7144a117448c853112f257c4501845b142e1594208840d0bea1da429787d911fe62a445687db081e12bc372808314f2275a298c8911502287c2d38a251462285c208840f010e281224cc411081e1e8c2fa88b288bb116c2d38a81144a285c2b28499115a2204448845c8933169c5408a25146217d422d8a170aca1044206898f0a6225e407f81050c02126222dc539150228c429c892712aa259455085dd08b6186c2c5892d0b4e2a0c3d085db13a22a3a22dcaa1117224b425b81690f42176c22d96e31325116e2d38a83149615c42058411081a103c2fb8983116621ec3c1845a917322e452581bb13bd22e62d38137096e183c4cb887b111e06ec50883071cc229ac45c8992932f292c2d38a830ae612dc22e49838822103454449558a7229da493c539124e29dcb7985e102ea255430b861b13d224b452585e9096e15cc4c78f8d11592556aed96f30bc254340ba85a708161034287850d13d224b45008aa102061d3c93595932641249e29c88118b4e2a0a29cc89312aa265c4c185391022249c3d98a72924f1eccb7985a7131a249c7e587630f760f844c78a970fb20d0447f8a6713ce1b943d849978a72400a4c1c53912aa235c801495595024002408c5a70bea17f44aa88d7130d126624c8a028a7305a454085391306176c5154539912605d40b488b10ae2254c4dd85390f662042458c7b31489204644987630bea10442068a4514e626342b883e10a5e22c43dd8811152e135430d858b124e22ae0d596ae8a73224c2fa816932e203fc45585390b8e176c4568881132e1584522845d096e53224cbc5c72dea020c208840f28b212dc5228a0514cd262e1f1982c9307169c5408a17144a15c44a948ab8f46104420785f5115614e24a9c7a30822103420785f50ec65362491c7a30bea27fa449c5a7100b1ecc53e47f987c660aa3f5c5ff1a4d169e2d385850ac21fe43f58923100a294422e887d113e242452b480592461fac40285a70b0a1584205840f1126117443e88851306254cacc805f08ee175c53949838816103c03185d908ed224e40285a70ac2102c20885d11316228c27b80cd2b96260c4fb88929317248c3f585a70ac23e32491c7eb0ff220142d385890b0a1584205840f146a247451e85d1148a268448489491146248cacc47eb8ff2262c3f58a3493171fe426484c3149d1fe62d385850ff2229453787bb14ed22962ef887f8bfe28ba3fcc5a70b12158443f87f913421ecc49647f990fe224c45287f90b4e16242b0892701a206ecc1089b0912717542d385890ac2102c20884f701a2249a43fc87f0b4e15844a4889308ba21f444f898392be24262058411132d224e43f89490986254243fc5df0bfe21fc44988050bbe5434066959900be235c2d385890ac2102c208890909ee13ec2cb898d148a249c0d8875108ba29844fe887b052e4db49b49425141d242644e888f100a235c533898d117317ec4da4893900a) (ReplayFast.packedGroup 6 0x25ac1a0894893ab4eecc49496b9156249c4b589d512c622b4b798be3138e1b6404b89452139275646b84f7184e1eec615496b9156249c4ea8963115622b449396f317c60f144e386d9129225cc4a69591010a1dcc04b923f244225ac15c982f12fd275646b896293a71354b1149278f92249a4e8c1891ada27361c5976288ef107423b49cb8db2271c94a40e981d2058a4e3c74f0e9a39b23a0c3cb0e8126fe03593d28e730acc39c48ab8f8e22aa4ddc7651b1d26d65f48c2a9363613424f4945928a31940448cae935b5dc4126d4af2cad091e123824d0751261e71687651bd921ee43d8cc492d73cbc3b28ea092cf16a4b9c490d921a01940318bb0921b36e40308c0e81c30384037997c915b22b4486898712ce3d9c4b587bf1dcd25ae4cd8f63132638ac26a896b1319268606783b70121266e1568d5a92cf24344c788ad121a2da44b3899b130e26841a082b709aa13dc6148f6719863d0c1f085fd010e1904406880b101e1f9c2a98903135a1b6c3d887850eca3ae49b48d5b1cea033cc1049ad8e621b346e7806101612686486899892cf070c4b38ee6933724344cd8cc31c563d9cb9b880d0fce02147a197a51e21266e4568987121a13dc4cccf630f763d9a4c3c90d130e263e77387bf1ecd261e4868f2d16d222b44c78cc3130e30a47b3806312ce3d0c4cbc4bf010e24ea4c9c29f1ab5261e456890d16d2259c4c38297078a10141f184ac931f22b44868b6912ce261c14b83e7080a0f0c4c6cdcf054a356a4c3c90d1e5a261c661898d1c563d9c4c78c2900c63d0c4c8c4bf010e1ff24c7c90d1e5a0d04afe8f631b9e1b5435c90e4931b3d9cb9b880d0fb65db47a14987921a3cb445688d71852176403196f501063d9c4c38dcf077605fa4c3c3e7121a65dc3dd8f62895b12b47b34967837606c461488d7198525960318952921b1f2435648db8f4a502245dc5e112190bfe46d82ff11751f5e17f87d6927b1d94755492d87961592356c6ad0f662daa356c8ad125a249c4b183bf037625944a484f709aa1ab415b893d129a25fcb8087fb0ffe4db442389670f664da47a28e77130e5c94067835f2c6d24f615b81bb07861b34112893d0e6a096c02f8073292e615c4a687fb26d24db44b349878f661d3c73b4983a9d604b24b5c2b707861b3411287310e6a096c37695548d5b2594456894909ee258c0dd83bf0bb61ab44a6897f12e65c0403087fb26da25aa4bfc7b31ba11ab626a84f703760f0c15c86cd0e621cd433a894d0df22514356897704be2834404497babe63c4a40dc3e50786089440d87f292ef5b3471694231e8925964b48949115a258c4b281bb2f7e018c40087e712ee25343d98f45010e12fc05946c5856e1acc34b864d07861fcc112942109e61b1433d973b08721e94192497783765efc400888900c60adc1f2860132e203fccbb963f080e01f41e0834512ee033c8c78aa301ee1584add49779cca5c746c1496592ca25a63d98f2e92cb06ecbdf80630ff64db4447896912ee25924bcd7bf100220b44ad897292ef0efc2ed896b12e71ecc716496b837602145218d5d053e05fa4b4c1bb2f7e1fec447806302de18041f396f532e265dc03e8fbf2e5e001c02c972b09fa1d648c780cf1cca39dcbb68dde92cf259cbd386411d55259e75d93911e8925966328cc52eda32ba4b1c7b31855257e9ad80b292b70a6c11189be92ab0fb40b786cd078e089415a96f70c860b3400a80730ce25dbc5944953a6ba525a496c8ad0bc224b449395992b96017c06689490682254c26a861b0c3215842f4894d0f6606c471697711016154cc108d5c92a725340d887b3128a38b47978f4507ba25462fd84bf12cd25363d98cc492931f143d98f64928b02140438e1a92772574b6647fd8ffa5b32498d57528324ef2496c8ad11ae249e3d98ee892470f242b249218bb6579248ec2b51335241e15a822507960fb40b796f7059a5ecc33882911652023c04689072edd246637598049213017cb8f49078b5e219245cc2c72bf122de75a8773307e43aa459c08f0d8512b62568eb8916302ec13780b2915b228c7b087b31ebd22ae3d98f6091471f1c44ec7bd1ecd224e14f8c429123099c8f4488d810a0f7414f96b49103314c1528c4290f71d946404811902235cc1528cf290230a6c14f8cde900b59cc100804b2a15171e20a99450c4d169e1f68a79034a042c37545658bc256549ac802d0a730fac4a78053286914c634c896c84cf2024405885910a2099a297c4632846022c372937a89ef177c26a94c889eb078cad98fd2895b1dcc4b144998cb610a223ac36d0226057a22ec0cf06be4e5222dd6093035103e1f38603081e1d22208c6030c7a06a2035c06b00e20082207c00b0349102e273811f01ba541a18dc3ed0dd6068217fc31b05fe102c548440d8c62531a205c2ff0f662a2a1c2c3c507ce241a18dc7bd063504261f381092a190c6e17f8aa10f8e2a42185c1ef06350bfe2d382ff15060e1418582ff0a62117422d840d081e292c4b289e9078a29ac04395e72702284c081959112590e1617f845b070a1594525430b86160e1617f881086170bfc18585f7070a102c20881031259104622e82ff06160e142fb840b020e284c1f180ff08b617540b4836d2b220e34550887b0679102e22d85d502d227fc3d08aa0870b159c22d430b88b6)))) (q (q (ReplayFast.packedGroup 6 0x253e1f5894e945f04fc69943d3875a28ba1e7c3d3079d314e3e084ac98870acca2448af837222ba615c1ad2f2d107e09b841e8d2b0f1c34a4a3f835628fa614d1cf08e64c2a5f4c0d11c85095e1dd8169058e095a5e3cbc71bfa0aa46b54bc785460a6c6cf4bb1855e0a841538d7685a3089416845318d2e14c4bf24b9f83de4a125cbc8ef2dc2096a3e0c8ad2bfa1f045cf88ad078651ac04b47c1915a2e7c3e09873172e42125cfc8ad05721f463e887bd0f8e3dba5cbc7bd124d2a762c08a9c96d71ef43e38d6894e729cc2ad4b298f8e3ce258ec6230d392c6600a83c32e461002550c7c70f7a2dda33ed3b70cfa526a54ec7bd16b92a661f188da8cc72d3c3d98b508aef1ef42bb42d183f20b4433183a894ef07ec53b4a978012279a507c2b3044a0f0c5074a918d2e2374298c6b32da50b4616881fb0a612a3e3a88cbc951702246204a898dba2c32541c64d30a52a06312929c94fb517439f4a778eda0cfa539c4e50ee129be79c89431d011d16272876b0e89299e4718ae314cd283e4208a0f04b5292e0428a4a924f29bc042892694df32dc0448c6c94d7616c12f4a67b0f204aa530d0f532d244a252dd55f0aa929661598225078658044204a57a14643640a490e094a31884a924a318b7e28c2527d581172d292e0438e2084ff05c413f46a78e661a9c37c4a45811232b2521c08501122b32403c5f1100e0e62334d7ed048619a48764211a0f608448364a3da232441c1089156947362dcb6580f88cb3097c32c8258946b236c3634a318b7a61fc1d4405d80421cfc02e4927810e388a113c227124d28be1dc83b717f107669e281d89457115c89c4a1b9d123a1420e8e829023204450d8c8e9023021c0448c5a8c870ad411283c70c86096cbb2872d15c607744084a25878e4e32510c5ab2e0927b6214865b13d9287e26f8555009a524a1eac2af05420aac67b43cf87aa0f3c6444a1b810a37da50bc42700e6126a509d57104b9284608a8603163a523a507c02f28a528360398e94938f05c4b86406d938e01b40104a0791de1944bbf4a0587964d62501c085010e3862500c6ab13ef016c23449f193ee0d3e1a789f093ef0d3c4fb49ff8252048401049fd9c42021c63549f786ca0d6458c49f1964e0d7c71c49efa90a391c3a68e4293d30d5468549e785a618b410349df8b565512367c2c906851b1e36786c70871271e4e3802093632cf44d849d5a2ae2a7c89c49cb87aa0f7c6f2499b80d2266a4b8c3ed12e1271e46994fa933701bc31e4993a7ca56049e0498f802e139cad5498d80d2043e08c810e8e7f01a439f45778aee16045b2497788d218cc315877092e7089415a825892d70e5cbeb88d292d3180c1f69373034a047c375494986a657e249bc6991531043e08780208f831f040dc87cb8f7a1f1c66747c1915a0f9cb7381c532ee1f045ba87cb16ed1f063db87c116e5249e034805d0b5a246a486c049004122b630287d4915718cc315876e91270c9446d867105192206008800501f115b62b68f5116cd204654e828e8e7f01bc010451d8dc2520a063c73f018e13a2256c4ad0a3a2634408851d095a22041f2997713363d8a440c9931c5520464c7851d895a0a5c45688ab0a3a249c4088949080e0d041b68f71112643ac054890d110206b45d882a5173d243627b807d2105224e4cc82a512891ce677487651d15147645584ad052e22b449383c32a621dcc44983e532ee243449b90eb015214744b981ad19820ab4621451d87ca65dc1e187f30e720894a9887730c025bd4cb89785011a055c841875b00e600c44bb851d138e45e249bc9db055a2512486c3e532ee1ce41128297078654c40b696f32b32572c07089c70db2035c49b8fb513a9224e2568297115a249c1e195310ee62434251889312d243ac0d6896b115a12b414b840706de5bcc4e386d91395276e7b287651d6d2766163834b3115272e87480a3012e42724ddcdcd054a355a4ccc9bb1ba125ce61382ad173d25ae5e3829f173d224e4498c6492d3261c14f89459a221d946ae490d921a33cc1568e28921b0a8c14f8d588dd3042c06b86e8895b22b44a689991b9e25a44b9896b121a330c4a28c29035a272c71582b7080e0db425649cb835a272c7b34945998605ac5f18341078a39d47158f672b223d0c4a283b504460f743d18eb90dca561a486c96912e625ac456894d1332373c46b83e732e257c427b96e3185259d475c807d121a3d4c73a80d52b7a0b1c3fd89d91c560adc2038157232127661dd816904460f5c42b87a31ecd272e00d8f4293332534456896b07863d9c4b982b92bfa128cac88e2b19863ae43b980850eca025c9114973929a26624b5c94d131d25a64a68963913a3d7a4a6c8ad1156249c4b1817512d20f944b58949056e65dc20393ad06da3dc44b9858b0c36135403e890d129a06b48cd49738db225ca4bfcae3289d25ce4e389cb12e64c224b5c8ab129213dc4b5497985e65e142034977ab4a61124b4c963115622b44938969129213dc04b894512f225340d6897710125d1c4bf497987860ae4ac8897893af06b487549798ee647d49118973835a21ea4b4c963124e25244b5894d035a25cc15c897f12f225a24b9c94912d6258c4a68973010a06b4bba496b9156249c4b18175115a0f9c25196e32cea01f448689c70db242024b1c963124e) (q (ReplayFast.packedGroup 6 0x2c544d18ad295eb1b74b2e4aed954a041c5574acb95a606b455e4ac19c72247c5ba4abb8f76506a55ac40715330f8c1bb49c3954e06b45604997957e06b456a46a7b1c652543534951b06a38aa45ac7a30ec6137445a87b0928717d42fc8b54926f2d6c5b48ad3162a1b4c597491f8f662dca463c7c516ed22263e28b748cb31614afb452f81fa51d4bb644b9ab46385223bc1dd00410c7e26f85850bba18044638a79011a25a43189789081903f62e88463097211da033cabb30222cec03395fd01f908e615c8531044a0f941e18659153225fcb76831f0dda24da07ec0fd0cc505fe1df8c2a81fb0ae425180fd04723a1c3d9817e8473128c56a82b902fe2afc0c789c30ff64db462d417f96b617ec55e8b152ee20214404880d0fd220dc248894307022c8c9b4817f165d03f6acc88d700be65dc1e680fd1d0e265c54940fdab32017c46b8e95124e25445ae40678cc6019c7418b0080cf2cecc088abb00ce0d045a6807d0a5e2ad473a8e872dea020c3d982b72d26200444483bb0bb22d6c2fc891f2e361b6c3d786b3047243acc7480fc956b019c1a083e11cea0eec6158a938f662d6a297cb3b30222aec03383411cc1019e0338af51616088c14d852f156a2d44549883304ee2d2a549c7e92e022d3a297c8d716962b2c00d8b5080cf2a4c5768e830a5e2d34033417f84e62ba2033ce751d160eec2ec82230536019c35d8ad32dea020c0bf452f831e17f429785fd15ee3a2e3d98b1495ef5dc440487e910525a4c4ad8abc95db2a4c46b8aed15862b1449c8acc95db235c54985fd1d1614be5768af7097e14ba745c7b31c5b2c5449c8b5a95273aac0c78e8b2b322d74493805f15262c0458b84bf0bf60f3414d8a8c95532aa45558e2d15793aae74a8e8b96022c5c55f8b7707761aec7454e9591ae2b52549c18f2b320f145ae892700be101458b84bf0bf60a5c5494e8b84460a6c0334e878f662b4a741c7b315fd39d63d98abc9cdb1d8c5b44e2b96022ddc5928abf2cca2d9228dc5dd0a3513e63a984f8967738ac59d4e65871e08acb9e4e6196ee2afc5ae96932b6a5c72599cb330879390ec8094130e6938ae3e48e2a9c5b222c55b4e2b8f7e2dda5c9d7372f36256a5b6c2c906052cce4f5875e96270abc56f4a8996262a2458b4b1b97266392558cab11666035458d475f8cfe4f941474437886e0d743af4b138dc21b7c5ae4abb96da38ac5898cdf15761b5471587c515fa1aec0328e2d15a2390c2f083c52e72480472ec08716b1390e03e91a5169b01940318aa895772aec7158b138f8a2d3255dce391576235cafe8ad116ea2c4cb9b880d0fb65db45ac4abb9c5638e41e18abb00c6390c56883e72dea020c202829712a613245a24e439c7238ac55d97bf0ff64db4afe8b1328462d6271cc7c51c5538b646b98269c572ddc3dd8b7299bf337c3e487c5166d337e5b987d31671331639f9362906b20d44288cc4991764c4c1b812c96532ca45ea80d318192ca606780d11cb9228e45187fa836b06d44f04a6f80c23632511c22b004127863de8b289147229c9c741b5836a1f4244ecc8f086a322a426ce87086a3a0a3e3c105020631ea12aca230ef609522f7c2992ffd172e14c981c8997075c20cc1ef24e906d60da84790b963444451856f0bd62dac0e284cb08325a3225dc75331390b4615a83eb079605bc11282d0836b06d42e584790c0a1f5415c84ad312a17ac2b781c50996183446088c3109a1fa43de8cdf14de4da44f041b588f217bc3e587c7113a38b42b781b50b9612ec3068e2b118133ce3de8cf29c5b1ef47a74e2ba6da61ba714c3c72bfd386e1b4952a9c330df42484cfb8456363a4cec3c7044a267467d4de5870e0b7a168c2d111b61b2c34c86712f6d25b613f80f885a30ad411283eb079605b47bd825b002a01a416883a90516023c4b649e189225efc1be837f13c23b12537d7bf14dd377e1968fda9a7b1d9c644496f820a040c3b18c8888f31ef459484cb0fa211e455048c589ae1cca23cc8ad038a23144b78ddf0f7a1f0415b98951952172c66f969310021fa444488c31a7a172c2d085ed08f21aec7a74ddf8f8234426c1ca011b0611a200cc35f076a0062462caa1038a1f2c3e08d11099617c42e58b6b2d1a1f9c4628d3c9b9f0a945b54d118f7a34426c7c3e928812eae0328baa9b0708b41464d7380020b42621c43706b61d7a449c3691885196611289732fca1964000889292df2a840e2896e9ad71ef466f496f92de356e3e387bd1c6d355e35c95d89a7b1604306496f8f7a2ca445687bd13561f045508d110f96132c14d806507ce180c69e8cdf329e0e140d283450aee03fc4b74d3d80ca132cb4988010fce59c45b549ab8f7a1f044d58d10946704041aa8a3280cf5a4c03398249a6717b43064d278f8e3b12688c7c71bad33ce3e38e8099bf1f1c61a452f95ee14bc5614cc586a20c2a661c3df0f46633a5bdc06516f532be5448b12995b1f1c7a74ae18d6a1ae46c94adb954e2b8406a8ada99032d2420e8b6498cb307ca118b8c94770d7c51d4ba980c601945d44c5b96ba2c5ca118ad49797306c5e586e518652f1e63086dd18d90176469805c952f001454b48078372201a446c1b1111907360e181cc97633e6c8454a7d97622f1a52bcd3d14ad20761e58a7c88bb0edc22e46738ce6207227ec3e309f9) (ReplayFast.packedGroup 6 0x38ae63b81d718913856152835d2ee522de1c5987090bb0b1c1a3885c821b043445b4ded858e0d2cb0d416397be075c5d340db8636036c0b14d9588c6379a48cc34728c11ba63a8934081976284065810b12321d6a065c3ed0636069406b86e90b66032a03fc36d00fe0cfa69ec7630ece2fb2699d66b09590b8e163834b05c52d6e3b18d3c8d63255c35845c38b862d6a126c24d2e2d349e17e800101b134063a68bf299f70aac1538cda96f70aac1538b8e96bf2dec5af8c5081b30b24bf78c1b01b132b602297fa9903646434e4c1b82e633ea58dc3c130912ade6809533326260dc09a4a9d873a4fc2537c06314dd29ce1f481f90d9d288e0fd86ce93c30f841ec8b30935b50c4c6049ab87ca534a371c7631a2d1a06c728b1b0dc61a02484d169219214b48a448c187da50040d048af854e338a434c04b040d1f0609d90a28f7b3cec0688c1a8e1f288c960422d845a0a4213dc2c9078209ec4c447078ec62d4a381d7b50e1e1c0c38393428e1f4d2c387934484e70b5413988ad078258fc3e8441194e6155a205c3ed081655f43759805082118263698ab684e709cc55046078f860142139c8ad07821fe42f68d5b04e61f2c291812f0206025c04291e68be3000412397948bdb12b42e4c5c91ab609cc4d587ca8b932f640dc85c917b2356c4f087c12a6617c46b589ad1a2117262e48bd88b9b1ef469345c98372356c2e487c10bda23042e786070b9a34422f6c7c10c12344454e89470b9b22bc4848d6a8b931f042bb88c10b9a17244348dcb0bda3d72460c5f12ee24db4460826916a9316e14d948297b309cc3e54b9f973e1b943708ccc973f2e7c65b4bc1801605922f6c3df0dca17b25cfc6df19652dce11182992c99201e267880690d317342e48f3c8a3b21a44c4427384e6356a14ec29d0a392da6316984e96cf1d9c98347438e860b4a45ec06300c235fa41dce69086a395a139c27319e51ce63a68bd88bdb0a6c11185ed01121314a41883b1072166c45e826888f31d8c39c427384e65e8c456427384e622b455087bd1ad60f0430295db08f2653c1b485770b1e2dac4028d27038a2e7a2b7c223053615ba5b1c7671d6111e623c840f8bce5434207818a96b71704ba04b198ece3b12139cb5516b61ef4139456f8ed226ba139caa1128e07042e787d1011205bc30287d51a220f9c62982b90d9a15bc5b59369163209a46938221118220c41394b5b836a2a825aac7bd1959261e3b990eb1bda1d9c4c34b5393321d9c6ca4b518cea1be2135cf4f0dc23dba134c4c51a65099e0b5810104ce064c13582692ca12d3e5958b710ed22d9a5a6c1ab1241128616383d7312e12825a5c3dd2c05273e16383d7139d2c3e704959b0e592c2e1ae920893bb43d470489dc95f3041cbd0819a95ef0b1c0f79707020e5e82515ca2b21f929b62298a6c81970e340654ad38012001409a4aa98c420792515d16f041a443a229c4531456455a229c45308b244f253fd15722aa11448a34a6da5ba45523efc7df18a9290e026812c943331543ef8c74942302fca1d46f1a2361bc48544887826e221a504c00501e527ce16388a08a5f0ed4111852e938b088c4cbc763135d24de3af93f2916f0b3c06d960e91432164427894884670ed4422823310b122461ef8bc0911338c475f81ef1ac5082e45b88890ee6082c75f48898ee65f8c875409d82020d5404e48878aea15b242dc011000a643a13ac2751201215611693c28fbf075c62244c1898229b2171ca090fbe0b8a41ec49b093a109c233802086ff0dfcb0c46ad907a0d0a299c533283a066a331ca112c190e2616387a32bde0e243d788512bf114be37289f2861f0facaf0430b8ece0d4c083853310aa0c2a171c3b705c5095e1db95bd0ea2611a11ad5bd2c122822073c8090335036606c80e70041073e9b6830e81fb13742b38a1880cf019cc088b3b0cc603f446b8ac1094601f40e795b92cd614bc3d987a3169a2d6c55e8b2f15fe2d8c2ec83db1c5a0adcb1f83c101ee2c8c06a95bd04ae464440082352eb914be46b84a32b722c047158b5d16ee222c1e0963f162d13ee4448b7681fb198c07e89970f662b2a07ec1cf0d5a56e42ff959906821c0402f856111f203f43d98b5b16c614bc58a40fdab960334acc805f16ba2d9464080fd110e228427d874d16ed1ab6356941b0f76265c356c5e1039e12e62ff84d90c31073e3318ac107de073c35684b92dea128c04187b316ba2c045a48463138a51d4b8e44b99122265c3d981cf90b6177449b86012dea65c430b808301fe12b45ad8b470ac2073c21a84b916ed24de565889191221ecc49b495194862c340438ac4926f224446b8ac106822544cbb83e3126d25464488ac1068238b457f48919582216c1a088d7012e576c2568e95124e2d7458b8b2502d60f745bb87a111160ee458082b932ee101c1f18345025e2cc408382c71122066a42dc85b0cc522a684780a32229216e560885b0f6622a44cb84a312a22d341f786ad155205a453f8b53161e222c57c4a7f8bae1e8426e8b5d08c612fc2f995670d762c02454c3ef0d5a1ecc46b83411d2a2d744938b1716ca05ac2fb84631116137453f8b01101265dc0cd83e31661216e5698b77095a2d8c55e8acb32e203fc0b485d109ba17d43d18e6d2c6622a442d846316b52b4e560834111ae12b45bb8b6316b6))) (q (ReplayFast.packedGroup 6 0x564416a86d9012e572cacc85230ea6267415c98cb13c6186c26a8729306e24c49fa82010d0228ac67587d11a19278e3a985232b221dcc04b815d064e48fc3c39226933b101c0ae856703ed0c9e3d98926821b039c08687b31931043645684c101ce0b544ce89fd012e04344f18a34821b162c2f080e509aa5adc2d987cf064e043474189b4821b35b4072810d00d6045c0b049fd81ce27f451ac7b31c0127f626088ad01ce267416a89ef0db202144f184d5012e481491888f9098627e63d98eda93c71ecc7688da311163b6a4cec0e727ce26744d1c7b31dc9267607388ad0f6625762e984dd0bc20f2c9ac80cd26ca17dc0b58ed10ace2eac2318eda915b1f540d796f305aa1b64c2a8523276622b24a5c1af010e021470e48ad8ee645e4295c1af3081130626080e7115a1ecc71a44c181ce130445695ac8983130429580e6915b1f14073452bade61f1429587b31eb514ae04283c50a66564453144c181ce06e63e287b31de1039e07381b9049b1efc71b41b981ce0eb41ac87bf199e066e15083d1036e4dbcb8b40e78a560f14b7980e71c4a31ac52595910a6637c2073c8ad0a5606e41e280e7012e56440cd8c87196a1b94126419b878a56441ef87a302d6292c260894b0da60b1c0cd989b1b89252e757894b1b2513061e295912b965bcc291936505721dcc2038157053a3a9475789a31d65039e0d783c5198e02140b584c11ba6564475e8cc301cd13060d796f31eaa0ae400f85331d790a76083876923dd06e629583c5115a2674456852b12ba4d941e29591012e1bd44cb829d1996315c0dc8c871fb227e214ec99707be292cb2e8eaf1b263b0414e88391d32225c26049b593c643aa4aec52b078a22b44ae899d9c6631acac88df114962bd4710495d915a14ac1e2895d19961b7cac88c87049b0934624495d915a14acb7983c5010a56444ae89972cba3a944d18eae932f1b7c3728f4a92bb3d64c3b8eb28a5722b42959365192e37fc6d080850536088c4cb8ed88a5722b464b8dff1d9e14ac9f38da112723b624a5c763128f0a6c475c223135d14ae7678ee30ba214ac76c48c38f763252456cef3078a5bccac88ccf1c6e3d743e88ec4900f3af43e8c0850a651f2e0d78f488f6f06bc7b4460d835e3b52302c049009a542a199c36f2c5103a611283c7133a0ccc12c40db81d2036a2f7c2af1acd17b611283e911b619c42e7c2b5044a0fa446d8e9503f635cc34c825a8b9b0d7cbd445c9a7fa1cba23bd4231e9d03661e3836b18360364164952b2fde11da0dcc1b918d516061c794fa8ad7030c07c44cf844a0acc1e188412fca28d2139c35f019a63420e0c9fd037302240428cb4836b0ddc20341af915a1f440da81c1035e60d45ec41af835e07040dc827306de58a468841af836a07041e081b904e60dbcc248d5b0b9217b40c78231035e35ac0e2c36f0782038cac88ab702bd070667981b58fa222b40da81c5154206d40e083c52b2206e41a082d50f96356c2e696e7094612b43b998cb1a222dac4028aaa838306d40e08d6a898b021c4ae939084d3018469841b58c0a06d43ea41bdb1ea14a485f41b5836a0d040de88ad2bfa06d20dec6050faa133c2628d6b15422d540de87e91186173c2c08268898b35ac25696e71a221f2c5aa84c5010e373c47544cf9ad6173c68893b10fd2230c2679682836b06d445644cb8bde20021cccd3d136906d66ad856b036a2a8416a860d078a0e6425198cb2b222dac68885cd100a132a306c399094615acc818b6b1ad6344414f81d7076e60049d843998ad606d45b587cb15420e640428809101a1fa441b860d1a22595c5b98d6b27661732306c3c30572314ca988aa50b9915ae306856b1ab518369b288068ad7201c2b5989527a60a5c02f8d1116d62d541da81d70b965df44a5456b8ad6201a2f5c01b1a9115ae6888b6b0f960ed40eb856b07310636a44959f031915ae40488293072172a0dec5cf276206f43db44cf8bd6133c2b5860c900f35ac6ad88070f9635ac2518d11128e2d52403c5cf073220243f493b11a22314c2e796830ad6201a75ac7ff0aa61662631d23323d614b49144a45948a318a0cac2a305520ab466840b7810e02dcac781949d5748b410c922494df29bc11d4e95856a4f0245cc34711713a2ea44959f030d2bdeb349494955f0b1c11181d703de0d1c7fb966c9557075c0f7876725912a961a38af68c132afc5528aaf0c122aaa3dbcb010f6e2bfa57bc3dd15ed2be60f78af897d32ac46348be89d071d8c3b38e909ceb4fd4ac9804903411d6e3ad81a298d3033c0698bf289f3137427c4bab8f421d4caa5416382c62ee25cfcb9f175631a24e5c9cb1c020f5c7484e6d86d61a5248cd8f726cd09361638918835f06bc1264e1583ae385206cc36b01b12be61ec8af8907b178c41e4e619452428a260c5f30981289e2fd8a2696e70f5c5b94bff8baa5faa54bc5f517fd091e00082468e8706c4c3744bb8ba612ea38cc1dd152d1b1638c86c48aef15dcc14440f878a103a2f6c2d50bd903260648742836b04dc0da43a783620e9a4c7c171131d38e6a4096951c125224c194bc78bce57d25d5cb9f178d08ee5d58be4846f08dcbb0823b235908de96b823725fd2f065e081669bcb0d740eb82a52c89195632a8756913f021c76c48859bca08fa2d2c885113e1692716c0871e51) (q (ReplayFast.packedGroup 6 0x6414c4886f911f21a641148a6b08a5043e0d7824d2de6615436c80e126ca032c25696e7079614bc15c801f0b9e025c26b8227021e008406b84e723024d642d482010abe53a426945cf835e0934b7986d930aa032c256852f0572007c9b296e70796046404b84d7230258a40ae93590b5616a42af804f0876134cc4886f90d3208a4535873489a7134c30581eb30b21cba269c1af1ac6344c67a8d0709a6353a2d3c021012e089a297c1af00061a7c8b744dda4264bbc052928889831d041e59359030a26344ef4441835e38bc7b68f472f1a5f521f9d70b0871093606584ad0faa038e2c485ff0e01032e06580e33016032c5f187d48197038c126834101960dfc3d987c51cfd0dfe73e87bb1d010936065824d01960dfa126c7c904990dfe13c8e46831318042d340cb86fe038c29180cb11ae0d041e296f307ca572cac884030db21dcc0ae869f03121d8c3b380e4831343ac47c8571269a039e3c6934881cb298c3e28ec481970dfc2f080e503120dfc2f080e307a2032c15a8e8b06e6039c53c83f905021ca41c4d77f1c75032e1bf852303121dcc07186d901ce032c7e6893107121ecc3b187bf13de269c74743898a461dcc1c487c90e9e3a0c4d38e9087133bcc7ae8f1f1e7210741f940e781ce1ecc3df838881cf11043e48ec501ce333a220cc991d223b9476d80870a650f4626081b98f9206e20c4c37f01c60f443e4874f0f6611042c593e71ada186c6d1805f031212dc26a8edb1b2a3b42220c3d10f661d3c3e4837f2be2178436c8ee5193225746d184dd1a490f461bf85e107a20396072858b1ada186c30b85b30a323f7c3e743d181c60dfcaf885e10db2130422087bf1dc6325c4f78ed902d60f8469183d11b42137674581d721f90f462fa891d07a23b3c36d85d108c622d2220d5f11de6110466744c189821eec3df8eee89833bcc3e98f6e88831b640db87bf1eba1d4487443d182da0f2c9b180690b9d0e267478c9706960b1c44f961a83130fa4af885e101ca162c9f381891ada0e3c30b85b30a321f3c32d875727760b0cb7643878f7e33321bfc0e306b31f541a087b686670ee42eb86bb30260e1c0ec42bf835e3db2073c1b71371038e07380e317c607146f187b31bc1071607180e7038a0cccb7988d717c64ecc3d982be8667039c07181c527665bcc46b8be318ee38fc3e88e70857f31e473987d11c8107160e287c9038a038c0738be304f31ecc72441c581c62f8c07381c5049b1efc74041c597c6391a071c0e3022306bcb9840e381ce044407187d507ce59d40cdc1af2f89038e0d780e702220714291980f0a561dcc3ea819b01c60dbc0848ebd2ca626dc6b0419b835e39ec2fa8e670112066a0e2c1af2c2a4df404185a90bd24e0c73d8e670ec60f7c0cdc6e50f62240441b87db18b65db4c568d84822306bc073827902225bcc0cd85231ed20ccc0e2419b835e0d6473741118222066c3e4824c822306bc0888807198d09e69d987d4833706bc13c8111835e0444b798f5482230c2408881af057d04460d78e3d18ea54bc088876706fe066a13cc38907920f4413c81b7031232e21e8c1af2e950e260d7971886b306bc71e87d118e90c260d78eea857f04340db8cc6849b06bc64987d11d1904460d798cc821b06bc13c40e7821a0c2412680e711ae0f440728e270f7e37e2086c111021a1d4c2758309049a178407388d72be2180416a85230db2261c1e882bf0e1a0fe40ac815d29fe06941c5973909aa29f41c483f525e10446275824d0bc2039c46b95f10c02043416a83cb022218a2184c3590a46039c12695f111ae0c2416a87731d0611041e880e50db227bc7728e891b363b4c82e852e8883039c12695f111ae148c0868e830ee60c242f0860105aa13ac3a986d907a20afc984844114f912cea7f81a507165ce215fc5e111ae180415f84418e1a0564a7f81a507160fe426a973887a3178430093bd139a4d62184c0e7021a09342f088d72be2180416a83cb0c524f9c088c74126b2003c088875b008e01243e485230ee61b644f78e8325d649cc99d8527269a0574426830926390d663e4810c849b06bc08680e705aa148c3ea994f2de63dc41b686d930aa14ac40292eb0f662222086c0e706b2235c086824d1bfd0e2670087bb1bf90d660d78e2f021b039c08695f10c020e24259835909aa5adc2c587bf05aa1b6429187731d8a3d3c78f8f5d0ece130c374435987121efc073810d07120d641e883ad2be2148c3b986011bae3b1479c876704460b1c7a785f308c6274416a86d91eba13743a885d120ba418422043598bc257c41e593e726b21efc16a86d90a461dcc7628f5d06b21d9c2b38751269a057498e44b3821a0e2415080e711ae57c41fc84b3057e1bd43df85230ee63b141358b6689674d9426c4389821a039c46b95f11d06272c77985f51db2022437287b1120220dc3ed8c5b096636849b28ece821b06bcbd681af01ce0b5429187b71dd63db41e296f30946653cc4a95910ec661541ef86d91ba60d147b882971d7a0ed4111905d07123582073c0e70f9204341e29591012e5bcc07382d50a461b643b984c1133a32fc522874f0ec648fa4cec0e7021a5bcc2608523078a56443b982d50db2025c3a9832716b648fa260c10d2de6039c2608a0305aa1b6404b88ad8e9e4272260c0e7021a5bcc45684c1078a) (ReplayFast.packedGroup 6 0x6c4625419f80c21ff2001c16f05d20dbc1b68385081e0a5c14082b3056e1a7c001819f278e23e402482fa881f0f941c8840480071a7c0018ff0870b3e04b77816f11f20e1417483912c7e1a7c1b6836f0b7216c4b6193c70c2e00142c4858b294610bcb9a80e1095a417c81b843508410e1617483912c7e1a7c1b6817102e60e1402382810a42008446e80312d850e1617483912c7e1a7c1b6836f061a1624b7482fb149e012455493dc85f75ba4c2696c285d30e44a8d419f82da05bc55b8ba117ea2dac6088c03035a607a084c3a100020bea01fc8d70ac6042401f87490106103cb3583e711ae0f143db84052c7e0a5c5158d0514060afc50c888907ae088cb44895a8213067c084422f853e30420d7d0e520fa02ac8ac419f84ca00fc3a483e70c0606941c296e7078a05b42d1972f2ec601640c2818b243216bc1748402807f00fc0cf88d7021202243d98b568213042446b87b31a61067e1e283e7080a0a5c46b84ad0f5a0424455803f895a032c01f81af2e561eb4117810907ce235c1e2972f0b52067ca86973d14321f2c05f852f0112012c4449088835f6254a8580830f5a042401f84ad0196235c14b896711662c445528b71035e23ac57d4967aa161eb40418109007e235c6828af51a22316c1118d6b135d22ce25681052a160f9c08481a50b524f44a388047007e235c45987732fcd22ce44490c08f5b235c2b1c4a30f6d04260849894850f1dcc89a422f807e12b406583e7078a3c543d6950b12ce0692084c2b7137d03162b38b60807f12b406583e711ae0f1401f950b021206942d493d1005a014c4df822f05a222cc37582b70b1e031406e9489050e358c36c860b0ac6459a117c9bf07ce65dc46b84ad019600fca8583e7034a16a49e88053012a011c4c48109110218142db8083078a05b4c1b822f073a1014ca78297064638e44558b71140631cc15f8bab0aea1d3c0eb89090a1e43f2455c7b30ec62d5c69888eb18a908be1d48343115608ba4dfc8d70f6d00fe25680cb07ce0f140b68123007e60642d485b727a2543401687ed00aa0ea4a8e8402807f12b4065811d024626fc03388d7007e36446d64dbba25e43940a290b69b5b163c4438a5706d236b26c8c123007e12b4065811d137e019c46b83c50016062c2d78dbb1b2221826ddc8870b1e36b66b186d922cd03161f383c502da36b4c0c81a5018a00341d485af2a1936b61f383c50b5216dc13f950c9b3b4d942044d9587860ae4bc74d938f0e43aa6c8c0592bfd361632886570e6935d6c7194949ae71f246974a2387d21db45114d6d826e05d4c3a4b4f91ae09320d7c1af169d30860d78c209ad706bcbf14889835e22223efc1af0fbd019e0d78066937706bc4dd420b835e082a495c1af1255000e0d780029ac706bcc2a4b87835e2e1a6b0c1af3131357e0d797289ab706bcc074d4f835e5e326a2c1af27a92b3e0d78ace95f706bc57d4a87835e2a1a69dc1af1ae9319e0d78c66962306bc5884d31835e38ba697c1af1e6130b60d78c2c9a2706bc7924d11835e37ba5f5c1af17d534360d78e3c9a1306bc7514d07835e3af2682c1af1d7d33d60d78f0696c306bc5b04cf3835e3b7a670c1af1ea9332e0d78f0e994f06bc6534c83835e320a63ac1af18e92cd60d78b34999306bc7664cc7835e361265cc1af1cbd2c7e0d78b1e996306bc7374c93835e391263bc1af1cf131ce0d78e7a965706bc5954b71835e2dc255cc1af15712dbe0d78b6e968706bc5a14c5b835e364262ac1af1ba5314e0d78c54988b06bc6e04c2f835e36ea60dc1af1b912b960d78ae4983306bc6834c11835e3382601c1af18892fd60d78d1297cb06bc6b04bb3835e2eca5edc1af17e92f660d78c2e979306bc6084bbd835e2f6a5d5c1af1ac52e860d78ba0971f06bc69d4b6b835e357a5b3c1af1a5d2d5e0d78f4696ab06bc60c4af5835e3ab255bc1af1a892aae0d78bc8954b06bc5ab4aa1835e32c2547c1af1ccd29f60d78cc6948b06bc78b4a35835e3322515c1af1e6528660d78e30940706bc6ea49fd835e3c624f1c1af1df127460d78e52939b06bc6d649cb939639fa048c3bb0121272e3d98e7c936f06b49d849a7977a5db45f2499d834a515a4c6cbf900c63b3a009c0050022004c48d42179f52085c7c8495d8ad229324a7c08d129d24763d98bf892032e340df8c988d2f1efc60145ed8d661b2c34b85ec918b49544d691fc916b06c40d68b39049a2fe244fc67112ae0a42426c57f146520de30094352d16242a403d57520ed1f463d287a708711f3e3e78b8f00ca2e623e7c0612d791d6e02d85128eaf0e2ca9c4741835e33240d68c2e8e5f06bcc5746e98bc25be2314c1af1b221da46e64289ab264fd4c6d8160807b00f414490ea8beb06bc7988f471eda24e471745e993de06dc2ebc5d718e61d3463b45d78e9e2a3a2e7c5e10b4f032c2c0d501095914be2f3806b004216040c544d380ae01ea260c48b2ae9114e0d79744844f06bc50c410f835e3672071d129014e423206bc24d2bfa032c25680e301ad03860708d530e9e3412070c74d0ea2342206bc24d26ca035c3db82b9003e2a04177867d1189035e12680e1019612b4b73810f0982035c2d381af049a5bcc36c810f30aa03849b280cb095a5b9c1e5811913be156c215852f0316013c21d80490572135c00f84d303ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd4c63b82c7057e1d944b1823105720f0c06b8c2d109e0f94112831904ae33840e880c904b625cc6ca86cb15c64b0402994530c7600c487f877328f65e2a064c7b704662dbc3ea8c771a0e0afc3b2896301ae213c1188c2d05720f0c1128319058e2f941a9825719c2074406483e5076e05a41ed87a3150e085c0f5802f03d218fc3108a812e8645dc36d8b570bf21ec447e88ff108a2164428987d0d4a0c5c3a586bf03e20bfa10bc3e505725f944208a5904961b1438c8210819308941f283c3057229ec10b80c92fca210452c91cb3096092a064d84d03d600bcc2281e90c4a2a0480a83a901925624169851f30f5085e15c8a7b044a0f941e189731ff23654968987b0eed074611283e507860ae40ea825b12e63654362987b15c614c410b83a913ce0742427cc7712c6035c61683b702d21f541e182b91a0e0afc3b283db0f460b1c5f28d311a9e0a7c4a488a1109e214c11087e9104a26cc0ea8d9504b234bc5718491040206b4be792df14fa5b9c7b849b386a608724b1cd0718ee0afc3b283db0f460b1c3ea8be518aa0ed40eb89631a62088c66188a100c205ac616803f14f9258e5f28c7718aa075c15282bf0faa341c15b8d4512c626cc61683c52de6632c36c8d63259d26ce5f28c7718aa075c1528765058e0d4c030825719c2161c27a92cb259a4b443c789b3259d35165f28c7718aa075c1528d07057e1d9429180cb0ee630b496880612912472a661c9490b9620b442944538eae0a2a087c453021d215e7108e33185d199e301866684671f5442b87b7046629f218ccc5500be018c12f8d451a5d08ce68381371d7231dc01f8c2d02d2128c62a82bf046634c46618b568467128c75e81371d720adc68382bf07b61e8c62a8c7706920b1c01f8c2d019e05a41f3813704161d9430181a51d6603fc11983189d7b04dc01f8e1c998717e41ed86e5198623f4af44eb9807e3874086445da79a117275bcc53007e2c424f2cc75007e2ef2032ce3300ca00fc6534857857e341c0d8810d13ca31da0f6c3d902d6215c11081ec9d6b016c2814eb3819e018492094ed23353ab63d987ca92d70facaff81a5023a25aa0e3c40926fa071a751d10513d642226f7d62709e525be4b7945e94ff29fc4678def22912c663b18b1893331c1c4cc4e978ef645da748d3f127e531fe081810518fd3a3e3dd87c5199d309e5c48c271d2e298a746c75118493a163e28ba29cff1894a684e7d96d2532a73dc74f0ea23d6242ac28b10aa0a3a4b0c7d112c139e673c835f06ba2b9273ccc1906ce2c7a737cc7518060d6c5674e678d1a59ea730c7b315a9397e3d98b70997f1ecc65f4e538f8a30ca724cb69292939163d98bd89c83066c63b488598aa1b9e3d98a028d6b221435a86e71a7d1ad635b86b519b122166938ce30d763592356c3e90d5906061da8885030138ce032806117911d26118874897fb08c4710806117f930067198c009c7f15fc7864e3dab2a266cb9e4c699d9e1ecc7684be997d231a45e84e338d7a00d49b84d119396033c68847058e161c148b94c1583763052718c6971d8d305660a87b3182d38be30885429c4f539c30b43318b0a217c19895f69c4b27443a78a4481574204a4580ab22b932c60688cb09c43018c0328b10845f0a6c1174e1d985a06ec5b747a38f461e8415f4e1797d606ec5954b7397b206ec5b84835906a2dca700d097211208348434def919e113c8b04de1a1ea62ac88348cf94fe1164226914a8dbf1b7c69341b38bae06cc4f746f38de6233a6eac5ab2a7d374e1bd8dd293d30d944f44dd3988615e25b6c3c716d9373618182c906f137067768dcd31e928462868a10953f5244217492f925e4c3a4eac38b2f25009e6e089d5153e009a6e7d6a90709343e4a286e38ece1b8a1a8cd0f06c20d447424d0f9a320d346874dcd828e429c85a820d214928a65148e6121c204f485e46df8dbe385c3708f288dbf1b7c36e8e109b931eec5fd4dc193aa44f4223914a870f1f4c1c34dad8b5a52d2197c32f2ca53646611874d186135ae310991a9aaf0d7cc684d4d819e06accac4d279e6e3cd2688c9cb01a6308a07cc4df09ce03e2654c98b1395321636f86e11d6111e623c8e831dd1304e346868f1a5924f63b1893c836b534c0da49778a9e25dc2e24bf58f8a3ce25dcc7c51e9d2ede3e287bb1e9d2ed6c808a129767307c21a8c08975f198c2d582f29753033c0dd8eb527092dae1648d272c49065e2fe83e12f76065a588cbb70f662ee257ac74f0e9a36024dfc9bf02212b6e64181ad17d52aa65de81ad18e9293e62981ad1765270e5d0803f180526fe15b87b683b3176c0ec46eb974206b460142cb82de09f416586ea910b20043ff882d108e22124b3c3c531965bcc36c8d6324f90c3eac8836d071a0c3a46bc8e9281a5232459c0bb26b605e2444cba9111122ae03081ad12a522260308bc290e321c487247ad8af2353485e4149a18a43240a490a08e9332a40308c168b632ebc35b8c148ac72ed46ab8c12881f040c0828c848007000c207452f89aa1cd21c2cf791f010bee7d98fa6833f107c56d4003856e0acc1428003033e3e140b685b90b6205bc3db86190a223e04a0d868f0dfe412a0cfc7b7052e05b42dc85b102de020c30c84b70a220bec7f98ff10e0a359c6718ba3033e311a17dc16d02de270cad887bb05d3) (ReplayFast.packedGroup 6 0x12b45fe807d0d5603fc60286d905c60d2c3b38fc90942381a416c56703b20adc14b847501321d2c44d88a11a5a20b407e96e31a55228604c874b00c2159c1ae81d708ea076444d82d50462628c1b686be905b02643a58ceb187a34b403083dd010a17dc07e8a8d1a5612dcb37456783b20adc14b84750ace23e4416889b846202642ff85892d6e186c5fe807d0e52468a416c8f913ce23e404c874b1bb631c472880612f5e5c5a2b3c47507ce13dcb7196751cae392c368982f1bb5076604c874b077611d4203836d06de1aac0ec882d0d7e394447c83e70c025b8cbc28e4f0db21b442b39166905b11d404c874b0bfe1624b7396b718e2392c72684b987b230aa0ecc475080e0db4355836f068a02643a583bb058e12e40eb882d11f2276435f85ff2b721624b5b8f0b0da23bdc35d81d8905b11d4203836f046202641f384f70c025b8c36c86d12f0a186c5fe807d19ae2c3c8d944b986da1aac23a80990e9612e469589d905c623e4b738d2c897317742c596e32b72226c61e89b91a5911d604c874b097211d447c810d12560184522970110021ffc41688471c4a228223ac4b901321d2c03083e72cea27441dd8169148a1e842ed88f3052e26fc1118b6706ba075c0c085cb019a209c23a95c50d5523ce1f3967513a2291471288f313c65b9c66580990e9612e4030823519ea0884203836d1c722d9c35582a503ae1d9c96893ff259d23ce25c80990e960184b1d88f311ea211c41688a19bca2d9a25cc2211399026671883c509725644b2d8e31007e228465088a11e3e38c425c83e32d0a572c066803f11f20f141f08099095a635cc6840999e3e5a1404c85e710fe1eec78d48a1ad0a02642f386d310fe1ecc3f746d38f660f6a2e9d5b907b512e6718803f2c5602647189685007e23e435f85ff1fba16142c485610d56572c06683d909723c7c5a48f0d0e9a174c1aa8101146605442cf97f70fe112e635583d9013238c4b42803f11f21afc2ff8fdd0b121584ae580cd0bfa28ccb2c4099813223e401f8e30813338c4b4283c5007e566402f80992c7e12e414b82b911421b4c7018e0f13223812369c09909720ae43698eff1e3e36cc4458f048da700fc1e280992c7e12e415c88a1052e1b4c00d96ba8da73bd47818b931b4d12e601f962b09720f14b42840507c61aac1e695cb019a178436983db1e0a5404adc85fb00ce38fc51946d38da61ecc77e46d392f6118c36986e5144e58f425644b981320f14b1f8e0f0f66383204cc03f2d0a0f142f084b9193e2c6c5b082312e720264ae98e0a96c312e46d78b612bfa382a5b0c4b9007e327c77d8f1d2e6e20343ed976d1e012c6e25c803f193e3becb428f1d2b32017c14b89911e012ae61f186be897312e47e84ab78d3e399c87144b98f761bec2f084b907b52aae1b890d895471b342974a8798e230ac7254a7b858222ec1614a59af4e1aaa073ca590f1e1dec0734a5994b24d4c3c2934694b31e0c3cc934c93fb27f43bd878d249927f69258783249d25ee3d98f02921f56e478847798a7a164234bc0cd2b96243a339c56901a2605cbf843db8d2e19cc3a58f130ef22d242ba897b14b23964067835f07b6328c0818aa31e3d0f6e3bc8b4914b239641af86730e96033c789857512f627f4cb883db1e3d29664bd89e793161afa4bdc779169219cc0dd874a8ef31a5c4bd88f90ef125ee4fe803f07ce1d2c78f87ef32ee13dc6d996e32cea3bfc78696651cb11fbeb318f1c8ef319cc3a58f130d7e27f478f83e306da57c46519605080e65dc15b8db30ef2383a34bcf1f0f923b22339cf1301962d2434b86730d7d1a5e47c81c3007e3b22339c9fd0bc20c1c34b8ec9007e54349d98f13169215d46518103019a23e469a8367302a634485e87ef07ba51dc026804b26da437486a87430ce5200e2ff880292c738845ea4935887a18b43158934846f4bd490882372d8a4bfa4a5d1110a5243024a4ce21181a01846db4935a7ea003c00889348f8328a403345798af21eb409f87c091ff16d430b48fd91fa0d841ad8c9291fb347c1ab8c189183230455c8b1f01aa2d82460cc2119622ef2450cc9d18ba326c6518939189d21665fe8bac8e971d2c6034851859609f4aff8f14909f149c9594777aae2486a3a5c7b318111c6642f8a1f29d11aae74c87b31d3508b623486ab04591b16216998108551afe3b990eb12f61d8c3b38e9a8d4b2f941ae8c768c7f0acc1e1985d27da19346f745f9a24602bc8af451d85920f8c28e42218f6e0ae42fc83c3057254c4251822107be1d02110c4a307860ae4a9882208bf358b406b445d821a08841ef87b718e62f6468286fb0192176c3a787d508ba2dc42add6e7041514c67e880c8844308841ef8bd88443088428fc3df1469088611084419a0a0f7e3d987bb019108866b08b87021a1edc37d80c90f420efc3d9819b0faa0b1c3a78ead2e4a30ac4048a2b0fd2211442c97012c86088450181d51b290f6e07f8aa2875b0f0470d427587be09d43d84319844e021c55b8a8f03ae311218bce7b13950bfe2c4816085a72fac0f78aaa84af0eb41db8bda84670894bb288c0842f1d8429581150c065e142ad41f19296319c0448aa083d71e0c8ff41d1985a06b453e40c997ca341c1198b6f0f6e1f54064836f16360afc6988765053e1102064c7b704662dbc3ea8be51a0e)) (q (ReplayFast.packedGroup 6 0x524895813d2155129e25380988ccf2e7c0818710828729b404c413b8276050c8594603800223bcab8847b1ead17e6c9b80988bdb4f6ca6b828a86230c4c18895ec886b10d404c447582ea215c0dd85c9019e0edc23a81788bc70a9462a45d38aea28ea2e6c2250d9617b404689328b9306ec0868c77037604340cd459b84ee2a3a2c1c3ed27e23a4459983052f7915de09b8be88ab7033c0688d808a6f1d343a78e7286eb53a42e44217a6e6069453882170016270218ac773226a11e41538998803b007404c4217ae563c5403b401d89ee14dc2ad801d1666085cb7389ab06ed085e00e855b16660fb429b95a106e900763ea86fb019214dc2ad83ed1356007410b96e71ee2166c256401d807e15dc2f1801d0ee6160a00ec03f0aee180c18a81a50ba600742e6440babca033cad3437586ea043420584088ba711745b987651c2d1736875859f8f662dca2c1c4ad0a56160a29bc6fb07da167c29b95a109ee032425687730a56166e756843522a516562fc90ea8a6f14dc2ad859a862b137c30189850aaa0c5452a45778aee165436c80f71ac62304924459f8a6e156c1f68b332b42166e26784f7289239e229bc59b0ab614dc04785cd0b3e129cac093fd0e65167e2cf87f30fa917362cd86012735167ec7897d90b3b00fc3ea459b89aa156c20387d48b271ecc5d5455b89ee156a29bc3ed286a14dc2adc2b70fa914de3ea8667166614dc37d96f50ab60324256852b0ee63ab421a922b01464be229bc6670df614dcb7a82b7019212b4599852b0ee6160e7568593150914de1f694350fa914d6345825c899f133c1b3836306a62c9a267c9e915b9129e8948f092249128653f809888eb1ffc2a985cd0131009e0138098883b1a0404c4417883a02621edc5370b3e14d21e6c05b12190cce10e85cb1052208200cc98b07b6314c63a8c03044e29f414c83b507c60f141e685cb1056211c2019591068a2b3c3a7833300322f1c65343db878a58fc63343cd80be4f4c0324381821a26fca24872e85bf075c5f242c598b6304445c8cc683b3160c04c40d9aede03620bfc8a32fe105f627f8a2081330264718409d894e4ac204cc0990e9605fc04e817d013a02643a581bb03b1092e1e083e70c025f5cb7a99712c7e262ca7041d9813a23e40bf80670d2e2d1a0bec1bb16850276b42817d013a13dc0ec409d82fa027404c874b04963bf4b498db109462adc78d424b82fa027404c874b292e216425187c501321d2cbdf8efa83db033c6ab417d879a0e04b15809d2d0a02643a583db076e2484af2817d019e0d7c2ce85d91e1605e477e805f012236c41e184171c1a0f9415982251082237412c81d504960b1416f8843109207b43fb86ab0942133c2ff93f10661105e1e6809d01321d2c1ed89212bca176477e817d1e16165c2cd835f019e58acb4283dd010a5dc4c68880d1e221f6c2c285ff29225adc25b8f1b30ce3c0a1edc3811cae1ecc72c43cd82fe2d240bf965887030f34b1583810f6605fc5a480990e9602741c096b91e190e0604e817f01321d2c5a38f0b2fe2034420b838106fa36c41ed86ab109a17ec78143db912638349b4829705723c6cc068f02879b262c1e686be869716142ff93b70e310276368809d0ba65a1204ec3db08ea0d2c04c874b0da2328c78f8e591e1a0efc4c5809d0d551b461ed847506961fec9b687b31cae32844c58a5883b307643f743db88ea1ffc2a996850c020f6c30c861b0bba1e621edd685069611d43ff85530da21e64adc83db0d7e262c3d98e568f331584b42997101fe05fc04c874b0b2259ac2a486ab21d60d543b2815101a23c32368d6850ff60d2ccb880ff0c02229c30b85dd0da20f6c35f84ad152e262c72746d1ad0a180430b85dd2dea1b44713955d060a1b4ec7180e68da35a14b3586010c2e17747ee979d0da2128c26c46d18132216403e91a10f1e469a23ad68502fe019c5a384750d2f13dc3e28b4488eb05fc3fd936d08e91286b42817f01321d2c5a38f110aea28ec07f810332e2328223acac908ea2d221e6d5b92d090d2eb4283cd2b720d2a23ac641167d0d2e369834a879b5a1416a817f013203dc34b834b0db21d3c922434bad0a0b540bf809906961a5c07b86d90da249121a5d6850bba02643a587ff0aa61fec9b6817f168e033c1af834b0c0265c4bfc861686973c7c650817f168e5a14209890e85c7018cc35417f88ea05fc17195b90b125b9c47c834b0d560f341b784a12f3a43ac3b287ee89431a7c35043cd85c65b9c47c84750b1256e40bf86d90da24afc3cc869f25890d2e1b6811b02c90b8e0bf83db03b359fcaeb417f83b20b8c0bf834b11f20f9c25196751af905feb73817e86970b8c0ec84a113ce35f20bfc47501321d2ca8085df02fe35f472b8e4d32ee0efc1e68a8682ff11d4a8085df01321d2cb3a836f079a101c15c8c4f1b6236940bf8da685c7076423a82d505c623e41a595b90b12301436c92bf0f0a1e743cc90eb25424b141b685678cee635434e434b83b20b8c47c847501321d2c1a584a1189e36ac6d489b90b161aac30d836d1b4e12dc26a84071b62021c6d2829712c9128655c9976869702643a589d901fa1aac2468daa85c711d404c874b2dce128caf896e31b561aac1718da883b311d404c874b02d208c40ec82b70ace0b5441688f92dce13dcaf899712dc6) (q (ReplayFast.packedGroup 6 0x41a40448297044601843f780b90fc220c413b8c168b4f1b6487444cb8036019c0c082b9056e36d4265807d181601842c0c1bb20d1132e01f8097194a02144d7423b985e215c5e483bb0b9206ec085c0cf03ae132c048401b8036344c15c801b185e0b6465c83b5171e075c0c08223056e0a5c044810b007e0f14c658097194e3f3c8f8885d1a120db4585410b83020ae400d8c2f05b232e41da8b8f03ae088c14b88570b96209c41882771455006e0c082b9056e071403e801b17321f3c69b80890216025c4368c3e821734dc5cc82b900fa0adcb7196f532e25b9c08583e71cea34e42d184ad2cea65fc21a8d0301aa464a00dc181038a0ae415b801b2be25b8cb7a99712dce042c1f38e75100a020c2d184ad2cea65fc0f1823b086a302c6da8e9d1e423c9c72d816907760f5c3a98aae847701f4857907521ba3a8c0bb81ef0475006e15c8181038a01f415b8097003632945af80890fde461c390918d0dca32aa00dc2b90302071403e8297010a169c2fd87ef003628b42c481ad0c362c4439087290446305c3728581246a114491b45a7981636d4030886c80370a5c15c8181003617dc04287ef086a28b40d68b110446305c2c0c2770dca20e444b84b08037303c7978db91e4606b400d41c58bc207142c04181856e26fc0c08bc3007e178462f80971c22021c4d785a7053926be0d89084830305d40c089b900cd060615b82b91ade01840ba89bf19da0a5c4d781ad18be57c4b7183e71bd2384cb3a85d51bba075c06a8347030126e60dd89af85720adc1c0807d20d1104e15c82b708260adc4cc87b31799104e20989af0f6635e24d7c80d0fce20243f4818f052e0184b8081c10161266615b80cb053a572c06683e1130e0f8cb20834531a109ee0e2827a932f0adc04b49918afa29324c2ccbf197903661f480d88ed319fcca142758be61b943b4827492f75544adb802692cb18ccb93487d877e0ef4588430791d256dca464099882e0264183887c92c70f0cac8494f835a247a3a3c74726e203824a3cc130d263562427d2bf109e495a499c3c72df924ae49592af25761124954492b9256114422b92a292574ab422592a6923f018c04384bf01661f843f1936d0fd23864b9248f991f22de2451c1ad11451bf60df86fc921f1bf40db8b80921b2fcc0db8b8491eb23d434988ff835a23e60db8b9491eb1a4c61d81bf16f123ce0d681b71a0222d2467c9df2a0116b62d688fe918f06dc0d687c1055a2e5245ec2a5162122e664781bf1705229e349868d188d228e0df8c909143228435f82a319d1228635f8d208e3f37e414f8d1c88bf39fc177409988be0262348c6910131115e22b80988993132404c457b8af60262268c4d10131115622a80988ae715cc04c45718ae20262228c4510131113e2278098889b113404c444b88960262224c4490131111e223809888b3116404c46938d26026205bc5fb016d17b69f885ec8a3b0da428e46f38e3e1bca0a0c14121cd20de077883680270f2c009489b844a39922bbc577156109ae4cb826a866317fc1984889aaea2ed243fc137188521661b58b6a9093253c53c4843826e5b022a7c1591421071613281c4818f153c063410987260422133c3d704cd073e1eb81ce80ff0fa403f482d80b6360a410c7bf0f923ce21b0c7bf06af1f247a7434d86c20d5c1a68cfc8b4365540a144b580222822258c4b50b4212c23fbd49309be296a2bec57d01311fae04c85612aea00c4245842f0ca2233a3e0cbf7035a325237ecc8d035a2fba01ec03d0df91eb6033858b28251bfe11283c307ca0ea22e8c7050b4b45b437f916a8adf15bc5458c388adf02140438cee898717fc71343078ba2169214ec0670f820a7426a891f0f761f0214ec7c10f760a743e087ad060e00fc2618ad10fd612b40978769020e1dcc93744c3853a1f043d6830700ce4d9401f85e1068221fc04b8951095a04bc8f58769020e2b34561894715890a7601f83c5053a2544b1f8e5d15a10a763e087ad00ce4d9401f85e1053a2b445668ac3068221fc562856f09590a763e087ad060e019c01f85e10132130c5ac834110fe025c256812f0ee60a723e0c7c116ba1fbe26180988f832ddc575806726ca2c04acc87ad00be572c06683c5054a1f0459298cb2c0e075c35b90f509aa2dd23e0d5cb01e22d94033803f15aa1eb42f087c516ea0d0443f89510a6612b23d6c27b118e1eec13dc27b0f332a4c5ae427b807e1e6413d8ad08f33019c9b2803f0bc20d0443f8951095a1e645988af1160a088c14d945f135d1e7653a80988f33019c9b283c51316632c01f834112a2025c3cc8b0115d62c940eb90868f3300fc743827b8132019c9b2959900be572c0b684c3010e1e6457e8b2d15ce1a7c15286931f52447484b80b5057a002c3f2827b10463854590479980ce00fc1a084d5012e424a3a4ce210e910e064448e211add0b661c087d506de0f2416c43818faa0dbc3ce97a3070209941b787990be91e76086965f149d1e66086965f0f661d0226ec687009e17fc9ee40e381c613723a4c7491b7d1d2e01395810e651cbe45e89628d7f0aac35f47198da233641538d188da30a941558d968d7f0ab414f8dfc8d571e0c875413d82ce295c033413b827a04ec3d6469782c21f020a0d1650282433a346c68d01311a061bd896b06f10526b3493f2827b) (ReplayFast.packedGroup 6 0x2140c68a4f132e47c20c6c9bf057205a41118c53010a0adc032817505aa087c0e880192de61b646b1833282d30adc15c806502ea0b54187801902d20a4c10f836d03a2025c0f88b0a82d30c3c0e8801900ca05d416a801b05720adc0b4821d031a087e70481e32b66168c0f89376831b0ae400d89bf00ca05d400c81d1031a0c3c15b82d5043e0804023820332824ea45b489dd0e4e659c87d421f847e1d3c10f423f98b6293c20c421f8772087c56d827517d5087e1eb8aae843b26fc0c683b90f420a5c2f396f32a1a4f4c066805f043a0d744e782e52c72316a10ec2d51ac5063616a8b870bce0f14b79818d0db2358c7ff4169861e0adc01f8805043a05a41698f88843b0064b73830f00ca05d41dc87a1137e0ae410e8c5b05d20f5c4f9421d807e0c3c0e8806502ea0ee43d089bf056e0a5c10f82d317d60d1cae2881f0439087e4df8d5b02ea01941dc87a1052e0744030823f0bb620ac411830f05ae1a4c10f4333812e482a0e8c1d1061f164c03242e98c52280a149c2b7061d06063f78a2c8033006c0c085e72a1a0ae40c0817500360194066801915ca2bec0eb89bf07724f4c02f85cb10561d3c1494019857206041e2817505aa006c2f3818d007e26fc15b8e7905d20ddc00c808503620bae04b908485d343c43ef8085012e42320c0c0650b2606040e8c17500ca075c15c86e6830306040ba82d500360ae40e898d321a509d603085cb2ece5c020e8c18102ea0b54032801b05721c9c86998a52b66567c4608b9d216d06062cf806482eb05d40c0810d03a22dcc0ba8181021a074401f821396e206c451a41d18f6601920bac175003654cc0c0417580ca26fc15c829702ea04345de8cc72e02088c3fd88310b3631ca0bac2b9137e0adc14b81751832331c55496e7095a31cc0e8830f1a19074611181ef04ea2a3a0c0c19b00c905d6b3a83e70e820f8c1ef406580360ae4032817518ee0434a99818082eb0ae400d806518aa2f944df82d503ae0ed408585cb1056211c0ba81812de654843528d632c41060615b82b90036019437d80c9061e07420bac2b9003631541da8be503ae26fc15b80650216172c4179361104e4db437d80c902ea30b4ca585972ee229f4b0a82eb20d105d65f282b918aa075c16a89668217017c03093d31859019662a8be5137e0a5c5b78065007e29f404281b1021a31dc0eb83b5307202c4bbe85ca80cb2dbc6168e1d00c217241dd810a803705d44df806500360ae40c0810d05b2019c70e81bb1622222c5aa41c58b9227920c0c17500360ae40c089bf052e1b9cc17888b0e9e2a3a0c0c17505720adc2fa8c5482eb05d400d82b900ca01f405ace21016905d600d82b900ca01f4710818132e21804b7a83e702de0adc394972f0b460164109907b038a41ac0ba820d2da241b20e2d53703c6071417690708427060415b801b0572019403e8e2105d21604109806685d32c445cd8b9111162e92109c3e72cea5b8c36c96f5056e168cc4296e307ce59d407d96e70e52084c0b38f7101cd084eb7183e72cea1ca430082b900fa5e1407091cf0f36477a0e2d07305d21ca483d82130896071483642e9a0e641dc236907d0e4a41ec01382132aa241b20c0c1810572006c0328e2100fa0adc04b856f20c50716aa8907483030ae400d80651c4201f426481810e5241da0c0c2b900360194710807d0d2641ea0bad071043241ea05ac4c920ed019605a81c5137e006c15c829700ca12fc0c085fb145901961e2806500ce56440e289bf00ca019cb7982e880cb02d40e2810d137e006c15b8297026e01940428175044f00fc05880b900be12dccbe996514725c820bac9bf05721f843f1936d10525cdc501895b057d019609b80b5038a04344df803f02ea0ae414b8eb7003201944e18e6f13ca089c64183b503de0cca0e2c03f056e071413bc9270f6607020e2c2b92b320adc01f946f210a02d601f82b7016a07144df85cf161a06c463041c5878a071413b80672de602d4ac882e985720b6400d82970df603246b1982f188909de0e280b5007e06c455041c5816a071403381b1007e32dc11dc7b3196902d601f801b057202d411d827700ce06c461b893905d109de15c81c5182224e45d5423b807e0adc4df8c390362173c03340b5816a26fc2e78067036208ea125c693013108ee15b803f18da1ecc63540b5807e0adc04b83c500360ae405a80672de6071416c959101121bec064888b18b6306c66381ef0ea6422410196692139060601f81750df6060205ac03f02ea006c15c86fb036202d40c0ceb70032222c06440b5811200fc00d84bf05720a5cacc805f016a1f843f1888f10525db462c895b199d006e15c82b7052e060400d80670996022411d803f012e092c0d88ca718a230fcacc82231956017cc1b82770dca20cc84d88290de6503c47d943d0f2e422410685ca8497132c15b823b007e025c0c08089210908ee00d8067057201f411d8b990f9e160211dc2b90302006c26580670476092c5af85fb0fde2232125c01b00ce08ec12584cb056e025c15c807d0eba0602125c1bb03622e0211dc01b04763054033423b8572060400d8067047665c407f84cb00fa022414b90691072092c40087ff0fce154c05c84b70c361584c0a424b857236f443e8b110036019cbf88921129235fcadc824a9073132c15c818100fa)))) (q (q (ReplayFast.packedGroup 6 0x5c6a193c6f7095a062453c808d148e02bc05480a3052e0aa41568d1b172a33542f9822501d20f1c0ee807304b6346435985d9097a118c192c883111e10d42574323861e1edcaf88325055a2e5467f837311421bdc25687b714f2023452380a906450c96450830f0dee12b43db95f114f2023452380a913962fdc1b98323846a0b942c5863b02cd0c7615782ab037e2e8a187c8c7061e0abc0df8b88861f231c3e082fd855a30ea174c4171d950b9617282af05563542172cee1055a347216bc47f08d10b4ea488dd50bfe0c74c8042c5858a525433b878522450b163c791208573529c09e4293929a14c213dc5ff1ead09d604b8095008a65c2139c005085d08fe348916c844f0d9c34f86932259087e3cd931a83db06ac0f6421d99121ed464341ff877a075c1ad80d30ea6582c25d41d187f650b20b4c91102d24c34296931282d3149c49741078ae62422055c7b315d1029605280ab227211c489f40ab88de11cc8ac40a5a0fa41dc23690728123088c5a5964f1121019636c92448037006c00c84d50bbe024430c80a503620194043808500320adc2ff8e23082612b2048c0650122006c00c84f7056e2542032c01b003222940a680a50122019400d801909ee0ae415b84ad015606c40d6816913161822055c01b095a0534052809100ca006426a84f705720adc0e8810707c605a416483c106d2170c0ff821f0156054442d83ad05fa145442541ff829a0ae415b851d32820adc28e898903fe10541b483c107c6006400d82b9059213542ef85c3093a0b2436494cb2e9d05a65918b03155a05a4577410783a2029400d84ad029a024400c84f705720adc0979733020e2bb45978b0502d22bc20e8c01b095a0294081801909ee0adcb99801b029a024400c84d509ee0ae415b8151012e5c820a8c65d3282260a0a6c0a50122006c00c84d509ee0a74ae581b1019a265c452861b095a1584081814d26f2479c405812f0aa60f8cc6c8150829b006c00c88a5095a0294048829d036213dc15b80851332249a052c0a50036006427b82b703821ecc052801b003213dc15b8926814b006c00c80a5114a12b4048829d00ca13dc15c82b7052e074410e87b30299087662c8c6d18f2262c6448767020a20d20e8c21d1891029600d801903a2006c00c84f7056e024415c80a4843f04bc32e947714a5029614b814d044e398410f80a50439087e3d98b8c814b06ecbb5409180ca006c00c84d509ee177c15c82b7052e540430d8dad095a025c2c580ab014a024413b814d0f66312c65b8c790fde0dbccae8d751d55024600c801b09ee0adc04883271495024615b801b003213dc26a85df2a020ae46d680ab014a025c25685cf00ca0a5c04881ad210902aea9b95152962212a048c09113161dcc69e89b481232c445dd8bd7138a058a032c01b0032135427b82b9056e0b54c698091043e01942e7861b014a025c149858b0db202ac0d68b110e9e075c91887ef173502ae3a7920480cb087c00d82b90032135416a98d309ee0adc0328345114a186c25680a505261584055829d2b9606c40819379019a5c22055c01b0032177c26a80650c3216e415b82b909ee087c16a98d3114a02941498097095a36b430d803b06ee0ff404885910156125c24e8427328201dc00b8055047e4fd40968323064a26d46318e010fde108211fc29305aa392445640ab8572006c00c84d505aa634c03288a50c360244392823f004e536ca668495015508fe16a843d27ea2da4ca084b501571d3c05540658036006427b82b7012e0adc15c801b003213dc10f827b052608fc256809109aa37b403282c504e62b64677835f05a509ce0b483dd04ea0a74ae581b104e509d613a8b9b05a71fbc91242c58bee33446698ad707ba0f8c08196411a9a2c42032c091056e0ae400c821f04f608fc25681d70f6635ec03283e32c822c442ed8a3f16010a4e042856f010e075c6b8427b8036006426a82b905aa634c13d40a5812e029213dc01b0032135427b8997014909d61af835d15b22b5c0b48aa6847f006c4528018843f024400d82b90032135416a98d309ee0adc04b80a5043e089e3d98c58843f075c10ec7b31895029687a90d3014a421a048c01b0572006426a82d531a613dc048821d18ae38ac869421d856e006c00c84f70382025c04882b909aa0b54c698297114a47c4256821d03ae33e42f58d68843b35e46eb8dc50ec65f7a048c0910036006427b82b9056e0a5c37d88a5095a07040a681ad1bda087c13d821d1621087e6f88bcd27662c5210ecded043a09ec61a421d9bda1d8c13d88eb183905366358c57199e271465a409180360ae400c84d505aa634c27b82b7012206c462b8097038238ac843409180360ae400c84d505aa634c27b82b70122315c7158097038247c2048c2d5029a006c15c801909ee0adc0e0809103a32294256409182064de4404880b0fd2154c0488ba5031b15d4c0a414d826e006c00c84f7056e0a5c45281c1095a4de440687e7044d0246067809119ca0d6c0a64175986a26846eb41698bb606b4c4489b680cb01941ad834715e101962fb808507ba019457881b1020635343ee95cd162101961638af880330ae414b89bf02ea0b5400c81d1061e05a411180652dce0a4c1748c5b058a07bc4298825136501964df8169044607440ba82d500ca0ae415b821f18a6) (ReplayFast.packedGroup 6 0x1cc03f820b043602bc14b8327044208bc0884327878a5bcc1f29849275a05746b186d922ba548426b421b8442007452782a50dd5082e03f820b0b0e043410d420b80fe01cc193836d04150c9e14b840700e50356639874f057d01fe0398297080e162406580d500e6162c1b7836d095a3dc487586d900fe43a2065c0cb0959035605780a9014601cc2c4858b003a0a5c06a8347064e0d7426a83b520c662e44f5842b079b41d42259072876b1304571897f27ea423c225909086bb63c4849873529761d2a1a3c34731e2424c04b80532bfa5baa1a3c40706de056c2c484d52d4265542568f71067601f483390750a5a420a19dd97707860e5c5354327a12e41ec193915681ab02bc05480a300e616242c5801d052e1a7c199907b22ae101c1a2836d02ba0dbc85a80d50e26123c8b540d59976272c06a8c268667229c349868d035a2e8a193c4d512fd0c268a2844722a50b5e02b82d6846b4544223915c8437358c2d3420f8062122ca2940d9a1b6438c22590dc80e71f5406c83f7015200742c58589049a12b41798073041e06b45fd87b31169083e5bf823518dd01ce06c8073003a0fdc12681330b160bcc47a8589095a083c10d8c4d12025bdc3b198e327ae52548b8421b803a0fdc09980a3052e06b42998b9517c20a941b58b110f3e1a52107c01d07ee093409980a3043606b410782a51729086e00e83f7049a240410ac7b3192d083e0d6853316222f841e38858826763840d680db972a0a7c5df40d9852e0364099858b0b120c2410790e9042a436406d98dd0f021e5487590e303be0bba06dcf8321d23e0406d886304360a9c672874d19b908562c482148437348c3d98d24841f04cc2c48309041e436410ac36b01b5083e10d820f042a438c86a94bd21a50c26099858b01b20c9487442f78f7e339a099c0d9021a43a409982ab19261d3c18440d981b21f52101d4f7004d03662c484ad0b16007414b80d931ba036c36c82c906d65fbcc719495064e532c9ee815921d6080c17b948d084210d494c8789255d080e164957f14a607aec5c98fc81b3162c36c824d0b12162c00e80d931c652540f5836b29960f1c1648777292a0a5c21e80970666009cc7e8a910c22183c571987b30860814010833f0676015c1cd873c83d7638c14b820331f61924875856f012e07aa06cc5890b160a5cc7180d902b605640848e6d01b503662c480db01b2662c31c43338bbe0a5c0ca84d50d9a53d49ab86f8864f637406d94cb0c710c9607082ab13dd0c8e21a82e885e7228c48642e9917206dc174422b8fde10d495540778456089403b42e9835a2fc2150c2e91da5057e15082ab0f9233e2011c71f05420aac678401d85e60c940af80232be218045a7801d0b125e141f3832285e7008c300815f2d6e57c45a7801d05e616ac33184ad0646128c03e8326864b008c0af8297080e0c94af88b4f003a0c8a193c57106390c962c493ca86470a5c3b98323014602a415890830b2a427c02984d50b4601e2191c773130e43ac1508478863b43840e4c0a920f106862ee84df2bee0f342e2419587aa22820afc3d1003a057c0c4c195031235dc1528cf683130a6c14f8ce282bf0f9c14b8f6a8227261c875829f0dc5008e00e80230442357a011c01d00460a6c0884023803a08bc69d401d803a008c3db40fd8ece1d8c76140e981d20aac15682a51b3d03a607482a9055e3352074c8af1a41008e1f695a12be20074011807301b5008e01195fd01d1008e1f695a1052e12b49d681890c022d3c00e8e750d3e008c11287f307865e1449584a1172e00c421384891425008e34f811300460aa44e58d47174603f421a85711aa2162c95640238d3e338c66d868d0045044e15682a51b861a4c011c435255d00761f68297003a008caf895a10226101c2518f71095a43ac37182a50e0d044e01183ed2b4257c400e80db895a1dcc875847905561b8a03fc7670ec614dc76240238dee007410587d52c2a044c01186f7003a043414b822106da01fc94789bb01b639f49ed8d63109d008e0119615011a023c08986f7003a0fb42c68e750c76057c1b684ad02660aac306843521b9008e00e86f70415007605480af0dee008c00e84ad01960724191401d804602bc05481a10dee12b4065801d0a561dcc18e807d039308843ea41a1804602a414b81c907da0684046808f0dee08849d6836d00fe54c473f947b02be18ec6c38d6321010c8e089801d0a561dcc03e831d89ae47620e4c7d500471bdc05483ed052e2d3caf8818901d2089425185ed00461dcc0e482b188f206fc1cc41c9a10600c48b4915308924512011c0e909460fb430081a5031257c45a786f70152162c0ad81c90ee600bc1fb8479056244d487f821500450ac636c877308f227bc8bc40e9abe203a400e807301d2177c14b860107da25e2074cb4f00fa18041f681a50dee291caf880a9039212b40748233a0f214949fa907483930a5c0ad840720e21dcc25683f11d06420a074cb4f00fa148caf880a90ee6420a011c2d500460fb4132816f0df60a5c118822512aa5bdc1e381dd056208cc166883f0d3219c440993c103921a1487f407380e6093418e4073849a228405780a901460a5c18787b7148e29e437b808d031212b419183271a422fdc76b82a50be6367c11280e9078e0774039825b1a4e1acc2ec8463064a)) (q (ReplayFast.packedGroup 6 0xdd2136cf93089a113c223912b225a449448294a484cb515c86c41df89aa044c14b8aa332e619d434e837903bd086e08984ce83d70bf415782ab188d055e14b9905026b028c0579092822701fc03b824d00e6007414b8113026a028c05498bd0392418cc5c8157076241ccaae845720f5055e05480a320c60c3c26a829707aa533c216825d0c421944626973b042223fa09ac113026a055a0e5d07908b241ea0abc29731e104d600e807300fe01dc126811303d60d2c14b81570df6135410d871d0e4604d404f826d06e6025cc2882650396452489d910922ca458c021847311be1b443ab8e94839701cc089837330a2436c224914d229e441446686470d46072c33688d911c21f5c33587372f86454a136c2970a425574147909b211e4224099c26d026504d614b83b10a425574147813520c5086e0f5841d063a086c04b8135068d086e29084d504360a5c1e783b4843712dc0419581060a1a0c172835d0f5e086c155991704210d768b882f988ae4512172d14108ae45b210dcd251a820ebc5d34157803a01cc03f8077049a044c0f5834b043603a4039829715061a6c33c81570639086e10d81eb052e0d74a1898b9063a03a40ca822505ca0a5c1eb913d09de13b485a916f01f60be49ce43d788ae436a1aed935068f423c22b909683d70f541eb84d503d631341a3835c83d70f541eb84d5052e09740f594ce87af0a5c07484d9091209721eac2972a6e23bcc26961109aa55040ca43b5852e63740748c4d051e13541a387cf19ad0d2e1da811300e60d2c1b943cf922608942294373852e64d41d8809f21221124847434b876a12dc03f8077049a01cc00e82970a420d2c0ca813509aa0f3c26f99551f5e0dca1e7c07f00ee01cc1da834b032a135400e81350a42177425b824d0a32145c17c8f9b06e50d2e2908297126e2ccc14785ff0d7a287c39d834a876b01fc2ee82970226237400e83b50a425604024809727ea024c9fc85ff09be01642e2839b05190ed604184b7022601fc03b824d00e6007419384d506e60aac1d8898d0f66645a1d8d07320ea112483c437386e639541d78d410f7234fa1d7c3b100c6257a1b9cd1b172a30ec6918d0b1a320efc25c435d989a0d7468d8b951a163464c9584b886bb0a9c1e78cfb16f60ebc6158cd8868f0aac15286d11b32247c58843278d3e0362089c077049a0074089897f02260074c5c8077003a01fc126832709aa0c3c25b81130106017c1a3835d055e28742f7435d9cc6348a1a3c2ab055a325449d8ef0864f044c0398bc102260074039944f0092025c14b8077049a51f411284a1008a1a7c1b986cd123104ce01184171bea0aac67641138226028c03f8077049a01cc00e829702662b8c10d84d53209086e1ae82af0556086a099c13501460a5c49b8327068e04cc1aec35d010e0bf617e8c9486bb346c1568ed6868f0a5cc824327852e04d449b80a701460abc155821b02663e7cc738fa10942451c224913900621fac328842d090609ec2568435046735243dc8d4a8437351c0438c468267135403e813303eb43840abd0dd0892436a09ac56f05562042089c113210904ce112848b172e2b8c1c592c0822701cc84a807f00ee093400e8297015e0c3c1fb909309aa04cc03e8ae3126e089484892c108920e2c5cb908e80ef01fc039801d052e044c05180a9015e055c03b813520c6059c84981f506de086c193869e8437086c84b8ae309aa0cca09ac07f00ee01ccbc3801d0126016404b83e5289e62e4a188157022602a414b8e91063a63c41ae816120ea135409a84490d8a41ca03bc157022602a403f829700e6007403b8347289e101c1b79431317203ecadc8773095a08cc841435d8d3e0ccc83d434780ee055c08980af0152028c03f829700e60074831909303ea086c203869f06de0c9e26a8723067601f210dd09708a2115c1999091211e53a4a5d872c80ef055c14b8011000a01dc10d962d01f5086e0ab8113015e02a4051807f00e63dd4831909303ea3ddc571847f04f6082e2b884ac80ef055c08980a900fe0a5c039801d008e0114024816506de636c03b831d20da419c83a85270416558c835820932c23dc44a29082841741d4228907a80ef0124023800528fa2b8c1e1809709e601dcb1f93b9285e07a49cf84a082af173c03f411380fe082c8758157052e01cc00e840706de025c0fb821b2b72044c256421b8db21dfc874420b82ae01fc14b9681080e0dbc3b98a812b720bbca3d835c82af0a5c203820b052e01fc1f293ad00e60d1c1e1822532ee18fc19385ff1462086c36c815702c226541aec649045f03848744157878608941f28a3102ae636c2ac92c12cc2219c00186fe84370d1c1e18225052e01fc1f293ad32ee0c9c518820b00e652441ae821b045d0d7611281612a2e5004c26820f04b10d1e14b807f07ca4eb4039834702c20d7427a83b516d25044adc8297275a2da4c3690eb095a1b8c724927a876b1774ae4435d852e0f949d686d9043643a21a3c29707ca4eb410d85a7045f055c14b807f07ca4eb4039822f064e3f54540947b21d10c9e256877321d603f415686e2845f0f94b1f95b9071e12b43b985ed0079086e039878f21c1082e14b83e5275a5bcc1a086d921d20384156831680ff1edc14b87d52d0e1bec06487d500fe0a942c9407f84422212039c07f0f6e) (q (ReplayFast.packedGroup 6 0xcc5c93a504b20bb459e418d80ce4d940c695fd167506360c0809712a22aec37a8181240632bc3d9826a83032cec045cb7703322c5c0c08b0116e2019c1328b7509aa006c0458b3126d22c9457598d305320632045cb71053a2afc2ed8199162e2d741538ad5011606045808223077626dc0d6829b039e1fea0ccc18116022d745b8829d157e019c5bb85db054e2b542fd82af136e06b40438b750ff6135415b936d033227849b48b2515d6634c152818c830306041538ad48303060415982cd0786089412d81d51082017c5b8829d157e2ddc1df8b5d0bf606b404394970ff61ffc3f9936d108e0d140cc838313c2224c13c82e1164906060c08b5d054e2b542fd8b17059a019c5b88b7707860a7455f81ad2ee220243f4949700be097c11482a309aa65cc5a8852e83032d741538ad50bf62c5c5b8829d157e0a5c0d6818085471bd45ba8b1716ba022c0c78a89012e0a8c90f42cd80ce1b345ba8265854e2dc414e8abf15aa06b437d8b5d055e021c58095fd04c90abe5b8829d157e06b4263808700c20aa44a98b76854f2dc403384f709f509e65bb88930e9e2c92132c0970dea2a2490142578892445210dc38b298907ae37d80c917ca12342f1418d83ae43ba0bcc69907e5057e6b98cc8824711d4033410f920e0c6c4b489f481b700fc28f406d81b638ec1528da30f6601b206dc06d054e0aac3dc8ce680db01b415382ab05ed01b669182a51b41019671d82ab054a01946d187b31b41019671d82ab021e036c2758023022601d400e816f052e22ec091826500da2fe443180f717a215dc3a984eb00c9048e0af8e3b0556036c011811302de01d414b8179024600544318e4706b60edc4c8412382f2043c01188bb1c760aac089816f00ea0a5c0c6806d1db2218c09183d31c8d06360bc8e3b055a0aac7774179804605bc03a829702f2036c089815f1c760aac13c96b90ffe154c068857f0b31057e00e815f15be2bac3dc8ae882bf043c011801d0436019c26a8075052e0aac1528af30d9a25545068848821f00740878ae505562cd2087c113021a043c06d84eb0046007403a88fd02be1edc1688ba106f635b20afc10d05561edc64982d104ae2f6cb35895d0959036e089801d1c760aac06d810d166a23f41bd90d881b738ec15580db1346036c71d82ab003a1874011815f044a180471d8075052e160c0c681270cb1063615584ad052e01d4011818d044a160c00e82ae831b05bc0bcc86307a201b61f583930f4a01b20afc0db1c760a9415587b31b45036e71d82a50556368471d82ad0556008c089807507d600740b78297044a3bbc06d8ed9167222ec5fc8e4706b60f4c067812302be12440bc8ecf00be135429a849a82bf22ec5fc8e471672033c3ff855303b20552091c6b30d9a3b3c24895b505c5036e43183c7059a01b62e680148047057c03a8d331abe01d430083eb26e6357cc6e80231a4601d449680db0226020c0368d1900c65efc40087e7016612fc68d406d9abe01d4c6e892d01b6008c69183bf0c020fac03681a48047357c03a98dd125a036c00e81eb0c02044c1f5829f1bfe008c6fa80632f7e20043ff87e70aa6048c25684c90166020c0d480ff03190b962b981cd886a4522091c2db010602cc25f8df68047357c03a98dd125a036c0ca829f1bfe0efc00e81eb0226135409184ad06ce52444c88022824763740ca86cd1abe135403a892d01b60a7c6ff83bf003a07ac300811307d601b40d481cd0046285c09141cd877e15a44ae84f9068a601c6ec41239abe180403a83eb31ba24b406d801d03d6065414f8dff077e01b40d482970d9a005426a98851bee15d45d48dd91c52234c024811d886a1fbc8a3406db1ba06543668d5f09aa00740f5811300ea03fc091811d0ce6008c50b883d0fda014c0364113803a01d41728d5f31ba24b40e680db0376044a172c01d00ea0b94087840905a21eda172c01d0c020b940338fe504350b960e181bb05ca2fec0dd81c312390b960e1807507d659ac256801d052e248c2b2838f0bda0abe1bd887f224e10d4136c9f91db109965ca82ad17ed086e10d82ab055a2cda10dcb1315cd07aec6f811395be0a7c5834075843601d40f5811306f1083e6c2993c83d7099486c407582260de403a41578e5a04ce7108cd681d3105c86d4079aaba1c74147407584da044c03a80670436436405181570362423409980e9032a01e40f541338436044c03a806721b2028c8468157038602a47ca826d096e0a5c54882af0c0204ccc6e946d0e3201f4c4f83ed005a178489281a5027a5be420b8f151c5e0c7c23083251b36379c771413384da0abc300821b022601d486c815701464234029829700f259ccb9785a3012a440c1c5839728a601245cb9127224a112c896871d0e4629ac89895db026501e6300805300ce43640dd81c307da22ec4ce8079041e2fbc78a800b224a04f420b858517e50abe136821b022601d403390d9014642340d8815703860a5c626809728ae30ec63d944f044a28dc1e58047218a6444881872314d60c4cb7b82ef226909b626b80758436044c03a810f1b3a04345554265815e44a203ac07507a1077ea2b80d882af02a4838407580ea13542ef821b02260de4b18831480eb0a5c10d84d50226077c1b8991500ea1b34506801502ae0abc1328601225209b489342af8092) (ReplayFast.packedGroup 6 0xf049b483e3059213f4a4f80552e7902e604786e9019a0f24aca805f2bb6004c5f18067036226140e18c3b191a15fc264824a811f023c05c82d90442093205cc08f021a004c5638067036202e49b480da81732b1c0a687b6811f0434009953326ca2b1c047814d03a9023e08680132a661edc56393690df603243d98212811b2b9458f81d715f50206a9b959b03ca078c55985f8802700fc3ea83f90026135401f83d08027125c2ce801312460204047808d007e01d401f84cf25110236047808100261ba40768923079256542f08067007e05b4189808d042e5ce403d89f5029650d402b839b0a85023e00989230929020600986e901da037449183c92b2a180401f80b9021e0aec03481310d02180400983c92b2a1ba406e803f01da248c05c810f05761cfcbeb824f0626576c0408307326610c40748d1d1aaa1ee46a9408180260f24033803f011e5654374892301ba03b41a883790102043c07782bb06264362077c013011e248c01f837900ce0d440af80ef042d0206009808f124600fc1bc806706a21ba407680dd0c0202e40af82170636020418986df253d057e0478013124600fc1bc806706a21ba41e495950bc205b4005943514f20e6c0af8e3d1336015cc6e854302964a220afc013011e248c01f837900ce0d441e4959513ea03be18980b180ea4a22047c03f02bd004e0778067002602c404740b9807e29ea058c601007e019402f80b907d650d40d2870d010603fc2b080b10fca154c254815281730dc486c834d069d023e033803f11fa03bc86c803f06f50236c6e946d14f1004e00993bd26c6085c30085e1142a020c07f80cd01de019c01f80650e1a15840a787f50fce02e425b83f880271edc04683cb030a246c2f2988f002603bc26b84532e420ad404a408d807e019c47e80ef08a60aec26b9721011a023c2068d6306f624fa229c03f00ce23f403280ef141504c62f0839b0726242c9ac411f88a64562077c03f062601b4189859d042e04c407785e12e72060c033803f023e0dec2ce8313007e127caab83f882630c4c2ce82170bc21804033803f034e29e450a856526b25cf415d983732620dc4098988f0b0a052a08fc3130b3a085c01f804501de627c259811f09d512ce03384a9807e21fa10bc5e10c0212ca08fc0ef0b3a0c4c01f841b097601c4254811f2cd60dc4b299113050229e208fc9f507d60ca4a1a911305020aea038c5e10c0201c4035847f0a7202fc08f86c1042d12ee01f84af86f60fea254c03f1c76167418985e11d1600fc1bd977e81df16742f083131d16180401f9595277a28541c580bf094a12a430b84af01de12ec15d82c3050a0a04393872909aa10fc03384bf09d613b425e8417099513b60e9977f06e20cb4276907b22e243e48b6823d08e61ebc6df44ed889643cc106910489d70dec89244cb8386346225fc87f00cd12f60e18d1c897700fc25cc37b167621fc88944afab2a0e4c1c586010bc228549de816f12163ad447844a9a80a141c41b414ba226052c88d44a587f2167224fd113028a42a224eca031756075c6394497807e0932189c3130b3911e6892977f225a14841574313893a125c01f824d26ca019c0e1936300d201bc1e585e126b200fc12688bb0aca4d941bc84cf2226093c386849f226a11e431e858529fe4314ab69673224a0c4c881449fad022a04177977e893b00fc71d44978796159401f8074892b00fc1bc42cd859a0a9a248c1bb03862fba247c5df29c911d626884c91a4d11c61c595de88df07644a844238bbe09d402d8053093d00ae015842288c707043e4881088c357f41e842c58aa2226211bc2c5046e470a09ad905026a4462229d14d088e44fa224c3e327b1109e25484a523f10ed67e185130c420ed400793f2884337341bd4419985245d2209d0db08aa438a204d0b5089e42ba1fdd129224a115489643f3913253dcac993aa87e3230c64c43df96221aec5f743138626286a1edce8d17b90f5e8b5914d08a2458a1eac5ff0a42265428443d394c62b8475286b71b190f3e8b1913f08ae45aa1ddd14d22c6112489f4235846a450a17bc601004e1284c8e82f72f0903f607e89da876b188c2128468875f419409c906686eb158c58886b90b610dce87290b7027243321aec0d101a62df21a5cc25019e0d1e73880d117b90c962ad8b1082af055c214865b3202197c59484c922ba456440390f50f52018c16e8bdc82af10a432d8137320255d432f8b2901ee055c834948b21ca43a403187a917b9055e09b88c11652070c2bb84d90036055a18fd0e108a243720abd901282622240ab4315a1c60f5c87042f791de10a4ab6865b31fd071e0e3858902360dac0b241c785ee16a408681c704b24da2187c989088a189a171c5a90b560b8a17ed3fd0da64fca17bc5e107921fe43ea42e3a8b61552168c5530ba50b3606785c8856f10d42b983da855f112c89342a79c8a30b2151c01b080d09e636c88c101ee4922135d247256d09960338ac10452006c27b84d5053a06044a1879904ca0f84256876304d62af456580870c82203c48187b10db665cc57f806115d20a943f78a8c84d71ecc0c042658302019c560822909ee3a1a12cc01b0f6d08a672f8b6e83ab547c4df40898dca0224c5488950f39073e54a87151f21066611283e910c625b2001c2b307ca08941e194212dda))))) (q (q (q (ReplayFast.packedGroup 6 0x99c14e81b1217a040406e936508ea136486f40dd9f06572cacc802d0bc205b415f86d500f6439402b80dd07a50afe34f90e31f0617fc14d82bf0c2a437c29d84550926436a15fcf83275e122c2a0831485371a7c871832721ba122c22790de84f3006c134c03f04cd07560ea90c884cf3a3cad7409984b2572cacc800b0bfe08e414e80cd0bc2006c1e2803f02da1a7c04c81b11f06099c30a8fc10629099e2f0816d0b0a151c2a1832709062d0204cc01b0d3e17fc02f88a7287e3ea425b86170ac216142a1898508fe02647478d26843b041410e840e8473173c12c42238aea4952110c35f06aa3432109c04927f1075eafe8096838f26040e0c1c10f6a249a06ec5ff2b32572c01685e102da171406e80f8838b0f8c1e282590809064e12682f2811333cc30095f11d123b4c0c98edd086a1d9c0e28ee50ee602246fc83ed2f0a39d498783531a3907167728cf32be23a240c98edd0ece15c4769843501121dcc6fc933513d629e20c9ccf30b122eba0c7d7f3292d05ae22c911882c72084634415f882e046e37e890e821b0434adc81d70fa90436086811b02be16242e79501119e0bfc0b282e3038e1db4c6d93f282bf057c26d413186565e0a086d6170faa585c0eb410b9ac604c2059cfa31f3e11647d3409f86de0a8a042c01b148265c2041c01b080902067108db500c2302a00fc16b003e1354040807d0122019c05980830362006cc7e4081803e1354048806702d602cc04095fd010e02140d8818f124e2f147088deb2f4e018c40487e9292e0702040c0b3021a042c086801b003e4da40598087010605ac26a818f02ea01f40b1809f0e5e38843e780811b6a09a4605416389aa01f466b907f2b9e0a3c3d7838f03f2420ca4e9848821b006c00f93690166021c0b584d50122019c0d8818f096e38b44938e6b183e05d406783b700c6371c45982a51a9502ce0b5801f09aa024403381b1031e12dc0c9810d127602cc3f0936d038a08840b1817584721fca0b1c01b003e13540488067036205ac25b810d127602cc3f0936d038a08849b487e30fd201f466b8b0f20d6058ca4b81751d0107161ec9710821b064c0b5801f09aa024403381b1003612dc02f810d0e925b344058553038a084c53741c583625b3440487e907c217f471093690e5e1f3c1d38b11169a36f20c9c16b003e135404880670362063c25b8193127602cc3f087e326da1fa40e2949708ee38da0e2cc65179d064e00d801f0326088c9b483e302d613540488067096e65dc0d887491c420e0439785fd2d9a071414d8809162236f43f48b4c8327007c26a809100ce06c41ec81010326202c2a98212844705ac00f84d50122019c0d884b7044224ec1118be700c63a72111c1b12d9a20343ed89a703625b3440687db10121fa448f8de91d4a1b94bef96b909621e743b08e9f0866217c750422197da3a9c48f8eb082d7007c26a809100ce06c400d818f078a572c1a08407080a033404b834507c642140d8818f124e021404398311bd504361e1818f30923dec38d800282171ecc5254091803e135404885cf02161d2400d840706da04342b3807714de1d94891410d803e173c26a80910036042c203836d00ee1f3c349911c8217006c203836d031e57f404b810b00ee422a06ac7230675024600d801f080e0db42e784d500ee0354048810b831e57f413b40d58036101c1b68077031e0354afe80972115035600d801f080e0db403b85cf09aa024603e906e803f006c25b84d71b12024406a807f0442042c08687cb1406021c0b588ab151a0a9c00f8d6082d7017c03093d3054d043625b84d7012203543d9810b844201fc5ab82bf18aa021c08587fc81ab024426b84b7021a03543f187f1101205ac320822316ad05ae3e58181010e07641af80b302aa017c0b542238c823ab2086c091021a390206ac09109ae12dc06a8b6f16ae0afc043864103b20d7c49d880b00be154c0aa816b819a088c16640d5877205ac1ce83a3074a099c1ee83e101aa1bfc50c416b87721fa400d809109ae12dc0b5827901ab2114048810d07060f840c080d506be127417042678036024425b826704f304346c48279058f164c15286e684f3063cb5a8081063243ba133c3a5074602446c4818f096e1bfc0f881112d6a0a7c2c94223878a5d220b5c6cd07865c5412f9757054d024626b801b031e06c40d682a726ca099c57d844904f2024414d9472812306c426b826716de06b4153936515f60ef404583e1154a021c3d1816b031e2cac13c94730dca088c048831111d509e60d68341054d099e26b81ad054e006c03f96f32a661b646b1912084970b1c1a48266842f01b486b421382020764c6241c5836228b2091d127225a112c89240d7844a264c14540c597c6035a046c7b7011a1f5401f82a7037659ac0a68264811b1f540eb87b70faa12343ea801b021a03140918afb15ca023415290ee8247043406287d5003639e401f82a7031e071416683b7042643bc0f589210ffe211cb2340c58faa00fc15380c5314a048a109c08d093a07143d982df18a9075e0a687b683ab28bc89540c58f6e07542ce815f2cd603120eac7d500364da20afc7d5029b006cb43414b9cea10d497c40c59ac6163c13c8887018a15b2098c09700fe07c4910410f8bba143427f850b321503be2c5991c81db4f6c18740dd82da) (ReplayFast.packedGroup 6 0x6b45fd4375835a0dd224fc1c503f1057e0af82f2893b0d640e284d8892f23d41518332892b10e433886b0891f16ac0fc4209a1f6082488643878ca20e1a246c1c502e64e8a219c4df086511de710816288eb25243a8872e88c315ec179445d84f2141200cd61700310216042801888a7123c00c407180e20062211c42300310bfe17f801885ef0bdc00c43d587aa0062077c0ef0031043e087801885a70b4c00c44498b9e0062221c8cf003111064e980188867545c00c427b84f600620d0c1a1003110c67f08018881b1d1c00c427584ea00621fcc4dd00310fd63d68018853b0a7400c43f1914a00621eec51b00310f662d68018861b0c3400c43d3898600621decaa300310ee67178018874f1b1400c426384c600621d2cc0100310e864018018873b58c400c4387953e00621c1cdad00310e06297801886b3540400c43538dd200621a8c93100310d3e3808018869b13dc00c43499352006219ec85f00310cee4858018866329e400c431b99ae006218cd37100310c4eae58018862365c400c430fb3060062183d6f500310b8eb5b801885c35b8c00c42dfa992006216cd6cf00310b3e5f18018859b565400c42c7ab32006215fd43500310a9eaf88018853753fc00c4293a77a006213fd4910031069e0d3801884f317fc00c42618c1e006212cc5850031095e2c580188497162400c42398bba0062114c6010031088626a8018842b186400c41f98c2e00620f9c613003107c6308801883d7178400c41c58bbe00620cdc61b0031066688d84572229062e33c93e5060a0a3a0a5d14522be11548b84147889e457a07cd5b90031037e872814722c501be00c85af0b6e005430b406983760dd200ac06f073600542028f8300d2020c56085110376037c06ece851749005606e801507a101a600c80690b6e0e6c2c586d90296062cbc280f91f05062e00c858b0db23e0c7da8f9507ea27ba0a5c06f0b6e0e6c201840501065e142888f8306663ea2099c6d903e501a606e8069002b00540f9406981ba01a41cd83d108060bd40f940df8d263ea206ec69f003201bc00083a507361354391872904b6101403e813280d300041cd83a1060601a4288864f080a1f4433d81cf1c7501a61d0800106061e2c037801500320f447c180691f520ccc21f9970802b00643c5806f00020e943d2839b09aa0374cbb826115c6037c00a869931c616149fa806881bf16dc1cd82b52ec63e0c47a8fa881bb006426a806f00fa037406f801b0267058c7108f7281bf006426a806f07361014396813302c503763d397fc8183070c0d8810a80df006403780c107a2135405c8f82818300640378be32bb616441cd8099080901be00c85af26b20e6c2de85cf00de20dc06f8585095a03140608a4301ba02ec20240dd8032173c0628f831f3a070c0d8889c818b031400c40c1803201bc2c284ad073616bc9ac85bd106e037413384d50181042e10a8c98818300640378585095a0e6c2d793590b7a20dc0c58f7f1f06040c0e18267021660dc0609977012e20447bb410b803216bc9ac806f0b0a12b47bf8f830a1a1b0c9fa8f771f3a01a4051852d0a221b5c89140dd820606c47f1406f803216bc0c59359005a173c90c801900de031614e8b3a80df1b642db839b034a3ed42eb81b11f0501a67ce8fa908963e62027c5c50a0615aa01dc03b0031003600c85e107964d6400c804f001a57f406288bb06f601bc0348521021501a61e5822500d20fa413f80c101b901be02780c1003203141e585e1031620742c8406980320314afe837b1176013c0609477079600340b683a1073666840cc833d00d201bc10389f10c623fac96980f98bd23ed206ec73f01b903069b28019018a57f400681f913e20dc4025804f095a22ec0a58066809f00641e585e126b2006400680c501820014027804b110203e42c28508818300640608cc4833308941d480010389030600c800d2bfa03141e5816d0012004427380c101be02fc0cd8198838b25cc1e8419b803217fc34286870abd0666112820707d2236c0cc896107a21b2c15a8014801b006400695fd018a0f4403a82b5097105a610985c4829f584c00c414ba1b243140e187c6822306c4080410b93e212b4097877302d1003600c83cb0bc200349ac4101870e0fc206ed3630031036e54a87551f51003600c800d00de4d8a006c019018a57f41bd800d056a1182006c019079617840c5806902da08941f488db018a0a34145800d067e0ce41d082cf0332249402483312bd503261e08302811f446c12b9116811b2944a59407f88860014a8740198f6e1f5400c848d00fd006600c87b70faa0b1c0f5407f80fe023c22e401980fe1edc3ea801921ad01fe06d87b70faa006404782a7037608a403f86fb011a5b9c1f380c9052602343b9852b02963ab206dc08f054e036c04787d50f6e006415381bb2d0e08a206dc1ad0a3d023e04787d5007e0d640f8809701ba036c08586d92de6040411440db81ba036c3ea410b86b2042c11487b70df61f5408880dd019200fc0f8809700321e8c0d891f5240a066c3d5824b0881042e3ea803f0f6e0064b79810a820304dc0d8822106ee47da06ec1c50fa902ee00d8297007e0964acc95cb00be033411c829d013212b42b982790362040c0a787f50fce42f405d80bf14860a6c23a409984b208e400d803f0132)) (q (ReplayFast.packedGroup 6 0x438a040c50d09fe142c12b8259047212b408e826103b623bc087837b06f21084aed8b6d072201f42768e1f02ee002c13990dd20d210d4040427380ce08260e181bb07be2fe20edc11d002a098428581af8442121c34f82fa821f04741308259095a143427f850b04ae08e403388ef021e15e421b9133035e13b421f817700161ea487890ab224e0b7441d41af90863fa208ec1af04b2095c08e984d06f610dc71d82732efd047612b811d06f2133c11e87ef2251047610481af0a1a142c164811d06060f44a9b83bd0d9a076a08ec259095a0e2c08e825927b61f0cac986ce84131434285825711de08241bd837908422db41e4807d016a058a104c257021e10dc47781af04b20824139d3db046344a4893844f225908260b18e3b099229820edc23932de110410a41af84b212b4472811d823a08f20cec6f528fe1ab2051c0a3223105f64a38103114d053e86d844721b9047e3bd82348187071410a40a3a22a111c88b40258062588c10a400b801645643f780a3004a047c038914d089a458ca558fad1f56030c01894a502fa096412b8493045208f48728265062605260d881bb1705030e00581ae81470094005811f00e2543c01881ae80e3002c012914d22b2113c8b54053802a07c4130956d006a1434245847b1e8213b431283a50186092c2744045844207c4130824b04ae10a421586250c46001c004846909d213b2021c2210496095c26084f8805f08e40fc402b80ce088466f400b804a002c01582210d3e0f5a015c02500160f5c1dd865122c64534a0982ef22ee0cf429284ac805307c413085c50a12245c312842880170094014840922d605240058ac103e20094014916b229a0d6425684350d1a1a4c6a340298d3e002c110872900ce01cc88f400b84e645ac34f827322d600ac288911f0052558c8728261044221cc051800b005a4264a3694530796096c2388225331900ae014827322d64394897813f219a1a7c394800ba23e21cc051800b213100a6139916b2b064394139916b0a2221cc139916b004a45341628dbb0a2200a488f8373294e44348b9813700560824aa498e91d2e45d2015c70921ca0fdc40a80a304624264a3e805328da011403880928053447c1b98dbb294e44348b9870921ca0fdc012914d008644fc85b8029000a0f3c01790fb0412192ca4c8815102e028c118886b102642640ed944f033a168c069828d00560e3c235814f00f90f3e43990e4858b4394ab4851110e509ce012914d1f561a242048273058a1cb4110801b2ada0dcc1e78259095a117621a823c879f07c4130842b0852001c3128623122e0ed623484ec858b09cc38280250d12102409b81f104c23eb48a68fab09b2122c23d84870b8a0e941b990b705260ee43de8435095909ce0128689081204dc0f882611f5a3eac13984d9091611ec24385c5058a0dcc1d2c035018623c4c9742c5a77650da139c0250d1210240a4c2212d661e348ba4025804a106c0a483cf22d61f0c3c191768293655413c8679060a4ff47d58871029207e429d821503a71a7c0a4800f09da088458e8468829307ac0e28ae2817b13240b140419c3e09e41da83a7000e00149f988cb0c4210a428283a4804b009489f916b0ca219e402088ed085901060e286511f5a3eaccaa93fd04f20014217825904f611ec0f940259f561a2489f8fad004a458c22c9159008245d4a7e90b7058a071423d827327ca45dc88681490a4609e430185c503a6153405e90cc858b196c24c842d000e001470f88cb08b909ce0e2847b0589052625695930a524332020c0250f26458a012c2730a8e0094ab683730a4d009613982592ae243ec3228547219a15148bb853b04f23eb43448fab092641f49f28025221a074c02088171026076c16a877d22ea528c0a4427384e6142c2979174876b0ed4a0c452f8f866662139d3f504e610f2296c24b04ae0b649fa82738c4209ca293c06704ae092c52e452183e2098423d850909da14ec277d3f5087a0044c7544d780ce08845604409a27e45ac225914c86c31024858423d86c209b209cd17103b245a40a3813922a6112c8a24147828e454a09cc1390a1614820bbc4d72d4d04e64a091772ae213048758fb91f6e420c87f870b047a149c01a90bb052604e40bb90d1162213bc295c9ed02ad13be01a826103e211ec11085c50a86344427798ef1449149e33785218f1a45e228fd15308a245c228ec45922e10c26184915e8a374cec0a393528a3355c432980268a2b0dec36783788a2708e40e2957489f713ec88d45098472098427f84ec8a0f023caaf86f08a033ca420b8f3e81af4f9406b44fba22e114488e426fa12a09bc8b244f9885210ac3128623001213a427a44f784f208e426f84ec89eb09840f8800708d2237427644ef8b7e16f4280873c89db17140fc801587260052275c93d16c5138e64387b319110a661f1997709c61ecc62c8c6d0532312a271cc6b18ae0a6462444af886e12ba26ecdcf00cd136e271859089af001c74944b981960ac415384b889ab1aa474984850997263c00388f0898705bc14d81a5009227ac1f694df0a8106460c890ca8333066488e44bf8cba1a5a25ec1bb03862efa258c8f9037e12c225dc31f2576149495744b98ec606da259c1ad173d12c60d68c3a89531ca40cd449f84f2127a24ec24b093a066a0dbc901036e) (q (ReplayFast.packedGroup 6 0x3540cd801901ba0fd4aa9877315ee047c18440d5822e035434f4117878610141f18397080e0dbc08b819b02421a7c391825f04b6299c178869682430c4cab184710e46023208bc69f01ba57f41e1840507c656dc0eb8117003e27b44c280e9187e31f4bed8c5e81d303a420b88a8822f075c8c0840701ba0dbc1e18405022e35d42c898ff073a07ac4ac41178ca652c47e38730822763fc1bb40ef8206087205ac047012501ae06e8113016a03bc13c8129024201ac08b81eb00760d441578292822f044c077854701ba02d4094812100d60d84093824b2ae2045c09983ad033d04ce25882c4822f151c094812100d60d84093824b2ae2045c0ac8127049655c42688147075a34440ab80c70036071409984811efa150a0acd57100ce2b040a380c70036587ca5d98b92301051ea2b948d06523bb2035d56d0a9e21e401a886100d6081a08bd15721ea378410c8329046103be06e859101de037408980b502b2056c17b84ad022e0a9c065957105f60eb436c98f1028e4d7c24b977f01c245ba17dc117054e032c3b4957105f612e4258813f066e5dfa17dc2692e410bde0ad80ef0ed2037408981592ae200c47de84ad085e0c0431086231cfe1bbc09f82a30972051a134c269317210aa157c031090610bcb5f86251fad09a6c5c944f0126081eb0f845281df02d4143811702b60a9c06580dd022610fc0ac9571040e640424c80ef00161cac1e88267028e258c1ba4207854e032cab881c5042a09a418082af2c3e588ca278206855f0a9c06595713172081e103814684d30a9c7de866f31721b64ab883ad095a08f421a8268850f03742c8415982b21642134d075228e0284848422f858624541604147a91a08ba09fc14722e1031e00d8380816b04fc08980dd018e092c2a3839d03d607142a7849904e6019c60a8067016a14ac1b04207892e50fa063c2070706031a103c11301ba071452e842b085212640028f1515a61894310815b05ee1dd41038a07050d031e01d813f0226037413480c71e2a21d2134c66f15a605bc114873c818f056c06e81132ae20564180803b04d2031c310973527f60a1a063c03b085e00240028ad302de08a42e280c731da0a1a134c0dd2ae25b7cbbf804b040e18b43109437085e17141148ad2827f044c06e95710a2600c4aba8fbd090610bc3128621286e4fec01d8269027e124c1149735025e056c0ac8301050e21a4bbf428781c2343c28d413f81ba10bcab8816f073e05b41c896bf025e25f4025815b2efe038409f426981ba10bcab8824b0a8605bc1cf816d07225284b5f830300960ddcbbf840d027f3fd424b904e822710fc013410f854e343a06dc0db1c75037612b8259021e044c13281b101ba576c1e2837304d10376087825704b2044c13281bb05f60a1c1a2813f05461a7c157843f02721dcc73f8337066a262c20183c303ca267c06e42af85461a7c188849721950a1e087825704b2044c13281bb03620a1c14f414bb2aa22640a5429f971a1ecc5c54287821e095c12c811304ca06ec0d882fb050e095c12c8265010210fc14f832702725374157429f84b212b41f7845f053e454c3d984351839044e17d810f04ae09641d781bb03860e941dd9457172a044c14383670d260c9c34f845f0e52448a1ddc10f075e070c0d8801302150e9617d808104ae09641d283bb2bb60dec21b84af08be44d21ddc10f075e070c0dd82fb04ae0964a2b8b95050e0d9c34994a9064d0ebe12b8b3a874b020412c802708be0c221b9c2a31532020a143c229062206941f58379099e0a1a157c2af22490c9e8b894dd22590bee12c84ad0ec609642568257021e06040e181bb03621d9c14f8013191232641f182ab81764f6214fc239171a2fec16f8c35062210fc729822109462ecc3a4807d20e9043e0408259021e43ac22f817d8f860362087c2ab04b205f408784ac82fb095c12c826501021a7c19390e3087e0c440be90bc821f096412b82ab021e0204151837306ee0f8c0419977078a01f483487630e91043e1e0898b0dc6043c00d963f21ae0a7c4c3410f8d3e043c07e42ab84b2020417d82ab07a10bee86d826105f50aae155878321c50aae12c84ad074a437c38e872932aa439c86b90dd0f5e10d46a582ab1db50e9611c84b704290dce86d825904420bee86f814f08aa6554871420f90863e020d7c23902da531c50285c50062134a08ec01b0e65020608e82590a16020412b8239042a08a40d7801b05f6083cc7842fb8102096412b850b023a08e410a8229035e006c21283730d3a19d417d873086e7020412c82570a16047411c8215045206bc00d838105f752ecc7842c5a1be076e871844f21b906be132869f04ce06c4139411d8a16098400a81af04b2142c040850d04ae23bc162811d0782020c26c411d84ae020412c82650a161434189811d11de0b1417d826109fe08e40ed84d90036007ccbb8083071e0e44276817706e60c4418383291402016c524827486e701f45af83af06361974a87872c85f70a8c20183c30daa01a400542c584ca0f8c1f398ff05f5047612b825901020994286811d058a0f8c1f382fb86ee04bc2bc42c5823a23bc28680810626142c26c997700fa41a4a45872e84e765ec87441db86ee0a8c26c411d91de0964040850d0a160eb41e098ff29a6020c3b9851121d603f4687810f8d22) (ReplayFast.packedGroup 6 0x1dbc083401d803208840338573011e26940068091018205640f5889b02da51b40c1983700de51dc0ea81f70e42563400e40c182b20e9c1498c8b0d2d02461108351002a0984ab684ff035d020600c94570442019c04080910856037407c84ad1c3e15cc18f92ba8123006404094570442001c0028031012209840f880dd08521644311846910de13b429e86ab21c5024601a80050012006411080670d2e295c32e812b065a09e418683d303f216bc020408184420064a098fc52a1e020407c84be811f023c13b8090811f09dc00c822100ce0bac0d880190442019c04b808e81230064110806703b205b404b90951eee098484281b10122006c1638313211655b414c80c11956333c07489850a06143c24293768183138c3d98765196a31ac84f86e50cfa426a048c0190182019a047c277210a01de0dd829e80db065429a806c80eb040c08284e280870e4c3c58302804b07aca2b401d8032006c1b84019804a006425681150122088400e950f000e504c1708005012655a425b85710085007600c81150122655439480cb0ae201dc03a82a7003a4bdc19190d6803b01d415380770ae2045404887290e3a1c8c00c80cb044200740a5831c80eb01dc00c8115012265543948075011d01de00c811501226554394814d00ee023a00ec5710032045404899550e52023c00e809708c642520a5d6d300fa089432188b714d502460af8019022a024444c82211c3e0c540a584b90ae245a20a5c019022a02441108e1f0295057e00c84ac8297006c0a6807703310246048814b003a13ea0a5c019012212b4153801b0ee6051425c84ba8123006425680190ae2024421a93310f061e6c3c68145261a4ccc3b9836b1cf9024608a85710296310404882331a35052e3499160828b147c8b4413f8a3a116429490ca808b37840228e00823753dc3994119a2de4544227915c822b00940cd40d58ce2125433d84a9051d027e3f7823c803309e412582e30031022613c855729de156200cc01901f210a424c9413021a092c54080e680e72a0452f8976803301cc06a98e30db20224086824b04f20c5400c81152c1a0c142084019813e022400c822100e6092c167846102be23d499340d5811200641108073049603540cc801b049a0c541ac85ab0cc611840af93270f1a4ca206ac0890496107403980d50232111417e40d584961124086844305fe059434193f331b60dbc03a40898496022408680a18ace0f4a044c24b00321124394871d0e46088403993e52aba4ff4aaf818b15c6110c17f816531d2636c1b7825d31ba08da039c24b0472137c28b810d04f201cc3fb873b2f8501ce125841d049610cc075823909be145c5b4810d04f24fcc0908143001e046450f822110ce51ec5348550808b02840e54043a2aa1ca4c9a4025804a051412b824b01aa010c2568073011210ac2149575000a12e473f813f10de0112044c24b04ae12b406584b9047a058c21a811b082e064c04487c90f7e06fc61a411ba63e4c8c3c68e7f27ae4c82039c24b095a032c12b843f05b214b49fa889913d613bc315800f053612e4234811b05e6052c20b826103e240c4276404381aa092c00d804300e6076e101873280e7006c125825704c207c400a8073152224d42fc40d5828a092c065825703b6006c151836f15ee056c18880d500fa62f400f85d716be01cc8e441db849612b40a284b932aa04dc1fa845f06121ca40399122828b095c125814505b24fd4277826b0c56003c7c0826103e208841da4145828a092c02184ad03b6011422e8fec8087095c00d8043004a390a0a2c24b01b2053c39484ad04320534151856702b643ac0398144843303640a78729043201cc9454219829e088412584ad01b21ca412b822b086a0862115c2a10f7e14020a7c14f21bd0866039928c836f08845af831a82bb08643f782fa804b092c110825b095a076c01284b90ec61d9c1a6814d191206b45f64025844205740ed824b095a096c12b814b004a1dcc0a682a7036e0ba417984350fde1efc99688f30e9a325a012c221038a0c2409f8595294a1c94012414b849614b40a541db849609ac0ed90eb0ee6053412584ad045608f20edc26b049612b4193814d03b509ae125852d32aa08720edc24b095a1d8c19a415d84ae092c11086d931c60b3c21e94cb068e0dbc1b5815d1aea04fc0138d0f07323ef4349826b0562076a1a3c2210546092c12b98e3299610f40e284ad068e12e4184866f05be62e44da43478496095cc7194cb1b26436219ac22b06ae3b6a193c22b09d508d601384a70f2235d411a430184520c441f38407033603fc20283452f0a15841d58067037665e217dc4c90f663c9a17bc7b318390abe0f5839c84c703f4875425b84c6032a10ec41321bd05ce1df8a4c82e3281403d8292828f05cc0b6817109ba60ec0104053a942014a0a2c63524a104460e18ed680570884088802a81df00ac07790bc824703640a38145024508663f784c91e51081e2d1866e833f0a041984159806200d414941579a22034c35b8324828f15e421f90b5215a112c85740d3868e0b54069834a826742cc85a8451215d04a686490c708ae432a090cfa71f46115c7cb411f88ca119c21c843b0041045e5e581170f76307a08bc6dd0dc22f3a06ac0d500361a7a06ac3c3080e10141cb83e3022e0ddc53581370c9a)))) (q (q (ReplayFast.packedGroup 6 0xc4400c801d087e0084014c01f079a41ea010c01707ce10141c98307062205bc110802902ee2804396401f81b202a42fc401d80fa08a40b7806703f208e400e89490afa0c7488d401da0f641e47b9845108ae41d40209072802f00740478017003e0d0400d82212bfa26ac03e8b5f036e1cb4b58865521021e3483d401d802e007c047834100320884033969d0e4600744208b5f00ee41a200ec97f284201f200bc01700420f6200bc021002e00b400e801903d6515c0fa402d8042005c110801900ce012c256802584f207e200bc02d004a008400b801d011e088400c8033024203540f5804f0b8a09e49fa831501722202027c03327ca036a016c021005900ce9f2872900f100b62d9848e804b00940168239004207e2016c2390042005c00e808f0032088403385b304f2145c256802d2d3a1ca4caa9505195a041a016c019083a035421e80f116d1009611c80210032088403381f904f212b49fa804a804303740168019004a515c01081f104c2005400b801d044216444ac89c701ea62e4019807b27ca4ff47768e3a805b006401294570042005c00e822127f203744ac805501b2232c003994c804b037401081f1002e023c028802d004a4ebc02b8865001900960478019002e0144016816d002a07c4130804f0306088444d8d8f06f2023c00b8015004205b411081f111360144a27802d003209840278591138e060c6c7801d004a0204387839500ba02e46b58c8101b10206110872901720362028c02100321644047822103e2226c0b68261002a005c00e82cd07160f24c4786d901260144276804f0a86139401980810e361c9c148408181020a4438e86610ce1020600c822100ce1ca4330837b10fe38ec24a8a7708f10146010801700320b341e4988f01261b641c58591004a07c41308015003a023c110806709aa08b439480d906f621fc0d9841902c500960b681f104c20054110801927e60c3c31588cb05ae132a010c1f1002a005c047822100320044002802127ca012448980dd0b22220407a88f1028e0c3c29d843b1f0e0142010c017003a023c110801900420094a2b8ae300f7036402ac72931f900960078221003200942dd941508d23a4c315805101ba2202028c16d000a004400781f104c2088400c80f1079223c4b9e81d32e1d00960b680050022003c0f88261002a088400c84ed0a06013c2c888f10a861394ac280512dee07f43388178804300140f88261002a005c00e80190442019c010871d1402036402a88430172013a010c005002207c41308015002e023c11080190042009402a816d0a06013c47883c928da363c15a8379099e02e4058405584c2005400b801d04420064a2b983b01b2140c3948a90804b0e8c44d85033075008600780b5000a00440f88261003a023c110801900420fa44168e950e5251b406c80dd11e2515a010c4690c5618cc2dd93a100321dc42af8286802f007404780190442019c02a826103e2005ca2b8021004a15e41c284ed00f6003ca0a84690c4618ac040869d01b1020600c93e50f860124040407b80aa098401081f1003208840338025070a13b42bc808f27f201ec9f287c329d202069d5837880f70154130802103e200641108067004a0e1427693f900f6005ca2b809131f900960108019002e515c02a81f104c2009400e808f044210fc04880d92d3a1c8c65683b309da4fe4a8498fc8043006402a80dd0b221394a1b808f00aa006406e85910a7a0224012822100ce15e41bc837b14e60204010408989ce136a040c07b0b7e16ec00c801728ae01540f88015011e24a404082171f1e0242040c01911aa0de203dc019002e515c012801d011e0884a29807d056a24dc06c969d0e46052a00bc05503e2098400a802500320884033816d02e2061c1a9800f002e015c2e28dd30a7e04b202ac025003a023c1108019010202240608729056a107409093e52b2601342a693f304f218ac06a81eb01d251b416b807b0b8a01541cd829481d307ac0c293f707160e3c4fb829481ab515c18a40c1811e007404080890032088465680c1012650c4c11805907d20a34194813c81830204047801d011232b4110828f126e0ae420e40898e3a1bb45e9841c8103088434b40258442020434b80190cba09e404098b9000a0074047822100ce295cb4d80890e520c5401281f8811324dc147871d08390206c5c8007011e088400c826103e20224040843f11c614fc1f48091045a2a442764091803a006411080670e52048c06c837b0172515a040c08904c2005404098b9003a023c00c822100ce15e404880c10e521c849d5837b27ca0d4c0ef40c187d200640338385000a24dc356855f06f607ecabc84e506a601f444f81e10071024600c8378811300641434081b172001c047801901020a1c0f8826100320884033853d0a9215e41c284ed08d25054319862b0d5e1dc41f4832b05290206c5c801d011e006411080670102022409d88e3066e111420e969d0e520a3a044d8b9000a0074047801901120cb44714089844202242dd854b09ca1074b4e87230e52035414781311501020600c8221097d012e2b981cd047900760408091003a09e41a7401d8442020400c808f134a003404880c103d6226c256801d059a0e2c07489ad28ee012c14a8721043503a604084ad00320884033809102b2387c21686210c4a) (q (ReplayFast.packedGroup 6 0x1dcc37a8055043d020e98a878726a101de1b7803504ae006403c844906da056c188805d0db21a7c37a805500ee0ccc041934e80f301740658078810b098423e84ec80f301bc1f2803504ae0064b3a8079054e020203cc3e52cea01bc03c8311006a095c00c80818db2020c040827281071b6402b85d7035a09ca040c33322dd01e601a815b04ae0f94b3a95fd00ba12b403780190ee601e40408ad303c6020c875849722e1020e1cc8d0f291a06b45ad4081806a056c037805d0102043c348878722590206346917080f31dcc36c80fd062e45e203bc09724064b0c4c0868f0add01c61c69280806b01bc02e8019006a0dbc0cd84d9038a07e42d9807100ee1074caf8b69087901de02e80350032066c26c8f7106da0dbc037848900f253f45b4807702c2650c377814500f7174407e4079806a01747b8806f01cd01c602e80350032066c26c8f7106da0dbc065806f051210740a284891a1e03f403884ad0d221b6458c87a922dd00d602e80cb00de00640b38165017e564c250841d09b211ec24594fd006a01ec03c995d01f501e6037805d02ca564c2508033083a059c040822907ce01e2040c06f00ba0594ac9841d02ce12b4a7e80cb0d4215c424b93110f224d1a03dc1c52ae2012c4d84079806a05bc183875b067501de319988280b3016413e827480e712cc08b406f80321a7a02ec0190939016e02b81ad0bad015e1ed874f0e7101563b98117173e275c028c7110ece1d8c07e8c851be5013e18f90e280970064025836f07a1012e12b80eb02cd00b60108bb91e990086010823d0036011c79f804b1cd64da4758802d1e8a534c4d583e71c46352c1858cb6805b00b4010823d0036012c73593691d62011c79f801707e226ac2808f4f1c461a9c4bd8d4b0e9a07bc973404b808e008479f8019030208f400d801705aa0d7c0258f45055e307c1db89910356101cc328cb680970b5411e801b00322ad40108d4b008e3cfc00c8181047a65dc6e381ff1e9d00b611e8017005200640238591055e00840c0801b0836390c1a681490059011e06e8028805f0e742c84021847a005c023827f005e0084014801b069a128c18883e72cd60bec2a494d300961d945f383011d51011e0178021002e011c00d834d09460b7c1f382fb095a08e4a698763009602143b9404b8db201f49a0847523b1011e3df826c805f005c00c802f00ce07141ce8019005e099411e402f84760f840178021029200a42b08047095a08f408181ed00361ecc734819726d20d547574047847a00a400b827f07c217f401780210292158400d87b31e7a03442ea884d00964da4023835f0815012e3d98eae808f1ecc7344041838a0e72017c2f70043008400c80c48043005c2528019047a006c15783c501060f8c010812f0ee624f42568c7f24de02bc931402d983e3cfc7a7874d08b65ae2014c0170335008649e8a64803b005c00f831301760f1420283e50dea007200fc01707a10076066801708922b042b084b7007e0b1c05d83c5080a017c20383e3068a298c00e90e702aa099c3fa98310fce22c471a401d802e1124560803f0362099a00bc01700260074393800b003600641108067003e0ad4010401f803e0064143801d0036005c39080190442019cb358379099e436411e80290979008603e802080530de426790d92262070c0dd86e517f5007e00c822100ce076400e801b0442007c23b801f003a1c9c005801b00320884033802911de44ec239849121c100a600e82b50e52006c11080290b4638ecc7a93e5008e10747d8820480530074393801f00be275415f8016803f007439091651f4a006c3938729052e005c114816f00320884033907915c601f41278249056a094ca349095003e08041979510803f12dc88498f504e22e4425e818f19f1007600f801d003208840338029005a12b42b9802f27ca387c59989eb0096484425e8314805f0064110802d095a00a400f8017045200bc0338573083a13ec8709575039100b600f802d008200cc00b822902de088400c829b0c3e505c58485a303421564c978696808300b400b816f0442007c092844527e618ac02089f709ee0bf2020c02d002e0cc4025816f044200cc0208029003e007400c806703320c540ec826f0979012e00b82292b0264e4a744033872601ba016c0172cd600a400f8221083a00b421486250c421dc41e9402d802e59ac114816f044208e427b833d2bee17040394029803e005c014966b0142005caaf955d053500a600c822100ce007425699550096007e00b822902de00640f8801f09da00a401681a301ba50da016c1f1002e08a40b7801f09da007400c80290112005c114822100ce03742c894372cd6187c1bc85a301ea15e2014c4e509c2164200fc221003e016c4fb8a011d26188c315869d0e590086104847720d1007e00e80170032088403382bf034e0e5c00f87230016008403e80573249008612f820931f9007e00b8229034610fc110801f0e5a12140bb8028803f005c15f83970452068c21f81a7066216ec0f8816f04421c6cb488f870df213d412f8621085a007c18d401d802e0f9c2028393071e534c11497d70442128c03e83070622101c00c8067003a5a74aaf94a714920254c4285a300b603cca8780210a0e0ec405481f48043005c188816f003207c42a18286803b005c11084a300fa) (ReplayFast.packedGroup 6 0x89c3498d9100b253cc1bb81d122dd00760158055005e0104026802701b2005c2fc8053055a2b0400e81bb1179014e1e19365080a2b041f396da809b007c01340418082005c1e880dd008255c402a8053010663cc0268407022606d2026c0dd008263cc02a80530916540c03780152ae211ec00b802f038a01cc064839f0a86135c188804c80e7020c020805500a6122ca8180dd2ae2005c01783772efe01cc040408380820154029848b2a0601bc06e9571002e00bcb3583ad010101ce0cf96732ca60a6a036c4cf06f208c2025c0870bad00be017869e80830104037402f838a005c017404580da13ea01bcd11158100ae02293e5006e00ac880801b006a2b0400d8226806f00ac01b804b008a020c00295730c0a006c01a808903c60bc4189807281134d94026818c8107006c00081c527ea4fcc13c80f90c4207e4ab0843f09860c4c01a98e300e72b04026d6db04e500de0158045006e0014a74807700e6013203bc017023901cec5c8311087e10c2026d3e5060e24dc7d789810d220ab488e40378056012c022803727ca0134324936500ee0c1c38b8faf077a1bd4039823f130101de9f2830500924f1cac0862109e607a404b842307ce2722026c04b005600dc0f181e72cce0bc4310862306264fcc18299410936005c9f2804500560c1c1898649011e3e2c039833322d900ae022803727ca00ac02680550f8610fc19f84cf003e0fea026c037008a007c0a1402b806e00ac037801f0b4100ae02a827900960004022803706f20dec015843f0a9a049c24680d52afa27fa015c04b06f60b9c1bc8001008a00dc9f281c5005604840a18077002e020c1f48a23161225d49c4804c80570de407c93e50f86145404183eb0112005c160802b0c91022604b80891f5e1a4c51e80a72239022612882ba8097011401b93e50096022402a87c3087e0244bbf837901061a4c87c82432fda0b0400b809f1bc102460448037008a012c29d8279038a024410a408f87ca023c3af8637018d02469f296e9087e0c440e280171dda13b423f8213058e380413383330321023e9f2875f051e0a2c9dc8956809b4f94026808f0aa21ab41a18a9d0609023e122821310a9013613c804d0a9a05a449b4089806e011424f804a810704341f4851480ef050c00b82c10d7e0662025d3e51132564c037804b095901be02a8286809704a4c7a806f0a520be2022d95507e21a7a01bc8e5038a00dca7b8279042a53a400294f704f24f9402295710c065b24ab98fbb0631011602594f6806f4f9402280372dd21484c7a804b1132564c256806f129608340de90fe80974f94b748521093d00de022847b00ee0004ab8865f006e61340f380dd153610e4341804b04f209ec50f88768097037400b89eb2b2612b40258035060e03b4132857322c24324348840e809712b4ac989eb09165c7c00b93e5058208bc1f983ed0096515c077404580ee0114041865f2ae254d406e834881074f940e2808f0106564c21f8088811f22643e1808984f207ca041cde1038a00bcc7a83a1012100be02a80dd005d01169f281c50902011402a803b010501169f296e51bc21acc7c294bb31ea02244f58044811311647d482d280ef4f940e780890d66122424094bb0cae3e14047803703ce55c436380dd04f61a0c03b9593095a04fc51e408fa7ca5fb46f080ad042102269f28089011e28f433493e5220200dcab895731f76037418c80771132564c048c13f0959023e04793e52202005c46880912ae200dc0f395731f761a2c06e875707ba0c642d989eb2b2612b47d781a913021c0c2b9816112a1024604788d108f6005c9f281cf038a5ba412e809116660a3c13c8f570b8a10bc2a6861f317102460c497ec811f4f94310865f27e60c14b7497ed17620134147808f002e148435f92e9006a0c44237408f81225fb2044d3e52b023ebc04486230cbe5fb40478091814e3782047c67f002e1bba044d4e9000a0044a7b827927ca073c217811f1eae096405988d111b9020e06e85912ae25ba42a04077b27601dc97e407f8c160c5c9da807b8376015a03cc5910335002e0b1801b00f2002c03d8e4304fe01fc08d407b8016058c00d8079010619e4caa93fd060a0abc03d4083803604740ed82af0105021611c80dd03e5002e0b1801b00f200840ae819b228e0374721802700161cc48ad864d09561a74849969f0946075a005c15d00f2058c0cd80dd0036390c0138d7522ba4fb433a800b0d3a1ea431285191a7e1dec11a855d335a457a041d58129d201ee571918080f3005c69387bb17e901de0b5911a80df63d4865852922e1018e15684cd00c65fcc0bd405d80320f4202ac01907a200d600c8055010601e401a81f10106015403b825700ba006403780d927b613647c0843f0f8653dc277833f21d6021403d408380321a7c01a825700ee01c404186d900aa09ca041c3c10eed01e634f821c80ab006403c805500ee658a02ac0190d3e00d4044807700aa095c224898b00b61b6403c80190dea01cc041879b2631022602a844900f200d412b805d0032239c73f93d7012e01cc4c5805b038e48ea02ac44900ba024402a805d00ee112403c80190111015603c809700ba1dcc224809100f20064047944d00aa071c91e408f80ba112403b80790032023a048c399035a2d6c43d408f8ee61bd402a80828113))) (q (ReplayFast.packedGroup 6 0x5d4a00cc0230ec2131c13c800f00820a5c05d8029004a00641cc8b5300c25c4c05b81031d7500960438279001e010401384ad174e2f7c2ba835b0049009e263802b04f2003c02080271ba209046ae402b84f2003c0208d8b1cee018408180b68053003c05d8023010e1d8437d827904520acc04b86f52406045c3708051005200646f1402984f2003c02084ad004f1d0c08182d11015008e37d801f8452099a00dc401001d006600783e3006a09e411485b9082a171c16483c106d21974a9585f107fd003e02e800e802b000c080400f803e09e400780788023000c1e8400f81ba007c0cd400d83b24a6a005c0550b21001e003804100ea12b2003c035025e1dcc02081d900de49c2001c00b000e57f400380190036000c00583e50369000e003801b26d2003c0018007008e002c1a08019083e02ac0454003800e006c9b48011001e011c00186d900160d04006874500820c9415291208023001c00d9369008e000c36c834d00160d04010805b0bae0384025800d0e8a010425683673191003e003801b26d2011c00186d900160d0400c80f7069a008485c805b0bae015c070804b001a1d140078041095a2bd40158dca801f018415291912ed24792001c00f0016001c1f28341003601f457182250fe6128c0ba80031bf6513c145400f800e006c00b98f080130a0c14093db0136109c04e9202800f00a400c8015002e03740378279000e003ca2b814f00120b12007c00700de09e406e80190016005c1f681a52cd601ac1bc84cf094e00260619412800f01bc13c800b0a8e187c06e8019002a005ca2b800727e64ff4310821d085e09a40189720800f005400c9457000e005cca080492e41001e00c80150016005c15a8225001e001c2c194e927fa515c10e94f500cd001e007800b056a01bc06e8019002a005c0089457004e053c00380092806010c444401180460024003800f00160ad406e80170022500c721804380625e62008c00b056a005c0084023801625a4037401180ca028a007c06f04f20054005800f0022001401180270c7a25c2013c0170032515c1628387029d008e002800f00160ad4037801701ae4f942a38049072a009c01180e2804f01bc005801906f20dec4ff860714e5008e0058019068a51e42674015802e07ac10a82790101002e014801700ee08a404280830016005445f94130c5a003471d4015802e01dc1148085001655c40378019003a020c011806d04620054013876b065638ec00680bd1bc1009e03b8019002e020c03682db0452021409c877b040e0462011c01700d601dc1148085001655c40378083003255442a280230711002e0378019003a020c03b8017001601ac01383fb2aa21514011c37907d61452005c06f002e020c00585450cf21a74a4a86251c760034039400b80de006400e808300ee005c253837906f60fac09382db32a21b3c3b582ef31d2193471d8023001a028c00580a50576094c124801900ee004c1148017059257fc2d78fa11f5a07cc23680dd1f322564021408380ee006400b801b07ce06d4b35806f03350206037802880ef01dc00d80970042005c3f7813480ef006403b808102161efc0e18180810306c459d4077802e025c01084630fde47ea039c0bd22be1dec8ae4067802e01ac06e80770032019cab689ed1ba500ae2fb81030aea03442ea825506fa00accbc878102fd014e3b98262809b33043b18ccc808b11ec0f8826100aa121c3bc84ec808300d4132402f8aa24f7a012d8c726f100761a28025003200bc0c082a3003900be012834505461ecc0128019005e007459c4025804a01041e8803515820d9c1aa8d14808300943dd83d1006a022c1b383551a2d009601280410f7600d404583672099009602087bb004a00740868180808300bc0128041003a043459b4041806a2b041b3802f00821ecc6b240419de200d404583671acd00be1b183650fa61efc0c080191acd009601283d1004a00d4132836706aa0d7c017904d195100be53187bb1a2d00ae4fd8bfe804b00941a282a2804b006459d801d86ce38ea00ac05516750036012869f001a0054012801d00aa00ac250841d0912122c23d8041005e01143488ac1041e0134256827904f6180c1c996fc809b15cc8a4843502220c7a022c02b00aa005400e8025001a128420e848909160104017847b1f523e9c8b0827b0415010620e82c3008900be20e95712dfa0f1c07b81330aee00dc348802f316645ba017d161083a55c487c82dd09e21f34738400d802a009400e802b008200bc20e848909160134ab8805305820b0c499800c80a7010400a802b005e10742458489004a0074022404d80820054015802f083a122c2448025003a011416082c32e060032020c01500561284017c69f004b0054014401d803a0054012827905c61a7a012c01500aa00ac132802500420b9425640258d3e007600a81c5004a005401584a1002e015413284ad0ae645248b084350d22565a00ac055005603740178041004e005c00a806f01b2013400e80991582014c015802f0082009c348804d003a01bc04c80731f4e020404b81c1212d020600a831107ce5d641dc4073805601540178041004e005c560801d005601540178041009a009c06c806f002a037402986912db23e9c00a8311060e0ee4142847d0b49014e01380170376506c0b783072cd6) (q (ReplayFast.packedGroup 6 0x9401190e30376012a001c0130002096400683130f761f1461a8f5d037660f2000c01b000200ec11c89850afe003409b8013062643840dd96d700b500062188013001a0c4c002800300020f041e1807d002900060028001000e017403a806500621dc40734007800e004c1f38061060e05bc0068a5700020c4c09b8009141e0ddc4de94688013003452b8001000e00ec2d58a2900260f9c0308137033600cc0b7830700b20ea4a8e83d506260014001807d002a0bb4027800f0072504c6e087cf005a037c0044007a8d6004a002c2390075000601080130002101c00580010026007c00286d9062200341898329065a001c03f841f004a27f2003c6d90026003418981371c12566c4fe8037000e01cc981841e801700040099873003d00060028013003e0f8c030966b06220c1c0b781370002002c1e182b3002e547400c80590751005e01386d9002600341898017226601ec46b402786ce005a005c001003e0014005801d0db2004c00683132266015c0dd924324f20b7402840178db2004c0068313083e038485c400b80260f8c030966b06220c1c0b7813707fa547400c94bf009d0006009801f07c60184188966b060e05bc09b800100160ff4a8e83a9048e09f4027400b801a002c52b40058026007cb358311060e05bc006813707820da41d682c902124da427e8017000a2594a32401f80362614009800d0626007c0138029008e2df45bc868f0ea242e457b90b48053009c00681bb2145009e00d8013001a0c4c1ae401f9316004a006c137003e003407b80218472037401d400d80360034009401f8036004c006802100de007a010c01b00260f0401082f500d651540128b79005e06ec87140218042004c1e09455003601c2010c01f04b20d140128023004245ba011c1d90d1a1a4c014802b004e06ec0b94021804a004c09b878d0ef645c42a4831100ee438a00fc1d9003a44ac17a8025003e459a00ac0130db200fc02980630e5e469403d91e2800b0f1c00081dd0009004e00d802100260052010c0210046372402640238f7e1f4c0244021804206ec01140218042019c02040218f7e1f2402a401f8f1a458200dc079003600844a78043038a00f401080790036253c02181c50fde06b400f803b1f020094871878321d601140be4011802200d4036401b8042021c008808103d60b1c00d82ab007a017c0d883e3096e24ec2628068810301e4025c0490f66012a03cc7bb002200d40c081b100471a34011405180f21f140284023804a438a010cbb700421ecc011400d807e01c2001c0030019001e001800680ff000c03f407980060dfa01bc003006d01de00196da80eb000c98b40738006055a038c00304cd01b60018ac080d7000c1134005800a25aa034c00301c9019e00181b880cb000c528406380062062030c0052fad01760018d2880b7000ca0d405580063dba029c0030da9014600189ca809f000c15e404d80062fda025c003186101260018c32808f000c5c440438006349a020c0031ddd00f60028214807700140fc400980060022018c003011900be00188a6805b000c35a402b80063592014c0031745009e0018d50804300847a5402580061a7a00fc0331fdd006e01a829c803300cc01d401787da2142007c3ed05950036006800f18621eec61a400f801e0b5400680d30db200d407b875111ed003e16a800d01a63cac7ac8c251aa606ec031400d85aa1b6401a80f7001a033c3a790b8801b00343e28c22801b00343e287b31865003616a86d9006a03dcc5d40098daa463c0349194800f0c941548d10800b09e40078041000a06c4001801e800b09e42568003002e09e4007822900360034003826104f2003c020803504520f8c4c58005286262e451482ab01e500160068009000e098413c800f008208a400280190aea495433392bc8033003c4c583e304c2005c13c8041006a16e42db85b50b5228a40a087af21d639fc19593bf10aa02ec25a802f009d001600783e3001a0024003826104f2010401a947f007a0fe4a8c819d068628a400280bb119100360048017001e00d413c82291bbe04ba004c007001e101c05d826104f2003c02080350452002432e812f14ae262c3ac4009801e098413c80411a860032003c01704f2003c02082290032040c0038027001243ac3dd804c801303fc007801704f20104114947f004a002404b86671302480a004c017001e09e4a3f802513160f8cafe802900e20ce40048406805308a413c8e7f06564efc62381e51dd9009e00b82290f7632ca012c4c70cc9001e007803504f208a44b780068033005c00782790452006400dc763000d0066007803504f208a42dc85b707c600644d690852e42641405d81510786206ca4f8249049e15bc197832111d1006613c806f04f2003c1118040802f09e400780410452006401180170ac2006c0018ccd00a6040c3a1898b1016272c2a9835f02a5005e13c84ad033600640118279001e01041148017199a040c0438575001e00d413c82291189008e0108f4c803300b413c800f00820064011801b0e86040c40587d9056d00662638279001e0104011808700361d0c40687e70c5e006200dc279095900660128019004609e4256800f0786021c13c8d0f04f2003c02083e300360d14c6440258046021c2638279001e01042568743101a1f9c3178ce70552) (ReplayFast.packedGroup 0 0x11000201bc0018013000209640068313003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36824 : (runProg 6 (evenMask 217) (s36824,get4 s36824 0) p36824).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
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
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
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
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 57] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [12] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [12] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6703 := (m.poolC false [57, 58] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h4 h8 h60 h64 h68 h72 h80 h84 h100 h103 h124 h126 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36824 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3455,Z6404,(R u1 Z3 1)⟩,⟨(R Z983 u84 84),(R Z4467 u127 127),(R Z7077 u80 80),(R Z983 u84 84)⟩,⟨(R Z1654 u128 128),(R Z5150 u100 100),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u109 Z2412 109),(R Z5541 u127 127),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z299 u72 72),Z3656,(R (R Z6728 u4 4) u68 68),(R Z299 u72 72)⟩,⟨Z1180,(R Z4690 u127 127),(R Z7411 u80 80),Z1180⟩,⟨Z1956,Z5252,Z1956,Z1956⟩,⟨(R u113 Z2614 113),(R (R Z5652 u126 126) u127 127),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z518,Z3884,(R (R Z6806 u4 4) u68 68),Z518⟩,⟨Z1357,(R Z4965 u127 127),Z7669,Z1357⟩,⟨Z2165,(R (R Z5342 u84 84) u100 100),Z2165,Z2165⟩,⟨Z2843,(R (R Z5764 u100 100) u103 103),Z2843,Z2843⟩⟩,⟨⟨Z696,(R Z4222 u103 103),Z6889,Z696⟩,⟨(R u29 Z1470 29),Z5064,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u60 Z2261 60),Z5436,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u60 Z3056 60),(R (R (R Z5970 u4 4) u68 68) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3509,Z6520,(R u65 Z34 65)⟩,⟨Z1042,Z4527,Z7115,Z1042⟩,⟨Z1736,Z5173,Z1736,Z1736⟩,⟨(R u113 Z2506 113),(R (R Z5564 u103 103) u126 126),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3710,(R (R Z6748 u4 4) u68 68),(R u8 Z357 8)⟩,⟨(R u8 Z1209 8),(R (R Z4731 u126 126) u127 127),(R Z7441 u80 80),(R u8 Z1209 8)⟩,⟨Z1976,(R (R Z5275 u100 100) u126 126),Z1976,Z1976⟩,⟨(R (R (R Z2680 u84 84) u100 100) u124 124),Z5674,(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R (R Z2680 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z554,Z4087,(R (R Z6826 u4 4) u68 68),Z554⟩,⟨Z1389,Z4987,Z7738,Z1389⟩,⟨Z2188,(R Z5369 u84 84),Z2188,Z2188⟩,⟨Z2876,(R Z5789 u103 103),Z2876,Z2876⟩⟩,⟨⟨(R Z771 u80 80),(R Z4266 u84 84),(R Z6939 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1495 93),(R Z5083 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2303 45),(R Z5462 u126 126),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6000 u4 4) u68 68),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3547,Z6632,(R u1 Z102 1)⟩,⟨Z1118,(R Z4568 u100 100),(R Z7190 u80 80),Z1118⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5200 u84 84) u103 103),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2523 49),(R Z5597 u127 127),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3758,(R (R Z6766 u4 4) u68 68),(R u65 Z440 65)⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z4921 u84 84),(R Z7472 u80 80),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2036,Z5299,Z2036,Z2036⟩,⟨Z2757,(R Z5703 u126 126),Z2757,Z2757⟩⟩,⟨⟨Z572,Z4142,(R (R Z6844 u4 4) u68 68),Z572⟩,⟨Z1411,(R Z5014 u100 100),Z7815,Z1411⟩,⟨Z2220,(R (R Z5389 u84 84) u127 127),Z2220,Z2220⟩,⟨(R u113 Z2934 113),(R Z5824 u103 103),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u8 Z792 8),Z4326,Z6974,(R u8 Z792 8)⟩,⟨(R u93 Z1527 93),(R Z5105 u100 100),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2325 109),(R Z5483 u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3272 64),Z6056,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3596,Z6703,(R u8 Z261 8)⟩,⟨Z1146,(R Z4635 u103 103),Z7332,Z1146⟩,⟨Z1871,(R Z5227 u103 103),Z1871,Z1871⟩,⟨Z2574,Z5621,Z2574,Z2574⟩⟩,⟨⟨Z496,Z3818,(R (R (R Z6786 u4 4) u68 68) u80 80),Z496⟩,⟨Z1329,(R Z4945 u84 84),Z7586,Z1329⟩,⟨(R u109 Z2115 109),(R Z5322 u84 84),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2797,Z5734,Z2797,Z2797⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),(R Z4184 u126 126),(R (R Z6863 u4 4) u68 68),(R (R Z613 u68 68) u80 80)⟩,⟨Z1430,Z5037,Z1430,Z1430⟩,⟨Z2242,(R (R Z5410 u84 84) u126 126),Z2242,Z2242⟩,⟨Z2999,(R Z5856 u127 127),Z2999,Z2999⟩⟩,⟨⟨Z929,Z4406,Z7027,Z929⟩,⟨(R u29 Z1569 29),Z5127,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2359 109),(R Z5519 u126 126),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3392,Z6220,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3462,Z6436,(R u65 Z21 65)⟩,⟨Z990,(R Z4476 u100 100),Z7084,Z990⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z5156 u100 100) u127 127),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u64 Z2452 64),(R Z5545 u100 100),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨(R u8 Z310 8),Z3675,(R (R Z6735 u4 4) u68 68),(R u8 Z310 8)⟩,⟨Z1193,(R Z4702 u126 126),(R Z7423 u80 80),Z1193⟩,⟨Z1962,(R Z5257 u127 127),Z1962,Z1962⟩,⟨Z2628,Z5656,Z2628,Z2628⟩⟩,⟨⟨Z536,Z4051,(R (R Z6811 u4 4) u68 68),Z536⟩,⟨Z1368,(R Z4969 u100 100),Z7685,Z1368⟩,⟨Z2175,(R (R Z5350 u84 84) u126 126),Z2175,Z2175⟩,⟨(R u64 Z2849 64),(R Z5770 u100 100),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R Z720 u80 80),Z4240,Z6895,(R Z720 u80 80)⟩,⟨(R u29 Z1483 29),Z5069,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2275,(R Z5441 u126 126),Z2275,Z2275⟩,⟨(R u60 Z3061 60),(R (R Z5977 u4 4) u68 68),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3528,Z6548,(R u1 Z44 1)⟩,⟨(R u93 Z1077 93),(R Z4546 u126 126),Z7137,(R u93 Z1077 93)⟩,⟨(R Z1759 u100 100),(R Z5181 u126 126),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2510 113),Z5573,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u8 Z367 8),Z3718,(R (R Z6752 u4 4) u68 68),(R u8 Z367 8)⟩,⟨(R u8 Z1217 8),Z4906,(R Z7447 u80 80),(R u8 Z1217 8)⟩,⟨Z1987,(R Z5283 u126 126),Z1987,Z1987⟩,⟨(R u113 Z2713 113),(R Z5680 u103 103),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z558,(R Z4116 u126 126),(R (R Z6831 u4 4) u68 68),Z558⟩,⟨Z1394,(R Z4992 u100 100),Z7751,Z1394⟩,⟨Z2199,(R (R (R Z5374 u84 84) u100 100) u103 103),Z2199,Z2199⟩,⟨Z2885,(R (R Z5795 u103 103) u127 127),Z2885,Z2885⟩⟩,⟨⟨Z776,(R Z4278 u84 84),Z6947,Z776⟩,⟨(R u93 Z1499 93),Z5088,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2313 109),(R Z5466 u100 100),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3169 64),(R (R Z6008 u4 4) u68 68),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3569,Z6656,(R u65 Z127 65)⟩,⟨Z1124,(R (R Z4586 u100 100) u127 127),Z7275,Z1124⟩,⟨Z1820,(R (R Z5206 u84 84) u126 126),Z1820,Z1820⟩,⟨(R u49 Z2530 49),(R Z5607 u127 127),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3763,(R (R Z6772 u4 4) u68 68),(R u65 Z452 65)⟩,⟨(R u93 Z1281 93),(R Z4927 u100 100),Z7499,(R u93 Z1281 93)⟩,⟨(R u8 Z2043 8),(R Z5306 u127 127),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2772,(R (R Z5716 u100 100) u127 127),Z2772,Z2772⟩⟩,⟨⟨Z581,(R Z4151 u100 100),(R (R Z6849 u4 4) u68 68),Z581⟩,⟨Z1416,(R (R Z5020 u100 100) u127 127),Z7821,Z1416⟩,⟨Z2225,(R (R (R Z5395 u84 84) u103 103) u126 126),Z2225,Z2225⟩,⟨(R u60 Z2947 60),(R (R Z5831 u103 103) u127 127),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4354,Z6979,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1532 93),Z5110,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2330 45),Z5489,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 (R u60 Z3277 60) 64),Z6091,(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩⟩,⟨⟨⟨Z281,Z3632,(R (R (R Z6716 u4 4) u68 68) u80 80),Z281⟩,⟨Z1151,(R (R Z4644 u103 103) u126 126),Z7351,Z1151⟩,⟨(R Z1920 u103 103),Z5231,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2579 49),(R (R Z5630 u103 103) u126 126),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z500,Z3854,(R (R (R Z6790 u4 4) u68 68) u80 80),Z500⟩,⟨Z1336,(R (R Z4950 u84 84) u126 126),Z7614,Z1336⟩,⟨Z2133,(R Z5329 u84 84),Z2133,Z2133⟩,⟨Z2810,(R Z5742 u127 127),Z2810,Z2810⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4190 u84 84),(R (R Z6867 u4 4) u68 68),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1440,(R Z5045 u126 126),Z1440,Z1440⟩,⟨Z2246,(R (R (R Z5417 u84 84) u126 126) u127 127),Z2246,Z2246⟩,⟨Z3018,(R Z5864 u126 126),Z3018,Z3018⟩⟩,⟨⟨(R Z933 u84 84),(R Z4418 u127 127),Z7056,(R Z933 u84 84)⟩,⟨(R u93 Z1590 93),Z5132,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2382,Z5523,Z2382,Z2382⟩,⟨Z3397,(R Z6306 u80 80),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3467,Z6476,(R u65 Z25 65)⟩,⟨Z996,(R Z4510 u127 127),Z7100,Z996⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5160,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2472,(R Z5551 u103 103),Z2472,Z2472⟩⟩,⟨⟨(R Z347 u72 72),Z3682,(R (R Z6739 u4 4) u68 68),(R Z347 u72 72)⟩,⟨Z1198,(R Z4707 u127 127),(R Z7428 u80 80),Z1198⟩,⟨Z1967,Z5261,Z1967,Z1967⟩,⟨Z2647,(R Z5662 u127 127),Z2647,Z2647⟩⟩,⟨⟨Z543,(R Z4058 u84 84),(R (R Z6816 u4 4) u68 68),Z543⟩,⟨Z1376,Z4974,Z7712,Z1376⟩,⟨Z2179,(R Z5357 u84 84),Z2179,Z2179⟩,⟨(R u64 Z2854 64),(R (R Z5777 u100 100) u126 126),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z729,(R Z4250 u127 127),Z6905,Z729⟩,⟨(R u93 Z1487 93),(R Z5074 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2292 u100 100) u124 124),Z5449,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨(R u64 (R u60 Z3065 60) 64),(R (R Z5984 u4 4) u68 68),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3536,Z6562,(R u65 Z68 65)⟩,⟨Z1095,(R Z4551 u127 127),Z7149,Z1095⟩,⟨Z1763,(R Z5188 u126 126),Z1763,Z1763⟩,⟨(R u113 Z2514 113),(R Z5580 u127 127),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u8 (R Z374 u4 4) 8),Z3724,(R (R Z6756 u4 4) u68 68),(R u8 (R Z374 u4 4) 8)⟩,⟨Z1223,Z4910,(R Z7457 u80 80),Z1223⟩,⟨Z2000,(R Z5287 u103 103),Z2000,Z2000⟩,⟨Z2731,(R (R Z5686 u103 103) u127 127),Z2731,Z2731⟩⟩,⟨⟨Z562,Z4123,(R (R Z6835 u4 4) u68 68),Z562⟩,⟨Z1402,(R Z5001 u127 127),Z7776,Z1402⟩,⟨Z2211,(R (R Z5378 u84 84) u100 100),Z2211,Z2211⟩,⟨(R Z2890 u128 128),(R Z5809 u126 126),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u8 Z782 8),(R (R Z4307 u84 84) u126 126),Z6955,(R u8 Z782 8)⟩,⟨(R u29 Z1503 29),Z5096,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2317 109),(R (R Z5471 u100 100) u126 126),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3237,(R (R Z6016 u4 4) u68 68),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3575,Z6664,(R Z139 u68 68)⟩,⟨Z1134,Z4595,(R Z7295 u80 80),Z1134⟩,⟨Z1826,Z5213,Z1826,Z1826⟩,⟨(R u113 Z2551 113),(R Z5611 u100 100),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z472,Z3774,(R (R Z6777 u4 4) u68 68),Z472⟩,⟨(R u93 Z1293 93),Z4933,Z7510,(R u93 Z1293 93)⟩,⟨(R u8 Z2049 8),(R Z5313 u84 84),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R Z2781 u126 126),(R Z5724 u127 127),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z588,(R Z4159 u103 103),(R (R Z6853 u4 4) u68 68),Z588⟩,⟨Z1421,(R Z5028 u127 127),Z7838,Z1421⟩,⟨Z2232,(R Z5399 u84 84),Z2232,Z2232⟩,⟨(R u60 Z2962 60),Z5838,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4366 u127 127),Z6995,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1555 29),Z5116,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2334 45),(R Z5498 u127 127),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 (R u60 Z3281 60) 64),Z6120,(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩⟩,⟨⟨⟨Z291,Z3642,(R (R Z6720 u4 4) u68 68),Z291⟩,⟨Z1167,(R Z4666 u126 126),Z7381,Z1167⟩,⟨Z1940,(R Z5237 u100 100),Z1940,Z1940⟩,⟨(R u49 Z2590 49),(R Z5636 u126 126),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z504,Z3875,(R (R Z6795 u4 4) u68 68),Z504⟩,⟨Z1347,Z4954,Z7640,Z1347⟩,⟨Z2152,(R Z5333 u84 84),Z2152,Z2152⟩,⟨(R Z2835 u127 127),(R Z5749 u127 127),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4202,(R (R Z6872 u4 4) u68 68),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1460 u84 84),(R Z5050 u127 127),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u60 Z2250 60),(R Z5423 u103 103),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z5954 u4 4) u68 68),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z945,(R Z4431 u100 100),(R Z7068 u80 80),Z945⟩,⟨Z1623,(R Z5140 u103 103),Z1623,Z1623⟩,⟨(R u45 Z2386 45),(R Z5530 u126 126),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3433,(R Z6326 u80 80),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3503,Z6496,(R u65 Z29 65)⟩,⟨Z1004,(R Z4516 u100 100),Z7110,Z1004⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5167 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z5559 u103 103),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3688,(R (R Z6743 u4 4) u68 68),(R (R Z351 u72 72) u103 103)⟩,⟨Z1202,(R Z4716 u126 126),(R Z7435 u80 80),Z1202⟩,⟨Z1972,(R Z5267 u127 127),Z1972,Z1972⟩,⟨(R (R Z2676 u84 84) u124 124),(R (R Z5670 u100 100) u126 126),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z547,Z4079,(R (R Z6821 u4 4) u68 68),Z547⟩,⟨Z1383,Z4979,Z7727,Z1383⟩,⟨Z2184,(R Z5364 u84 84),Z2184,Z2184⟩,⟨Z2867,(R (R Z5782 u100 100) u127 127),Z2867,Z2867⟩⟩,⟨⟨Z748,(R Z4256 u84 84),(R Z6933 u80 80),Z748⟩,⟨(R u93 Z1491 93),(R Z5079 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2298 45),(R Z5456 u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u64 (R u60 Z3069 60) 64),(R (R Z5992 u4 4) u68 68),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3542,Z6604,(R Z87 u68 68)⟩,⟨Z1108,(R (R Z4559 u100 100) u103 103),Z7163,Z1108⟩,⟨Z1789,(R Z5194 u84 84),Z1789,Z1789⟩,⟨(R u113 Z2518 113),Z5587,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u8 (R Z378 u4 4) 8),Z3738,(R (R Z6761 u4 4) u68 68),(R u8 (R Z378 u4 4) 8)⟩,⟨Z1242,Z4916,(R Z7464 u80 80),Z1242⟩,⟨Z2031,Z5293,Z2031,Z2031⟩,⟨Z2750,(R Z5696 u126 126),Z2750,Z2750⟩⟩,⟨⟨Z566,Z4130,(R (R Z6840 u4 4) u68 68),Z566⟩,⟨Z1407,(R Z5010 u126 126),Z7792,Z1407⟩,⟨Z2215,(R Z5383 u84 84),Z2215,Z2215⟩,⟨(R u49 Z2895 49),(R (R Z5816 u126 126) u127 127),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u8 Z786 8),(R (R Z4312 u84 84) u127 127),Z6963,(R u8 Z786 8)⟩,⟨(R u29 Z1507 29),(R Z5101 u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2321 109),Z5475,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 Z3268 64),(R (R Z6024 u4 4) u68 68),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3591,Z6692,(R u65 Z232 65)⟩,⟨Z1142,(R Z4616 u126 126),(R Z7305 u80 80),Z1142⟩,⟨Z1835,(R Z5221 u127 127),Z1835,Z1835⟩,⟨(R u113 Z2555 113),(R (R Z5616 u100 100) u127 127),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z488,Z3810,(R (R (R Z6782 u4 4) u68 68) u80 80),Z488⟩,⟨Z1310,(R Z4938 u84 84),Z7555,Z1310⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R Z5318 u84 84),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨(R Z2786 u126 126),(R (R Z5730 u103 103) u126 126),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z595,Z4170,(R (R Z6858 u4 4) u68 68),Z595⟩,⟨(R u60 Z1426 60),(R Z5032 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2238,(R Z5404 u84 84),Z2238,Z2238⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z5848 u126 126),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z904,(R Z4384 u100 100),Z7014,Z904⟩,⟨(R u29 Z1565 29),Z5120,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2338 45),Z5510,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3333,Z6153,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z295 u72 72),Z3651,(R (R Z6724 u4 4) u68 68),(R Z295 u72 72)⟩,⟨Z1173,(R Z4672 u127 127),(R Z7400 u80 80),Z1173⟩,⟨Z1948,(R Z5246 u127 127),Z1948,Z1948⟩,⟨(R u113 Z2604 113),(R Z5645 u126 126),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z509,Z3880,(R (R Z6800 u4 4) u68 68),Z509⟩,⟨Z1353,Z4959,Z7658,Z1353⟩,⟨Z2159,(R (R Z5338 u84 84) u126 126),Z2159,Z2159⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z5756 u100 100),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z692,Z4211,(R (R Z6881 u4 4) u68 68),Z692⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5057 u84 84),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2255,(R Z5429 u126 126),Z2255,Z2255⟩,⟨(R Z3051 u127 127),(R (R Z5962 u4 4) u68 68),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z979,Z4454,(R Z7073 u80 80),Z979⟩,⟨Z1627,(R Z5146 u126 126),Z1627,Z1627⟩,⟨(R u45 Z2396 45),Z5535,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3439,Z6354,Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3456,Z6408,(R u1 Z11 1)⟩,⟨(R Z984 u84 84),Z4471,(R Z7078 u80 80),(R Z984 u84 84)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5151 u100 100),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u109 Z2421 109),(R Z5542 u100 100),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z300,Z3671,(R (R Z6729 u4 4) u68 68),Z300⟩,⟨Z1181,(R Z4691 u127 127),(R Z7412 u80 80),Z1181⟩,⟨Z1957,Z5253,Z1957,Z1957⟩,⟨(R u113 Z2615 113),(R Z5653 u100 100),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z519,Z3885,(R (R Z6807 u4 4) u68 68),Z519⟩,⟨Z1358,Z4966,Z7673,Z1358⟩,⟨Z2166,(R Z5343 u84 84),Z2166,Z2166⟩,⟨Z2844,(R (R (R Z5766 u100 100) u103 103) u126 126),Z2844,Z2844⟩⟩,⟨⟨Z714,(R Z4223 u103 103),Z6891,Z714⟩,⟨(R u29 Z1473 29),(R Z5065 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 Z2262 60),Z5437,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u64 (R u60 Z3057 60) 64),(R (R (R Z5972 u4 4) u68 68) u80 80),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩⟩,⟨⟨⟨Z35,Z3510,Z6524,Z35⟩,⟨(R u29 Z1044 29),Z4528,Z7116,(R u29 Z1044 29)⟩,⟨Z1737,Z5174,Z1737,Z1737⟩,⟨(R u113 Z2507 113),(R (R Z5565 u103 103) u127 127),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u8 Z361 8),Z3712,(R (R (R Z6749 u4 4) u68 68) u80 80),(R u8 Z361 8)⟩,⟨(R u8 Z1211 8),(R (R Z4732 u126 126) u127 127),(R Z7444 u80 80),(R u8 Z1211 8)⟩,⟨Z1980,(R (R Z5276 u100 100) u127 127),Z1980,Z1980⟩,⟨(R u49 Z2682 49),Z5675,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z555,(R Z4091 u103 103),(R (R Z6827 u4 4) u68 68),Z555⟩,⟨Z1390,(R Z4989 u126 126),Z7739,Z1390⟩,⟨Z2189,(R (R Z5371 u84 84) u126 126),Z2189,Z2189⟩,⟨Z2878,(R Z5790 u103 103),Z2878,Z2878⟩⟩,⟨⟨(R Z772 u80 80),(R Z4270 u84 84),(R Z6940 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1496 93),(R Z5084 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2304 45),(R Z5463 u127 127),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6002 u4 4) u68 68),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3563,Z6640,(R u1 Z104 1)⟩,⟨Z1119,(R Z4576 u100 100),(R Z7191 u80 80),Z1119⟩,⟨(R Z1815 u100 100),(R Z5202 u84 84),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2525 49),Z5601,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3759,(R (R Z6767 u4 4) u68 68),(R u65 Z441 65)⟩,⟨(R (R Z1253 u72 72) u84 84),Z4922,(R Z7475 u80 80),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u8 Z2037 8),(R Z5301 u126 126),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2763,(R Z5704 u127 127),Z2763,Z2763⟩⟩,⟨⟨Z575,Z4146,(R (R Z6845 u4 4) u68 68),Z575⟩,⟨Z1412,(R Z5016 u100 100),Z7818,Z1412⟩,⟨Z2222,(R (R Z5391 u84 84) u103 103),Z2222,Z2222⟩,⟨(R u113 Z2939 113),(R (R Z5826 u103 103) u126 126),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u8 Z794 8),Z4336,Z6975,(R u8 Z794 8)⟩,⟨(R u93 Z1528 93),Z5106,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2326 109),(R Z5484 u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3274 64),Z6080,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u8 Z262 8),Z3613,(R (R Z6713 u4 4) u68 68),(R u8 Z262 8)⟩,⟨Z1147,(R Z4636 u103 103),Z7341,Z1147⟩,⟨(R u45 Z1873 45),Z5228,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2575,(R Z5623 u126 126),Z2575,Z2575⟩⟩,⟨⟨Z497,Z3823,(R (R (R Z6787 u4 4) u68 68) u80 80),Z497⟩,⟨Z1330,(R Z4946 u84 84),Z7589,Z1330⟩,⟨(R u109 Z2116 109),(R Z5323 u84 84),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2803,(R Z5736 u126 126),Z2803,Z2803⟩⟩,⟨⟨(R Z614 u80 80),(R Z4186 u127 127),(R (R Z6864 u4 4) u68 68),(R Z614 u80 80)⟩,⟨(R u60 Z1431 60),(R Z5040 u126 126),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2243,(R (R Z5411 u84 84) u127 127),Z2243,Z2243⟩,⟨(R u60 Z3005 60),(R Z5858 u126 126),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R Z930 u84 84),Z4408,Z7028,(R Z930 u84 84)⟩,⟨(R u93 Z1580 93),(R Z5128 u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2360 109),(R Z5520 u127 127),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3393,(R Z6236 u80 80),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3463,Z6440,(R u65 Z22 65)⟩,⟨Z991,Z4492,Z7092,Z991⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5157 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u64 Z2455 64),(R Z5547 u100 100),(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨Z320,Z3677,(R (R Z6736 u4 4) u68 68),Z320⟩,⟨Z1195,(R Z4703 u126 126),(R Z7424 u80 80),Z1195⟩,⟨Z1963,(R Z5258 u100 100),Z1963,Z1963⟩,⟨(R u60 Z2642 60),Z5657,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z539,Z4052,(R (R Z6812 u4 4) u68 68),Z539⟩,⟨Z1369,Z4970,Z7694,Z1369⟩,⟨Z2176,(R Z5352 u84 84),Z2176,Z2176⟩,⟨(R u64 Z2851 64),(R (R Z5772 u100 100) u126 126),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4246 u126 126),Z6896,(R Z721 u80 80)⟩,⟨(R u93 Z1484 93),(R Z5071 u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2281,(R Z5442 u127 127),Z2281,Z2281⟩,⟨(R u60 Z3062 60),(R (R Z5978 u4 4) u68 68),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3530,Z6552,(R u1 Z45 1)⟩,⟨(R u93 Z1082 93),(R Z4547 u126 126),Z7143,(R u93 Z1082 93)⟩,⟨(R Z1760 u100 100),(R Z5182 u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2511 113),(R Z5575 u126 126),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u8 Z368 8),Z3719,(R (R Z6753 u4 4) u68 68),(R u8 Z368 8)⟩,⟨(R u8 Z1218 8),Z4907,(R Z7453 u80 80),(R u8 Z1218 8)⟩,⟨Z1996,(R Z5284 u127 127),Z1996,Z1996⟩,⟨(R u113 Z2719 113),(R Z5681 u103 103),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z559,(R Z4118 u127 127),(R (R Z6832 u4 4) u68 68),Z559⟩,⟨Z1395,Z4997,Z7754,Z1395⟩,⟨Z2205,(R (R Z5375 u84 84) u100 100),Z2205,Z2205⟩,⟨(R Z2887 u128 128),(R Z5800 u126 126),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z778,(R Z4280 u84 84),Z6949,Z778⟩,⟨Z1500,Z5090,Z1500,Z1500⟩,⟨(R u109 Z2314 109),(R Z5467 u100 100),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3171 64),(R (R Z6010 u4 4) u68 68),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3570,Z6658,(R u65 Z128 65)⟩,⟨Z1128,(R (R Z4587 u100 100) u127 127),Z7280,Z1128⟩,⟨Z1821,(R (R Z5207 u84 84) u127 127),Z1821,Z1821⟩,⟨(R u49 Z2532 49),(R Z5608 u100 100),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z455,Z3764,(R (R Z6773 u4 4) u68 68),Z455⟩,⟨(R u93 Z1286 93),Z4928,Z7505,(R u93 Z1286 93)⟩,⟨(R u8 Z2045 8),(R Z5308 u126 126),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2773,(R Z5717 u103 103),Z2773,Z2773⟩⟩,⟨⟨Z584,Z4154,(R (R Z6850 u4 4) u68 68),Z584⟩,⟨(R u60 Z1417 60),(R Z5021 u103 103),Z7823,(R u60 Z1417 60)⟩,⟨Z2229,(R (R (R Z5396 u84 84) u103 103) u127 127),Z2229,Z2229⟩,⟨(R u60 Z2950 60),(R (R Z5833 u103 103) u126 126),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4362 u126 126),Z6980,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1534 93),Z5111,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2331 45),(R Z5492 u126 126),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3278 64),(R Z6110 u80 80),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨Z282,Z3633,(R (R Z6717 u4 4) u68 68),Z282⟩,⟨Z1154,(R (R Z4647 u103 103) u127 127),Z7359,Z1154⟩,⟨Z1924,(R Z5233 u126 126),Z1924,Z1924⟩,⟨(R u49 Z2586 49),(R (R Z5631 u103 103) u127 127),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z501,Z3861,(R (R (R Z6791 u4 4) u68 68) u80 80),Z501⟩,⟨Z1337,(R (R Z4951 u84 84) u127 127),Z7630,Z1337⟩,⟨Z2136,(R (R Z5330 u84 84) u100 100),Z2136,Z2136⟩,⟨Z2817,(R Z5745 u126 126),Z2817,Z2817⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4194,(R (R Z6869 u4 4) u68 68),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1442,(R Z5046 u127 127),Z1442,Z1442⟩,⟨Z2247,Z5420,Z2247,Z2247⟩,⟨Z3041,(R Z5865 u127 127),Z3041,Z3041⟩⟩,⟨⟨Z934,(R Z4420 u127 127),Z7060,Z934⟩,⟨(R u93 Z1591 93),Z5133,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2383 45),(R Z5524 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3399,(R Z6308 u80 80),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3489,Z6480,(R u65 Z26 65)⟩,⟨Z998,(R Z4511 u127 127),Z7107,Z998⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5161,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2482 u128 128),Z5552,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3683,(R (R Z6740 u4 4) u68 68),(R (R Z348 u72 72) u103 103)⟩,⟨Z1199,(R Z4708 u127 127),(R Z7429 u80 80),Z1199⟩,⟨Z1968,Z5263,Z1968,Z1968⟩,⟨(R u60 Z2648 60),(R (R Z5664 u100 100) u103 103),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z544,Z4062,(R (R Z6818 u4 4) u68 68),Z544⟩,⟨Z1380,Z4975,Z7716,Z1380⟩,⟨Z2180,(R Z5358 u84 84),Z2180,Z2180⟩,⟨(R u64 Z2855 64),(R (R Z5778 u100 100) u127 127),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z745,(R Z4251 u127 127),Z6908,Z745⟩,⟨(R u93 Z1488 93),(R Z5075 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z5452 u126 126),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨(R u60 Z3066 60),(R (R Z5986 u4 4) u68 68),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3538,Z6564,(R u65 Z69 65)⟩,⟨Z1096,(R Z4552 u127 127),Z7150,Z1096⟩,⟨Z1765,(R Z5189 u127 127),Z1765,Z1765⟩,⟨(R u113 Z2515 113),(R Z5582 u126 126),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u8 (R Z375 u4 4) 8),Z3733,(R (R Z6757 u4 4) u68 68),(R u8 (R Z375 u4 4) 8)⟩,⟨Z1229,(R Z4911 u100 100),(R Z7458 u80 80),Z1229⟩,⟨Z2001,(R Z5288 u103 103),Z2001,Z2001⟩,⟨Z2734,(R Z5691 u126 126),Z2734,Z2734⟩⟩,⟨⟨Z563,Z4124,(R (R Z6836 u4 4) u68 68),Z563⟩,⟨Z1403,Z5005,Z7779,Z1403⟩,⟨Z2212,(R (R (R Z5380 u84 84) u100 100) u126 126),Z2212,Z2212⟩,⟨(R Z2891 u128 128),(R Z5810 u127 127),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z783,(R (R Z4308 u84 84) u126 126),Z6956,Z783⟩,⟨(R u29 Z1504 29),Z5097,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2318 109),(R (R Z5472 u100 100) u127 127),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 (R u60 Z3265 60) 64),(R (R Z6018 u4 4) u68 68),(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3577,Z6668,(R u65 Z221 65)⟩,⟨Z1135,Z4596,(R Z7298 u80 80),Z1135⟩,⟨Z1829,Z5216,Z1829,Z1829⟩,⟨(R u113 Z2552 113),(R Z5612 u100 100),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z475,Z3793,(R (R (R Z6779 u4 4) u68 68) u80 80),Z475⟩,⟨Z1304,(R Z4935 u126 126),Z7519,Z1304⟩,⟨Z2051,(R Z5315 u84 84),Z2051,Z2051⟩,⟨(R Z2782 u126 126),(R Z5725 u103 103),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z590 u4 4),Z4163,(R (R Z6854 u4 4) u68 68),(R Z590 u4 4)⟩,⟨(R u60 Z1422 60),(R Z5029 u103 103),Z7840,(R u60 Z1422 60)⟩,⟨Z2235,(R (R Z5401 u84 84) u126 126),Z2235,Z2235⟩,⟨Z2965,(R Z5841 u126 126),Z2965,Z2965⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4370,Z6999,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1556 29),(R Z5117 u100 100),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2335 45),(R Z5501 u126 126),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 (R u60 Z3282 60) 64),Z6124,(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩⟩,⟨⟨⟨Z292,Z3644,(R (R Z6721 u4 4) u68 68),Z292⟩,⟨Z1169,(R Z4667 u126 126),Z7395,Z1169⟩,⟨Z1943,Z5240,Z1943,Z1943⟩,⟨(R u49 Z2591 49),(R Z5637 u127 127),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z506,Z3876,(R (R Z6797 u4 4) u68 68),Z506⟩,⟨Z1348,Z4955,Z7641,Z1348⟩,⟨Z2156,(R Z5334 u84 84),Z2156,Z2156⟩,⟨(R Z2836 u103 103),(R (R Z5752 u126 126) u127 127),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4203,(R (R Z6874 u4 4) u68 68),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5052 u126 126),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2251,Z5425,Z2251,Z2251⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z5956 u4 4) u68 68),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z959,Z4434,(R Z7069 u80 80),Z959⟩,⟨(R u64 Z1624 64),Z5141,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u45 Z2393 45),(R Z5531 u127 127),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3434,(R Z6334 u80 80),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3505,Z6504,(R u65 Z30 65)⟩,⟨Z1007,Z4519,Z7111,Z1007⟩,⟨Z1712,(R Z5168 u103 103),Z1712,Z1712⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z5560 u103 103),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R Z352 u103 103),Z3691,(R (R Z6744 u4 4) u68 68),(R Z352 u103 103)⟩,⟨(R u8 Z1204 8),(R Z4718 u127 127),(R Z7437 u80 80),(R u8 Z1204 8)⟩,⟨Z1973,(R Z5268 u100 100),Z1973,Z1973⟩,⟨(R (R Z2677 u84 84) u100 100),(R (R Z5671 u100 100) u127 127),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨Z548,Z4080,(R (R Z6822 u4 4) u68 68),Z548⟩,⟨Z1384,Z4980,Z7728,Z1384⟩,⟨Z2185,(R (R Z5365 u84 84) u103 103),Z2185,Z2185⟩,⟨Z2869,(R (R Z5784 u100 100) u126 126),Z2869,Z2869⟩⟩,⟨⟨Z750,(R Z4258 u84 84),(R Z6934 u80 80),Z750⟩,⟨(R u93 Z1492 93),(R (R Z5080 u84 84) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2299 45),Z5457,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 (R u60 Z3070 60) 64),(R (R Z5994 u4 4) u68 68),(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩⟩,⟨⟨⟨Z88,Z3543,Z6608,Z88⟩,⟨Z1111,(R (R Z4560 u100 100) u103 103),Z7167,Z1111⟩,⟨Z1811,(R Z5197 u84 84),Z1811,Z1811⟩,⟨(R u113 Z2519 113),(R Z5588 u100 100),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u8 (R Z379 u4 4) 8),Z3739,(R (R Z6762 u4 4) u68 68),(R u8 (R Z379 u4 4) 8)⟩,⟨(R (R Z1248 u72 72) u84 84),Z4917,(R Z7468 u80 80),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2032,Z5294,Z2032,Z2032⟩,⟨Z2754,(R Z5697 u127 127),Z2754,Z2754⟩⟩,⟨⟨Z568,Z4131,(R (R Z6841 u4 4) u68 68),Z568⟩,⟨Z1408,(R Z5011 u127 127),Z7794,Z1408⟩,⟨Z2217,(R Z5385 u84 84),Z2217,Z2217⟩,⟨(R u113 Z2921 113),(R Z5819 u103 103),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u8 Z788 8),Z4314,Z6966,(R u8 Z788 8)⟩,⟨(R u29 Z1508 29),Z5102,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2322 109),Z5476,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 (R u60 Z3269 60) 64),Z6032,(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3593,Z6696,(R u65 Z233 65)⟩,⟨Z1143,(R Z4619 u127 127),Z7318,Z1143⟩,⟨Z1839,Z5224,Z1839,Z1839⟩,⟨(R u113 Z2556 113),(R Z5617 u103 103),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z489,Z3813,(R (R (R Z6783 u4 4) u68 68) u80 80),Z489⟩,⟨Z1321,(R Z4939 u84 84),Z7567,Z1321⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R Z5319 u84 84) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨Z2787,(R (R Z5731 u103 103) u127 127),Z2787,Z2787⟩⟩,⟨⟨Z601,Z4175,(R (R Z6859 u4 4) u68 68),Z601⟩,⟨Z1427,(R (R Z5034 u103 103) u126 126),Z1427,Z1427⟩,⟨Z2239,(R (R Z5406 u84 84) u126 126),Z2239,Z2239⟩,⟨(R Z2996 u124 124),(R Z5849 u127 127),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z907,(R Z4390 u103 103),Z7017,Z907⟩,⟨(R u29 Z1566 29),Z5122,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2339 45),(R Z5511 u100 100),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3335,Z6154,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z296 u72 72),Z3652,(R (R Z6725 u4 4) u68 68),(R Z296 u72 72)⟩,⟨Z1175,(R Z4686 u126 126),(R Z7405 u80 80),Z1175⟩,⟨Z1951,Z5247,Z1951,Z1951⟩,⟨(R u113 Z2605 113),(R Z5646 u127 127),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z510,Z3881,(R (R Z6801 u4 4) u68 68),Z510⟩,⟨Z1354,Z4961,Z7662,Z1354⟩,⟨Z2160,(R (R Z5339 u84 84) u127 127),Z2160,Z2160⟩,⟨Z2840,(R Z5757 u100 100),Z2840,Z2840⟩⟩,⟨⟨Z693,(R Z4215 u100 100),(R Z6886 u80 80),Z693⟩,⟨(R (R Z1465 u84 84) u124 124),Z5058,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u60 Z2256 60),(R Z5430 u127 127),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u64 (R u60 Z3053 60) 64),(R (R Z5964 u4 4) u68 68),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z980,(R Z4462 u126 126),(R Z7074 u80 80),Z980⟩,⟨Z1637,(R Z5147 u127 127),Z1637,Z1637⟩,⟨(R u45 Z2397 45),Z5537,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3451,Z6356,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3458,Z6412,(R u65 Z19 65)⟩,⟨(R Z985 u84 84),(R Z4474 u100 100),(R Z7079 u80 80),(R Z985 u84 84)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5153 u100 100),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2435,(R (R Z5543 u100 100) u103 103),Z2435,Z2435⟩⟩,⟨⟨(R u8 Z308 8),Z3672,(R (R (R Z6733 u4 4) u68 68) u80 80),(R u8 Z308 8)⟩,⟨Z1184,(R Z4692 u127 127),(R Z7416 u80 80),Z1184⟩,⟨Z1960,Z5254,Z1960,Z1960⟩,⟨(R u113 Z2616 113),Z5654,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z522,Z3886,(R (R Z6809 u4 4) u68 68),Z522⟩,⟨Z1359,Z4967,Z7679,Z1359⟩,⟨Z2170,(R Z5345 u84 84),Z2170,Z2170⟩,⟨(R u64 Z2845 64),(R (R (R Z5767 u100 100) u103 103) u127 127),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4224 u103 103),Z6892,(R Z718 u80 80)⟩,⟨(R u29 Z1476 29),Z5066,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2269,Z5438,Z2269,Z2269⟩,⟨(R u64 (R u60 Z3058 60) 64),(R (R Z5974 u4 4) u68 68),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3512,Z6528,(R u1 Z41 1)⟩,⟨(R u93 Z1070 93),Z4531,Z7120,(R u93 Z1070 93)⟩,⟨Z1755,(R Z5176 u126 126),Z1755,Z1755⟩,⟨(R u113 Z2508 113),(R Z5570 u126 126),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u8 Z362 8),Z3715,(R (R Z6750 u4 4) u68 68),(R u8 Z362 8)⟩,⟨(R u8 Z1213 8),Z4904,(R Z7445 u80 80),(R u8 Z1213 8)⟩,⟨Z1983,(R Z5277 u103 103),Z1983,Z1983⟩,⟨(R u49 Z2688 49),(R Z5678 u126 126),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z556,(R Z4114 u126 126),(R (R Z6829 u4 4) u68 68),Z556⟩,⟨Z1391,(R Z4990 u127 127),Z7742,Z1391⟩,⟨Z2197,(R (R Z5372 u84 84) u127 127),Z2197,Z2197⟩,⟨Z2879,(R Z5791 u103 103),Z2879,Z2879⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4274 u84 84) u100 100),(R Z6941 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1497 93),(R (R Z5086 u84 84) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2306 45),(R Z5464 u100 100),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6004 u4 4) u68 68),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3564,Z6644,(R u65 Z125 65)⟩,⟨Z1121,(R (R Z4583 u100 100) u126 126),(R Z7199 u80 80),Z1121⟩,⟨(R Z1817 u103 103),(R Z5203 u84 84),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2526 49),Z5603,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3761,(R (R Z6768 u4 4) u68 68),(R u65 Z446 65)⟩,⟨Z1254,Z4923,(R Z7476 u80 80),Z1254⟩,⟨(R u8 Z2039 8),(R Z5302 u127 127),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2764,(R (R Z5707 u126 126) u127 127),Z2764,Z2764⟩⟩,⟨⟨Z577,Z4147,(R (R Z6846 u4 4) u68 68),Z577⟩,⟨Z1413,(R Z5017 u100 100),Z7819,Z1413⟩,⟨Z2223,(R (R Z5392 u84 84) u103 103),Z2223,Z2223⟩,⟨Z2942,(R (R Z5827 u103 103) u127 127),Z2942,Z2942⟩⟩,⟨⟨(R u8 Z795 8),(R Z4338 u103 103),Z6976,(R u8 Z795 8)⟩,⟨(R u93 Z1529 93),(R Z5107 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2328 109),(R (R Z5486 u103 103) u126 126),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 (R u60 Z3275 60) 64),Z6084,(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩⟩,⟨⟨⟨(R u8 Z263 8),Z3614,(R (R Z6714 u4 4) u68 68),(R u8 Z263 8)⟩,⟨Z1148,(R (R Z4642 u103 103) u126 126),Z7344,Z1148⟩,⟨(R u109 Z1905 109),Z5229,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2576 49),(R Z5626 u103 103),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z498,Z3824,(R (R (R Z6788 u4 4) u68 68) u80 80),Z498⟩,⟨Z1333,(R Z4947 u84 84),Z7592,Z1333⟩,⟨(R u109 Z2121 109),(R (R Z5325 u84 84) u126 126),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2807,(R Z5737 u127 127),Z2807,Z2807⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),(R Z4187 u127 127),(R (R Z6865 u4 4) u68 68),(R (R Z616 u68 68) u80 80)⟩,⟨(R u60 Z1432 60),(R Z5041 u127 127),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2244,(R (R Z5413 u84 84) u126 126),Z2244,Z2244⟩,⟨(R u60 Z3006 60),(R Z5859 u127 127),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R Z931 u84 84),(R Z4414 u126 126),Z7041,(R Z931 u84 84)⟩,⟨(R u93 Z1581 93),Z5129,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2362 109),Z5521,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3394,Z6280,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3464,Z6444,(R u65 Z23 65)⟩,⟨Z993,(R Z4506 u126 126),Z7093,Z993⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5158,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2457,(R (R Z5549 u100 100) u126 126),Z2457,Z2457⟩⟩,⟨⟨Z340,Z3679,(R (R Z6737 u4 4) u68 68),Z340⟩,⟨Z1196,(R Z4704 u126 126),(R Z7425 u80 80),Z1196⟩,⟨Z1964,Z5259,Z1964,Z1964⟩,⟨(R u60 Z2645 60),Z5658,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z541,Z4054,(R (R Z6813 u4 4) u68 68),Z541⟩,⟨Z1370,(R Z4971 u103 103),Z7698,Z1370⟩,⟨Z2177,(R (R Z5353 u84 84) u100 100),Z2177,Z2177⟩,⟨Z2852,(R (R Z5773 u100 100) u127 127),Z2852,Z2852⟩⟩,⟨⟨Z722,(R Z4247 u126 126),Z6897,Z722⟩,⟨(R u93 Z1485 93),(R Z5072 u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2289 u100 100) u124 124),Z5445,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R u64 (R u60 Z3063 60) 64),(R (R Z5980 u4 4) u68 68),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3531,Z6556,(R u65 Z66 65)⟩,⟨(R u93 Z1083 93),(R Z4548 u126 126),Z7146,(R u93 Z1083 93)⟩,⟨(R Z1761 u100 100),(R Z5185 u126 126),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2512 113),(R Z5576 u127 127),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u8 Z369 8),Z3721,(R (R Z6754 u4 4) u68 68),(R u8 Z369 8)⟩,⟨(R u8 Z1220 8),Z4908,(R Z7454 u80 80),(R u8 Z1220 8)⟩,⟨Z1998,(R Z5285 u103 103),Z1998,Z1998⟩,⟨(R u113 Z2720 113),(R Z5682 u103 103),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z560,(R Z4119 u127 127),(R (R Z6833 u4 4) u68 68),Z560⟩,⟨Z1396,Z4998,Z7773,Z1396⟩,⟨Z2209,(R (R Z5376 u84 84) u100 100),Z2209,Z2209⟩,⟨(R Z2888 u128 128),(R Z5805 u126 126),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u8 Z779 8),(R Z4294 u84 84),Z6952,(R u8 Z779 8)⟩,⟨(R u29 Z1501 29),(R Z5092 u100 100),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2315 109),(R Z5468 u100 100),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3183,(R (R Z6012 u4 4) u68 68),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3572,Z6660,(R u65 Z129 65)⟩,⟨Z1132,(R (R Z4588 u100 100) u127 127),Z7281,Z1132⟩,⟨Z1823,Z5211,Z1823,Z1823⟩,⟨(R u113 Z2549 113),(R (R Z5609 u100 100) u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z459,Z3765,(R (R Z6774 u4 4) u68 68),Z459⟩,⟨(R u93 Z1287 93),(R Z4929 u103 103),Z7506,(R u93 Z1287 93)⟩,⟨(R u8 Z2046 8),(R Z5309 u127 127),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2776,Z5720,Z2776,Z2776⟩⟩,⟨⟨(R Z586 u4 4),Z4155,(R (R Z6851 u4 4) u68 68),(R Z586 u4 4)⟩,⟨Z1419,Z5025,Z7830,Z1419⟩,⟨Z2230,(R Z5397 u84 84),Z2230,Z2230⟩,⟨(R u60 Z2958 60),(R (R Z5834 u103 103) u127 127),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4363 u126 126),Z6987,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1553,(R Z5113 u126 126),Z1553,Z1553⟩,⟨(R u45 Z2332 45),Z5494,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3279 64),(R Z6112 u80 80),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨Z283,Z3635,(R (R Z6718 u4 4) u68 68),Z283⟩,⟨Z1155,(R (R Z4648 u103 103) u127 127),Z7373,Z1155⟩,⟨Z1936,(R Z5234 u127 127),Z1936,Z1936⟩,⟨(R u49 Z2588 49),Z5632,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z502,Z3866,(R (R Z6793 u4 4) u68 68),Z502⟩,⟨Z1344,Z4952,Z7633,Z1344⟩,⟨Z2150,(R Z5331 u84 84),Z2150,Z2150⟩,⟨Z2820,(R Z5746 u127 127),Z2820,Z2820⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4198,(R (R Z6870 u4 4) u68 68),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1445,Z5047,Z1445,Z1445⟩,⟨(R u60 Z2248 60),(R Z5421 u100 100),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3045,(R (R Z5868 u126 126) u127 127),Z3045,Z3045⟩⟩,⟨⟨Z936,Z4422,Z7064,Z936⟩,⟨(R u93 Z1593 93),(R Z5137 u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2384 45),Z5526,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3427,(R Z6314 u80 80),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3498,Z6486,(R u65 Z27 65)⟩,⟨Z1000,(R Z4512 u127 127),Z7108,Z1000⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5163 u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2483 u80 80),Z5555,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3684,(R (R Z6741 u4 4) u68 68),(R (R Z349 u72 72) u103 103)⟩,⟨Z1200,(R Z4714 u126 126),(R Z7431 u80 80),Z1200⟩,⟨Z1969,Z5264,Z1969,Z1969⟩,⟨Z2651,(R Z5666 u100 100),Z2651,Z2651⟩⟩,⟨⟨Z545,Z4066,(R (R Z6819 u4 4) u68 68),Z545⟩,⟨Z1381,(R Z4977 u126 126),Z7719,Z1381⟩,⟨Z2182,(R Z5359 u84 84),Z2182,Z2182⟩,⟨Z2856,(R Z5779 u100 100),Z2856,Z2856⟩⟩,⟨⟨Z746,(R Z4252 u127 127),Z6912,Z746⟩,⟨(R u93 Z1489 93),(R Z5077 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2294 u100 100) u124 124),(R Z5453 u127 127),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨(R u60 Z3067 60),(R (R Z5988 u4 4) u68 68),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3539,Z6572,(R u65 Z70 65)⟩,⟨Z1099,(R Z4555 u100 100),Z7154,Z1099⟩,⟨Z1770,(R (R Z5192 u126 126) u127 127),Z1770,Z1770⟩,⟨(R u113 Z2516 113),(R Z5583 u127 127),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u8 (R Z376 u4 4) 8),Z3735,(R (R Z6758 u4 4) u68 68),(R u8 (R Z376 u4 4) 8)⟩,⟨Z1231,Z4912,(R Z7459 u80 80),Z1231⟩,⟨Z2002,(R (R Z5290 u103 103) u126 126),Z2002,Z2002⟩,⟨Z2748,Z5693,Z2748,Z2748⟩⟩,⟨⟨Z564,(R Z4126 u84 84),(R (R Z6837 u4 4) u68 68),Z564⟩,⟨Z1405,Z5007,Z7780,Z1405⟩,⟨Z2213,(R (R (R Z5381 u84 84) u100 100) u127 127),Z2213,Z2213⟩,⟨(R Z2892 u128 128),(R Z5812 u126 126),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z784,(R (R Z4310 u84 84) u127 127),Z6959,Z784⟩,⟨(R u29 Z1505 29),Z5098,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2319 109),(R Z5473 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3266 64),(R (R Z6020 u4 4) u68 68),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3578,Z6676,(R u65 Z226 65)⟩,⟨Z1139,Z4608,(R Z7300 u80 80),Z1139⟩,⟨Z1830,Z5217,Z1830,Z1830⟩,⟨(R u113 Z2553 113),(R Z5613 u100 100),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z478,Z3794,(R (R (R Z6780 u4 4) u68 68) u80 80),Z478⟩,⟨Z1307,(R Z4936 u127 127),Z7526,Z1307⟩,⟨Z2070,(R Z5316 u84 84),Z2070,Z2070⟩,⟨(R Z2784 u126 126),(R Z5727 u103 103),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z591 u4 4),Z4167,(R (R Z6856 u4 4) u68 68),(R Z591 u4 4)⟩,⟨(R u60 Z1423 60),(R Z5030 u103 103),Z7849,(R u60 Z1423 60)⟩,⟨Z2236,(R (R Z5402 u84 84) u127 127),Z2236,Z2236⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z5845 u126 126),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z883,Z4374,Z7010,Z883⟩,⟨(R u29 Z1557 29),Z5118,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2336 45),(R Z5502 u127 127),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 (R u60 Z3283 60) 64),Z6128,(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩⟩,⟨⟨⟨Z293,Z3645,(R (R Z6722 u4 4) u68 68),Z293⟩,⟨Z1170,(R Z4668 u126 126),(R Z7398 u80 80),Z1170⟩,⟨Z1945,Z5242,Z1945,Z1945⟩,⟨(R u113 Z2602 113),(R Z5641 u126 126),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z507,Z3877,(R (R Z6798 u4 4) u68 68),Z507⟩,⟨Z1349,Z4957,Z7645,Z1349⟩,⟨Z2157,(R Z5335 u84 84),Z2157,Z2157⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z5753 u100 100) u103 103),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z671,Z4206,(R (R Z6875 u4 4) u68 68),Z671⟩,⟨(R Z1462 u124 124),(R Z5053 u127 127),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u60 Z2252 60),Z5426,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R Z3049 u124 124),(R (R Z5958 u4 4) u68 68),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z960,Z4442,(R Z7070 u80 80),Z960⟩,⟨(R u64 Z1625 64),Z5143,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u45 Z2394 45),Z5533,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3436,(R Z6338 u80 80),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3506,Z6508,(R u65 Z31 65)⟩,⟨(R Z1010 u4 4),Z4520,Z7112,(R Z1010 u4 4)⟩,⟨Z1723,(R (R Z5170 u103 103) u126 126),Z1723,Z1723⟩,⟨(R (R Z2487 u80 80) u128 128),(R Z5561 u103 103),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨(R u8 Z355 8),Z3707,(R (R Z6745 u4 4) u68 68),(R u8 Z355 8)⟩,⟨Z1205,(R Z4720 u127 127),(R Z7438 u80 80),Z1205⟩,⟨Z1974,(R (R Z5269 u100 100) u103 103),Z1974,Z1974⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),(R Z5672 u103 103),(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z550,(R Z4083 u100 100),(R (R Z6823 u4 4) u68 68),Z550⟩,⟨Z1385,(R Z4981 u100 100),Z7730,Z1385⟩,⟨Z2186,(R Z5366 u84 84),Z2186,Z2186⟩,⟨Z2872,(R (R Z5785 u100 100) u127 127),Z2872,Z2872⟩⟩,⟨⟨Z767,(R Z4260 u84 84),(R Z6935 u80 80),Z767⟩,⟨(R u93 Z1493 93),(R Z5081 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2300 45),Z5459,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 (R u60 Z3071 60) 64),(R (R Z5996 u4 4) u68 68),(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3545,Z6620,(R u1 Z100 1)⟩,⟨Z1114,(R Z4563 u100 100),Z7168,Z1114⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z5198 u84 84) u100 100),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2521 113),Z5593,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3741,(R (R (R Z6764 u4 4) u68 68) u80 80),(R u1 Z408 1)⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z4919 u126 126),(R Z7470 u80 80),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2033,(R Z5296 u126 126),Z2033,Z2033⟩,⟨Z2755,(R Z5700 u126 126),Z2755,Z2755⟩⟩,⟨⟨Z569,Z4134,(R (R Z6842 u4 4) u68 68),Z569⟩,⟨Z1409,(R Z5012 u100 100),Z7808,Z1409⟩,⟨Z2218,(R Z5386 u84 84),Z2218,Z2218⟩,⟨(R u113 Z2927 113),(R (R Z5821 u103 103) u126 126),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z790,Z4318,Z6972,Z790⟩,⟨(R u29 Z1509 29),Z5103,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2323 109),(R Z5479 u126 126),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 (R u60 Z3270 60) 64),(R Z6042 u80 80),(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩⟩,⟨⟨⟨Z244,Z3594,Z6701,Z244⟩,⟨Z1144,(R Z4620 u127 127),Z7320,Z1144⟩,⟨(R Z1840 u4 4),(R Z5225 u100 100),(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u113 Z2557 113),Z5618,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z491,Z3816,(R (R (R Z6784 u4 4) u68 68) u80 80),Z491⟩,⟨Z1327,(R Z4940 u84 84),Z7571,Z1327⟩,⟨(R u45 Z2084 45),(R Z5320 u84 84),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2795,Z5732,Z2795,Z2795⟩⟩,⟨⟨Z607,(R Z4182 u126 126),(R (R Z6860 u4 4) u68 68),Z607⟩,⟨(R u60 Z1428 60),(R (R Z5035 u103 103) u127 127),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2240,(R (R Z5407 u84 84) u127 127),Z2240,Z2240⟩,⟨(R Z2997 u126 126),(R (R Z5852 u126 126) u127 127),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z926,(R Z4392 u103 103),Z7022,Z926⟩,⟨(R u29 Z1567 29),(R Z5125 u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2356 109),Z5512,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3337,Z6156,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z297 u72 72),Z3653,(R (R Z6726 u4 4) u68 68),(R Z297 u72 72)⟩,⟨Z1177,(R Z4687 u126 126),(R Z7408 u80 80),Z1177⟩,⟨Z1953,Z5249,Z1953,Z1953⟩,⟨(R u113 Z2612 113),(R Z5648 u126 126),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z511,Z3882,(R (R Z6803 u4 4) u68 68),Z511⟩,⟨Z1355,Z4962,Z7667,Z1355⟩,⟨Z2162,(R Z5340 u84 84),Z2162,Z2162⟩,⟨Z2841,(R (R Z5759 u100 100) u126 126),Z2841,Z2841⟩⟩,⟨⟨Z694,(R Z4216 u100 100),Z6887,Z694⟩,⟨(R u29 Z1468 29),Z5060,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2257,(R Z5433 u100 100),Z2257,Z2257⟩,⟨(R u60 Z3054 60),(R (R Z5966 u4 4) u68 68),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z981,(R Z4463 u126 126),(R Z7075 u80 80),Z981⟩,⟨Z1643,(R Z5148 u100 100),Z1643,Z1643⟩,⟨(R u45 Z2398 45),Z5538,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3452,Z6380,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3460,Z6428,(R u65 Z20 65)⟩,⟨(R Z986 u84 84),(R Z4475 u100 100),Z7083,(R Z986 u84 84)⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z5155 u100 100) u126 126),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u64 Z2449 64),(R Z5544 u100 100),(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨(R u8 Z309 8),Z3674,(R (R Z6734 u4 4) u68 68),(R u8 Z309 8)⟩,⟨Z1186,(R Z4701 u126 126),(R Z7417 u80 80),Z1186⟩,⟨Z1961,(R Z5256 u126 126),Z1961,Z1961⟩,⟨(R u113 Z2617 113),(R Z5655 u103 103),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z531,Z4050,(R (R Z6810 u4 4) u68 68),Z531⟩,⟨Z1360,Z4968,Z7683,Z1360⟩,⟨Z2171,(R Z5347 u84 84),Z2171,Z2171⟩,⟨Z2847,(R Z5769 u100 100),Z2847,Z2847⟩⟩,⟨⟨(R Z719 u80 80),Z4231,Z6893,(R Z719 u80 80)⟩,⟨(R u29 Z1477 29),Z5068,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2272,Z5439,Z2272,Z2272⟩,⟨(R u64 (R u60 Z3059 60) 64),(R (R Z5976 u4 4) u68 68),(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3527,Z6536,(R u1 Z42 1)⟩,⟨(R u93 Z1076 93),Z4532,Z7125,(R u93 Z1076 93)⟩,⟨Z1756,Z5179,Z1756,Z1756⟩,⟨(R u113 Z2509 113),(R Z5571 u127 127),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u8 Z363 8),Z3716,(R (R Z6751 u4 4) u68 68),(R u8 Z363 8)⟩,⟨(R u8 Z1215 8),(R Z4905 u84 84),(R Z7446 u80 80),(R u8 Z1215 8)⟩,⟨Z1984,Z5280,Z1984,Z1984⟩,⟨(R u113 Z2708 113),(R Z5679 u127 127),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z557,(R Z4115 u126 126),(R (R Z6830 u4 4) u68 68),Z557⟩,⟨Z1393,Z4991,Z7748,Z1393⟩,⟨Z2198,(R (R Z5373 u84 84) u100 100),Z2198,Z2198⟩,⟨Z2882,(R (R Z5794 u103 103) u126 126),Z2882,Z2882⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4276 u84 84) u100 100),(R Z6943 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1498 93),(R (R Z5087 u84 84) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2312 45),(R (R Z5465 u100 100) u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6006 u4 4) u68 68),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3566,Z6648,(R u65 Z126 65)⟩,⟨Z1122,(R (R Z4584 u100 100) u126 126),Z7266,Z1122⟩,⟨Z1819,(R Z5204 u84 84),Z1819,Z1819⟩,⟨(R u49 Z2528 49),(R Z5606 u126 126),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3762,(R (R Z6769 u4 4) u68 68),(R u65 Z447 65)⟩,⟨(R u29 Z1255 29),Z4926,Z7489,(R u29 Z1255 29)⟩,⟨(R u8 Z2040 8),(R Z5305 u126 126),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2770,(R (R Z5715 u100 100) u126 126),Z2770,Z2770⟩⟩,⟨⟨Z578,Z4148,(R (R Z6848 u4 4) u68 68),Z578⟩,⟨Z1415,(R (R Z5019 u100 100) u126 126),Z7820,Z1415⟩,⟨Z2224,(R (R Z5393 u84 84) u103 103),Z2224,Z2224⟩,⟨Z2946,(R (R Z5830 u103 103) u126 126),Z2946,Z2946⟩⟩,⟨⟨(R u8 Z797 8),Z4350,Z6977,(R u8 Z797 8)⟩,⟨(R u93 Z1531 93),Z5109,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2329,(R (R Z5487 u103 103) u127 127),Z2329,Z2329⟩,⟨(R u64 (R u60 Z3276 60) 64),Z6088,(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩⟩,⟨⟨⟨Z267,Z3620,(R (R Z6715 u4 4) u68 68),Z267⟩,⟨Z1149,(R (R Z4643 u103 103) u126 126),Z7346,Z1149⟩,⟨(R u109 Z1906 109),Z5230,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2578 49),(R Z5627 u103 103),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z499,Z3830,(R (R (R Z6789 u4 4) u68 68) u80 80),Z499⟩,⟨Z1335,(R Z4948 u84 84),Z7594,Z1335⟩,⟨(R u109 Z2122 109),(R (R Z5326 u84 84) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2809,(R Z5741 u126 126),Z2809,Z2809⟩⟩,⟨⟨(R (R Z617 u68 68) u80 80),(R Z4188 u127 127),(R (R Z6866 u4 4) u68 68),(R (R Z617 u68 68) u80 80)⟩,⟨(R u60 Z1433 60),Z5042,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u60 Z2245 60),(R (R Z5414 u84 84) u127 127),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3009 60),(R (R Z5862 u126 126) u127 127),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z932 u84 84),(R Z4415 u126 126),(R Z7053 u80 80),(R Z932 u84 84)⟩,⟨(R u93 Z1582 93),(R Z5130 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2364 109),(R Z5522 u100 100),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3395,(R Z6300 u80 80),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3465,Z6472,(R u65 Z24 65)⟩,⟨Z994,(R Z4507 u126 126),Z7095,Z994⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5159,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2466,(R (R Z5550 u100 100) u127 127),Z2466,Z2466⟩⟩,⟨⟨Z343,Z3680,(R (R Z6738 u4 4) u68 68),Z343⟩,⟨Z1197,(R Z4706 u127 127),(R Z7426 u80 80),Z1197⟩,⟨Z1966,(R Z5260 u103 103),Z1966,Z1966⟩,⟨(R u60 Z2646 60),(R Z5661 u126 126),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z542,Z4056,(R (R Z6815 u4 4) u68 68),Z542⟩,⟨Z1374,Z4972,Z7703,Z1374⟩,⟨Z2178,(R Z5354 u84 84),Z2178,Z2178⟩,⟨Z2853,(R Z5774 u100 100),Z2853,Z2853⟩⟩,⟨⟨Z724,(R Z4248 u126 126),(R Z6902 u80 80),Z724⟩,⟨(R u93 Z1486 93),(R Z5073 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2291 u124 124),Z5448,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R u64 (R u60 Z3064 60) 64),(R (R Z5982 u4 4) u68 68),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3533,Z6560,(R u65 Z67 65)⟩,⟨Z1091,(R Z4550 u127 127),Z7148,Z1091⟩,⟨(R Z1762 u100 100),(R Z5186 u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2513 113),(R Z5579 u126 126),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u8 Z373 8),Z3722,(R (R Z6755 u4 4) u68 68),(R u8 Z373 8)⟩,⟨(R u8 Z1221 8),Z4909,(R Z7455 u80 80),(R u8 Z1221 8)⟩,⟨Z1999,(R Z5286 u103 103),Z1999,Z1999⟩,⟨(R u113 Z2726 113),(R (R Z5685 u103 103) u126 126),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z561,Z4122,(R (R Z6834 u4 4) u68 68),Z561⟩,⟨Z1400,(R Z5000 u126 126),Z7774,Z1400⟩,⟨Z2210,(R (R Z5377 u84 84) u100 100),Z2210,Z2210⟩,⟨Z2889,(R Z5806 u127 127),Z2889,Z2889⟩⟩,⟨⟨Z781,(R (R Z4306 u84 84) u126 126),Z6954,Z781⟩,⟨(R u29 Z1502 29),Z5093,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2316 109),(R Z5469 u100 100),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 Z3216 64),(R (R Z6014 u4 4) u68 68),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3574,Z6662,(R u65 Z130 65)⟩,⟨Z1133,(R Z4591 u103 103),Z7290,Z1133⟩,⟨Z1824,(R Z5212 u100 100),Z1824,Z1824⟩,⟨(R u113 Z2550 113),(R Z5610 u100 100),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z471,Z3769,(R (R Z6775 u4 4) u68 68),Z471⟩,⟨(R u93 Z1292 93),Z4932,Z7509,(R u93 Z1292 93)⟩,⟨(R u8 Z2048 8),(R (R Z5312 u126 126) u127 127),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2779,(R Z5723 u126 126),Z2779,Z2779⟩⟩,⟨⟨(R Z587 u4 4),Z4156,(R (R Z6852 u4 4) u68 68),(R Z587 u4 4)⟩,⟨(R u60 Z1420 60),(R Z5027 u126 126),Z7837,(R u60 Z1420 60)⟩,⟨Z2231,(R Z5398 u84 84),Z2231,Z2231⟩,⟨(R u60 Z2959 60),(R (R (R Z5837 u103 103) u126 126) u127 127),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4364 u126 126),Z6989,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1554 29),(R Z5114 u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2333 45),(R Z5497 u126 126),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 Z3280 64),Z6115,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨Z290,Z3639,(R (R Z6719 u4 4) u68 68),Z290⟩,⟨Z1158,Z4659,Z7375,Z1158⟩,⟨Z1937,Z5236,Z1937,Z1937⟩,⟨(R u49 Z2589 49),Z5633,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z503,Z3868,(R (R Z6794 u4 4) u68 68),Z503⟩,⟨Z1345,Z4953,Z7635,Z1345⟩,⟨Z2151,(R (R Z5332 u84 84) u103 103),Z2151,Z2151⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z5748 u126 126),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4200,(R (R Z6871 u4 4) u68 68),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1451,(R Z5049 u126 126),Z1451,Z1451⟩,⟨Z2249,Z5422,Z2249,Z2249⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z5871 u126 126) u127 127),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z941,Z4426,Z7066,Z941⟩,⟨Z1606,Z5139,Z1606,Z1606⟩,⟨(R u45 Z2385 45),Z5527,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3432,(R Z6320 u80 80),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3500,Z6488,(R u65 Z28 65)⟩,⟨Z1002,(R Z4515 u100 100),Z7109,Z1002⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5164 u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z5558 u127 127),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3686,(R (R Z6742 u4 4) u68 68),(R (R Z350 u72 72) u103 103)⟩,⟨Z1201,(R Z4715 u126 126),(R Z7434 u80 80),Z1201⟩,⟨Z1971,(R Z5266 u126 126),Z1971,Z1971⟩,⟨(R (R Z2675 u100 100) u124 124),(R Z5668 u100 100),(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩⟩,⟨⟨Z546,Z4074,(R (R Z6820 u4 4) u68 68),Z546⟩,⟨Z1382,(R Z4978 u127 127),Z7720,Z1382⟩,⟨Z2183,(R (R Z5362 u84 84) u127 127),Z2183,Z2183⟩,⟨(R u64 Z2857 64),(R (R Z5781 u100 100) u126 126),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z747,(R Z4254 u84 84),(R Z6932 u80 80),Z747⟩,⟨(R u93 Z1490 93),(R (R Z5078 u84 84) u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2297 45),Z5455,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3068 60),(R (R Z5990 u4 4) u68 68),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3540,Z6590,(R u65 Z71 65)⟩,⟨Z1107,(R Z4556 u100 100),Z7159,Z1107⟩,⟨Z1788,(R Z5193 u84 84),Z1788,Z1788⟩,⟨(R u113 Z2517 113),(R (R Z5586 u126 126) u127 127),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u8 Z377 8),Z3737,(R (R Z6759 u4 4) u68 68),(R u8 Z377 8)⟩,⟨Z1236,(R Z4913 u103 103),(R Z7462 u80 80),Z1236⟩,⟨Z2030,(R (R Z5291 u103 103) u127 127),Z2030,Z2030⟩,⟨Z2749,Z5694,Z2749,Z2749⟩⟩,⟨⟨Z565,(R Z4128 u84 84),(R (R Z6839 u4 4) u68 68),Z565⟩,⟨Z1406,Z5008,Z7787,Z1406⟩,⟨Z2214,(R (R Z5382 u84 84) u103 103),Z2214,Z2214⟩,⟨Z2893,(R Z5813 u127 127),Z2893,Z2893⟩⟩,⟨⟨(R u8 Z785 8),(R (R Z4311 u84 84) u127 127),Z6961,(R u8 Z785 8)⟩,⟨(R u29 Z1506 29),(R Z5100 u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2320 109),Z5474,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 Z3267 64),(R (R Z6022 u4 4) u68 68),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3589,Z6680,(R u65 Z227 65)⟩,⟨Z1140,(R Z4615 u126 126),(R Z7304 u80 80),Z1140⟩,⟨Z1832,(R Z5220 u126 126),Z1832,Z1832⟩,⟨(R u113 Z2554 113),(R (R Z5615 u100 100) u126 126),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z486,Z3795,(R (R (R Z6781 u4 4) u68 68) u80 80),Z486⟩,⟨Z1309,(R Z4937 u84 84),Z7547,Z1309⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R Z5317 u84 84) u100 100),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨(R Z2785 u126 126),(R Z5728 u103 103),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z594,Z4168,(R (R Z6857 u4 4) u68 68),Z594⟩,⟨Z1425,(R Z5031 u103 103),Z1425,Z1425⟩,⟨Z2237,(R Z5403 u84 84),Z2237,Z2237⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z5846 u127 127),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z894,Z4379,Z7011,Z894⟩,⟨(R u29 Z1564 29),(R Z5119 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2337 45),(R (R Z5508 u126 126) u127 127),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3318,Z6148,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z294 u72 72),Z3649,(R (R Z6723 u4 4) u68 68),(R Z294 u72 72)⟩,⟨Z1172,(R Z4671 u127 127),(R Z7399 u80 80),Z1172⟩,⟨Z1946,(R Z5245 u126 126),Z1946,Z1946⟩,⟨(R u113 Z2603 113),(R Z5642 u127 127),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z508,Z3879,(R (R Z6799 u4 4) u68 68),Z508⟩,⟨Z1351,(R Z4958 u103 103),Z7653,Z1351⟩,⟨Z2158,(R Z5336 u84 84),Z2158,Z2158⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z5754 u100 100),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z682,Z4207,(R (R Z6876 u4 4) u68 68),Z682⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5056 u126 126) u127 127),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u60 Z2254 60),Z5427,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z5960 u4 4) u68 68),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z962,Z4450,(R Z7071 u80 80),Z962⟩,⟨(R u64 Z1626 64),Z5144,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u45 Z2395 45),(R Z5534 u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3437,Z6351,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3508,Z6512,(R u65 Z32 65)⟩,⟨(R Z1015 u4 4),(R Z4523 u103 103),Z7114,(R Z1015 u4 4)⟩,⟨Z1735,(R (R Z5171 u103 103) u127 127),Z1735,Z1735⟩,⟨(R u49 Z2505 49),(R Z5562 u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u8 Z356 8),Z3708,(R (R Z6746 u4 4) u68 68),(R u8 Z356 8)⟩,⟨(R u8 Z1207 8),(R (R Z4730 u126 126) u127 127),(R Z7440 u80 80),(R u8 Z1207 8)⟩,⟨Z1975,(R Z5273 u100 100),Z1975,Z1975⟩,⟨(R (R (R Z2679 u84 84) u100 100) u124 124),Z5673,(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R (R Z2679 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z551,(R Z4084 u100 100),(R (R Z6824 u4 4) u68 68),Z551⟩,⟨Z1388,Z4986,Z7735,Z1388⟩,⟨Z2187,(R Z5368 u84 84),Z2187,Z2187⟩,⟨Z2873,(R (R (R Z5788 u100 100) u126 126) u127 127),Z2873,Z2873⟩⟩,⟨⟨Z768,(R Z4262 u84 84),(R Z6938 u80 80),Z768⟩,⟨(R u93 Z1494 93),(R Z5082 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2302 45),Z5460,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u60 Z3072 60),(R (R Z5998 u4 4) u68 68),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3546,Z6624,(R u1 Z101 1)⟩,⟨Z1116,(R Z4564 u100 100),Z7170,Z1116⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5199 u84 84),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2522,(R Z5596 u126 126),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z434 65),Z3756,(R (R Z6765 u4 4) u68 68),(R u65 Z434 65)⟩,⟨(R Z1251 u72 72),(R Z4920 u127 127),(R Z7471 u80 80),(R Z1251 u72 72)⟩,⟨(R u8 Z2034 8),(R Z5297 u127 127),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2756,(R Z5701 u127 127),Z2756,Z2756⟩⟩,⟨⟨Z571,Z4138,(R (R Z6843 u4 4) u68 68),Z571⟩,⟨Z1410,(R (R Z5013 u100 100) u103 103),Z7813,Z1410⟩,⟨Z2219,(R (R Z5388 u84 84) u126 126),Z2219,Z2219⟩,⟨(R u113 Z2933 113),(R (R Z5822 u103 103) u127 127),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u8 Z791 8),Z4322,Z6973,(R u8 Z791 8)⟩,⟨(R u29 Z1510 29),Z5104,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2324 109),(R Z5480 u127 127),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 (R u60 Z3271 60) 64),(R Z6044 u80 80),(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩⟩,⟨⟨⟨Z247,Z3595,Z6702,Z247⟩,⟨Z1145,(R Z4630 u103 103),Z7330,Z1145⟩,⟨(R Z1844 u4 4),Z5226,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u113 Z2558 113),Z5620,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z492,Z3817,(R (R (R Z6785 u4 4) u68 68) u80 80),Z492⟩,⟨Z1328,(R Z4941 u84 84),Z7576,Z1328⟩,⟨(R u109 Z2110 109),(R Z5321 u84 84),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2796,Z5733,Z2796,Z2796⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R Z4183 u126 126),(R (R Z6861 u4 4) u68 68),(R (R Z612 u68 68) u80 80)⟩,⟨(R u60 Z1429 60),Z5036,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2241,(R Z5408 u84 84),Z2241,Z2241⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z5855 u126 126),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z927,Z4402,Z7024,Z927⟩,⟨(R u29 Z1568 29),(R Z5126 u127 127),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2357 109),Z5515,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3339,Z6212,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z298,Z3654,(R (R Z6727 u4 4) u68 68),Z298⟩,⟨Z1179,(R Z4688 u126 126),(R Z7409 u80 80),Z1179⟩,⟨Z1954,(R Z5250 u103 103),Z1954,Z1954⟩,⟨(R u113 Z2613 113),(R Z5649 u127 127),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z512,Z3883,(R (R Z6804 u4 4) u68 68),Z512⟩,⟨Z1356,(R Z4964 u126 126),Z7668,Z1356⟩,⟨Z2164,(R Z5341 u84 84),Z2164,Z2164⟩,⟨(R u64 Z2842 64),(R (R Z5760 u100 100) u127 127),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z695,Z4219,Z6888,Z695⟩,⟨(R u29 Z1469 29),Z5062,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u60 Z2258 60),Z5434,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u60 Z3055 60),(R (R Z5968 u4 4) u68 68),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z982,(R Z4466 u127 127),(R Z7076 u80 80),Z982⟩,⟨(R Z1653 u80 80),(R (R Z5149 u100 100) u103 103),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u109 Z2409 109),(R Z5540 u126 126),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3454,Z6389,Z3454,Z3454⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36824 ok36824)
