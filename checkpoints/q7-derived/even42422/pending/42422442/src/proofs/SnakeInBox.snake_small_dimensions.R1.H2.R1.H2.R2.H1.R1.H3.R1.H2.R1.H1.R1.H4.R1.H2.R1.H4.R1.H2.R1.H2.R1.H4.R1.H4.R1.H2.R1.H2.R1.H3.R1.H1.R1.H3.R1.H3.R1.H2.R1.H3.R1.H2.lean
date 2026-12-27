import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s40546 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139654084690112) (lf 1107963581578412046) (lf 57349)) (node (lf 3154485291) (lf 1135012670153392192) (lf 3154485291) (lf 3154485291)) (node (lf 565315) (lf 9371909855430677545006) (lf 565315) (lf 565315)) (node (lf 6375989279) (lf 137998642249748) (lf 6375989279) (lf 6375989279))) (node (node (lf 24740957888523) (lf 3375425) (lf 7231871364596804927524) (lf 24740957888523)) (node (lf 8781505959233624260750) (lf 7895918118056491204636) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 972888033719779464) (lf 8265105215404137693238) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7986798631) (lf 1130522266074546232) (lf 7986798631) (lf 7986798631))) (node (node (lf 117110136283269) (lf 3342709) (lf 9076626843361478115376) (lf 117110136283269)) (node (lf 31339772796967) (lf 7084333437505344225310) (lf 31339772796967) (lf 31339772796967)) (node (lf 48933972369429) (lf 8265096220299510841420) (lf 48933972369429) (lf 48933972369429)) (node (lf 69826438291535) (lf 7969822176946659196936) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14966841503) (lf 783720904101576748) (lf 14966841503) (lf 14966841503)) (node (lf 2056371) (lf 9371810775139363586092) (lf 2056371) (lf 2056371)) (node (lf 6510288981) (lf 1130481580922486792) (lf 6510288981) (lf 6510288981)) (node (lf 9298262528114529304756) (lf 9076626823570268815372) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1409359877) (lf 3457297) (lf 9002758786880050085908) (lf 1409359877)) (node (lf 90671650296583557193433100) (lf 1080976068271767619) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 117111478853765) (lf 7822284277342989189172) (lf 117111478853765) (lf 117111478853765)) (node (lf 876645) (lf 1130537656955863062) (lf 876645) (lf 876645))) (node (node (lf 7527046286980775231620) (lf 3342663) (lf 7305739405685070168100) (lf 7527046286980775231620)) (node (lf 16174686383) (lf 7084360458003596869660) (lf 16174686383) (lf 16174686383)) (node (lf 130305886871749) (lf 918839882334961728) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449960491) (lf 1062958374113345606) (lf 7449960491) (lf 7449960491))) (node (node (lf 100066162565266) (lf 3383707) (lf 1071953475720249392) (lf 100066162565266)) (node (lf 101717107957911) (lf 864777995108745246) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704470319253) (lf 1135023662652096590) (lf 134704470319253) (lf 134704470319253)) (node (lf 1144046262788341934) (lf 6789041407241773760524) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1351843) (lf 1135001675037114412) (lf 1351843) (lf 1351843)) (node (lf 12953559221) (lf 1135001672419491884) (lf 12953559221) (lf 12953559221)) (node (lf 778323) (lf 1130538755527983112) (lf 778323) (lf 778323)) (node (lf 140204310192311) (lf 666610817155891214) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 11074183301) (lf 3490079) (lf 9076897043945958047764) (lf 11074183301)) (node (lf 8707655931444491223180) (lf 138549404860494) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1035945575462789314) (lf 8265096207105371308084) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1925315) (lf 1130538757407031332) (lf 1925315) (lf 1925315))) (node (node (lf 122893) (lf 3490139) (lf 8707755005684329529380) (lf 122893)) (node (lf 64324987412517) (lf 7822338307344378200092) (lf 64324987412517) (lf 64324987412517)) (node (lf 5302181903) (lf 9371954901322555981888) (lf 5302181903) (lf 5302181903)) (node (lf 110016824881924623630630988) (lf 1130537662727225452) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1261056277933637652) (lf 85767142006812) (lf 8781541992974418231352) (lf 1261056277933637652)) (node (lf 9076653869361651925142) (lf 117658348077086) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426915254343) (lf 9371909876321398472788) (lf 65426915254343) (lf 65426915254343)) (node (lf 16175177905) (lf 7305586270103599759372) (lf 16175177905) (lf 16175177905))) (node (node (lf 125906229502117) (lf 954862087988478004) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228309039) (lf 9372080991117006307372) (lf 4228309039) (lf 4228309039)) (node (lf 2056395) (lf 137998105378828) (lf 2056395) (lf 2056395)) (node (lf 2072701) (lf 8707601871202370748430) (lf 2072701) (lf 2072701)))) (node (node (node (lf 598025) (lf 3359023) (lf 7969786155846221561878) (lf 598025)) (node (lf 97318524510351) (lf 1135030262339436640) (lf 97318524510351) (lf 97318524510351)) (node (lf 5973286981) (lf 105565330604086) (lf 5973286981) (lf 5973286981)) (node (lf 16443613413) (lf 1130504673351368752) (lf 16443613413) (lf 16443613413))) (node (node (lf 14161436819) (lf 3211625) (lf 9002803832771928522790) (lf 14161436819)) (node (lf 103916265447589) (lf 9371909845535072895004) (lf 103916265447589) (lf 103916265447589)) (node (lf 794697) (lf 116561655005256) (lf 794697) (lf 794697)) (node (lf 130307497500845) (lf 6493920521460625080328) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10537312397) (lf 900809546275553310) (lf 972885278631592004) (lf 10537312397)) (node (lf 499755) (lf 7527082324569524437036) (lf 499755) (lf 499755)) (node (lf 118211661586583) (lf 139652339056726) (lf 118211661586583) (lf 118211661586583)) (node (lf 64329148440629) (lf 6789194529629104635916) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 12416508069) (lf 12214362166) (lf 12416508069) (lf 12416508069)) (node (lf 9371810785588483047582) (lf 900815588220796974) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101304989) (lf 1130512367651176462) (lf 15101304989) (lf 15101304989)) (node (lf 140204310388959) (lf 7305739393590442262542) (lf 140204310388959) (lf 140204310388959))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 7969669061156398088212) (lf 77978150488493595035746308)) (node (lf 11611234443) (lf 109962102161480) (lf 11611234443) (lf 11611234443)) (node (lf 1614019) (lf 9371954891426951331886) (lf 1614019) (lf 1614019)) (node (lf 15101321375) (lf 1130538756333289492) (lf 15101321375) (lf 15101321375))) (node (node (lf 42334217805837) (lf 3506497) (lf 8707610890496253411364) (lf 42334217805837)) (node (lf 62125695688749) (lf 7822194192156302082076) (lf 62125695688749) (lf 62125695688749)) (node (lf 5302231115) (lf 8855446061760190873654) (lf 5302231115) (lf 5302231115)) (node (lf 16040911015) (lf 1098979471933243419) (lf 16040911015) (lf 16040911015))) (node (node (lf 954862087049461892) (lf 3342711) (lf 8781532981377116962864) (lf 954862087049461892)) (node (lf 30239992635415) (lf 95668115193886) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327403610181) (lf 9371909871923351961676) (lf 64327403610181) (lf 64327403610181)) (node (lf 110620845065368920025317422) (lf 7969876220142187741192) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 15101075615) (lf 864785690951942188) (lf 15101075615) (lf 15101075615)) (node (lf 9224227824150015983770) (lf 109962706092076) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 123709622509781) (lf 1130494775062216712) (lf 123709622509781) (lf 123709622509781)) (node (lf 69826975260727) (lf 8781541968785162420236) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 2483134469) (lf 3408153) (lf 792714905257377812) (lf 2483134469)) (node (lf 97318390292621) (lf 1135019267223158860) (lf 97318390292621) (lf 97318390292621)) (node (lf 8412670172896167502018) (lf 7896107282434980642868) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942147) (lf 792723704772952100) (lf 942147) (lf 942147))) (node (node (lf 3154370575) (lf 3375445) (lf 8781478931584518651940) (lf 3154370575)) (node (lf 132504104607917) (lf 9371756723147742019612) (lf 132504104607917) (lf 132504104607917)) (node (lf 121509793800333) (lf 954868679756595264) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726059) (lf 1130538759688732742) (lf 15906726059) (lf 15906726059))) (node (node (lf 963870386419851410) (lf 3506559) (lf 9003074054247129382960) (lf 963870386419851410)) (node (lf 101717107859607) (lf 109961766567966) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311307415701) (lf 1144031961552699470) (lf 119311307415701) (lf 119311307415701)) (node (lf 7584211053) (lf 8781289767206029213708) (lf 7584211053) (lf 7584211053))) (node (node (lf 1351717) (lf 95668451000366) (lf 1351717) (lf 1351717)) (node (lf 12685058221) (lf 9298113870836938735660) (lf 12685058221) (lf 12685058221)) (node (lf 1827037) (lf 1130485979237498892) (lf 1827037) (lf 1827037)) (node (lf 1144050111280234678) (lf 6124994650483552600078) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 1543577607) (lf 3260709) (lf 7231862349700968775702) (lf 1543577607)) (node (lf 1433647) (lf 14228414548) (lf 1433647) (lf 1433647)) (node (lf 126458200121538) (lf 9371909858729212428340) (lf 126458200121538) (lf 126458200121538)) (node (lf 8929278100447367282850) (lf 1130511269750145062) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 3288440841) (lf 3408225) (lf 972867686445547556) (lf 3288440841)) (node (lf 64324987297813) (lf 9371864809538799108124) (lf 64324987297813) (lf 64324987297813)) (node (lf 100949364644899552838074382) (lf 9372081002112122585152) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057873069) (lf 5239505895649074839560) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 253979) (lf 1080953531236483100) (lf 8707836081472738623544) (lf 253979)) (node (lf 1515577) (lf 9371954882630858309662) (lf 1515577) (lf 1515577)) (node (lf 65426780905495) (lf 9371954912317672259668) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986896947) (lf 6125057699778824273932) (lf 7986896947) (lf 7986896947))) (node (node (lf 30239724199943) (lf 12080930868) (lf 30239724199943) (lf 30239724199943)) (node (lf 8523341871) (lf 7084369475098456277038) (lf 8523341871) (lf 8523341871)) (node (lf 6510321749) (lf 1130537656284774412) (lf 6510321749) (lf 6510321749)) (node (lf 14020088513050138345532) (lf 7969741115451901263886) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1006739467) (lf 3391797) (lf 7231952421693516349462) (lf 1006739467)) (node (lf 96218744414351) (lf 16107044899) (lf 96218744414351) (lf 96218744414351)) (node (lf 48933166948361) (lf 109963377180726) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547813) (lf 1130512369932877872) (lf 16443547813) (lf 16443547813))) (node (node (lf 3557007381) (lf 3178861) (lf 7969885243834116915238) (lf 3557007381)) (node (lf 134702591025317) (lf 131951865233436) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728595) (lf 8855446071655795523656) (lf 1728595) (lf 1728595)) (node (lf 8855504637150434525356) (lf 6493929528659879837704) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14832345229) (lf 954849988058832926) (lf 9076770970644182138950) (lf 14832345229)) (node (lf 516139) (lf 9297969755648862617644) (lf 516139) (lf 516139)) (node (lf 135804116066455) (lf 138553498501216) (lf 135804116066455) (lf 135804116066455)) (node (lf 13724904574675183108148) (lf 792710507210866700) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12416508041) (lf 900825483422752832) (lf 12416508041) (lf 12416508041)) (node (lf 1441187619047702584) (lf 7896125293534955274286) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16980353229) (lf 1071941932995690510) (lf 16980353229) (lf 16980353229)) (node (lf 17114833089) (lf 9002839848374808018958) (lf 17114833089) (lf 17114833089))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 7231862348601457147924) (lf 1597573)) (node (lf 15771984011) (lf 13423108168) (lf 15771984011) (lf 15771984011)) (node (lf 1613893) (lf 7084369478396991160372) (lf 1613893) (lf 1613893)) (node (lf 1144037465621446814) (lf 1130500273559961622) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 95118293049477) (lf 3195205) (lf 7305703376888051138596) (lf 95118293049477)) (node (lf 4362477613) (lf 9297933718055750565916) (lf 4362477613) (lf 4362477613)) (node (lf 1053954476615417994) (lf 131953610063926) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1108016365720617126) (lf 1130522266879852612) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 3691241495) (lf 3375485) (lf 8707755012281399296048) (lf 3691241495)) (node (lf 65424633159703) (lf 98966650126366) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135043605) (lf 9371954907919625748556) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192058031) (lf 972852293282758664) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 123158188507292) (lf 954857689941966892) (lf 123158188507292) (lf 123158188507292)) (node (lf 4362575901) (lf 8855355984270085161004) (lf 4362575901) (lf 4362575901)) (node (lf 123159866687700) (lf 1130511267736879112) (lf 123159866687700) (lf 123159866687700)) (node (lf 13798732086116386258998) (lf 9076861010750892507148) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 4630814725) (lf 3440925) (lf 9076590799171296296980) (lf 4630814725)) (node (lf 97318390243469) (lf 117653516173379) (lf 97318390243469) (lf 97318390243469)) (node (lf 8412670172895966150788) (lf 7822338320538517733428) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990885) (lf 891802896575283236) (lf 1990885) (lf 1990885))) (node (node (lf 96217938911371) (lf 3359063) (lf 7969876235535350530084) (lf 96217938911371)) (node (lf 12282405043) (lf 100066027552796) (lf 12282405043) (lf 12282405043)) (node (lf 990904631520952460) (lf 8265096213702441074752) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9224444023324234301610) (lf 1130537661385048152) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3825393673) (lf 734173611149213724) (lf 9076897059339120836656) (lf 3825393673)) (node (lf 135801968418983) (lf 963857187447881758) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704470204565) (lf 1144037459110920270) (lf 134704470204565) (lf 134704470204565)) (node (lf 7584210993) (lf 6789068428839538032652) (lf 7584210993) (lf 7584210993))) (node (node (lf 10773348927598900822020) (lf 11678277678) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16980091053) (lf 9371909854331165917228) (lf 16980091053) (lf 16980091053)) (node (lf 1810587) (lf 1130500272888872972) (lf 1810587) (lf 1810587)) (node (lf 2056315) (lf 8781325797102559870990) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2617368583) (lf 3211559) (lf 8781388851895389683734) (lf 2617368583)) (node (lf 61026184060943) (lf 1080981569252753494) (lf 61026184060943) (lf 61026184060943)) (node (lf 57729259987013) (lf 131953475846196) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258181) (lf 1062940781927301158) (lf 7047258181) (lf 7047258181))) (node (node (lf 1225005487863463944) (lf 3539297) (lf 1071946878650482724) (lf 1225005487863463944)) (node (lf 93091568007182266614972436) (lf 10469621788) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 647241) (lf 112163608428616) (lf 647241) (lf 647241)) (node (lf 139104396091621) (lf 6789032397843495747592) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1269907) (lf 1134992876326379548) (lf 1098979471933636664) (lf 1269907)) (node (lf 4362543157) (lf 9372080983420424912926) (lf 4362543157) (lf 4362543157)) (node (lf 103367511432038939215052822) (lf 138552693194836) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16443662515) (lf 7305649320498383061004) (lf 16443662515) (lf 16443662515))) (node (node (lf 10847144912192639614982) (lf 1144013269854871604) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12953575583) (lf 100067235512366) (lf 12953575583) (lf 12953575583)) (node (lf 8389369941) (lf 738668412469018638) (lf 8389369941) (lf 8389369941)) (node (lf 9335178535360133824700) (lf 7231916388498450808846) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11476770955) (lf 3424567) (lf 9002839852772854530070) (lf 11476770955)) (node (lf 131404458746023) (lf 1144046257687216240) (lf 131404458746023) (lf 131404458746023)) (node (lf 7047028745) (lf 112162400469046) (lf 7047028745) (lf 7047028745)) (node (lf 7449944167) (lf 138000521297968) (lf 7449944167) (lf 7449944167))) (node (node (lf 46732801187861) (lf 3211631) (lf 9076861025044543668262) (lf 46732801187861)) (node (lf 134702322458773) (lf 9372080982320913285148) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309199059) (lf 9298239987019668127816) (lf 16309199059) (lf 16309199059)) (node (lf 1957999) (lf 6493992579054663139336) (lf 1957999) (lf 1957999))) (node (node (lf 10551960965571011592206) (lf 1080950779504255006) (lf 1071975465952804952) (lf 10551960965571011592206)) (node (lf 1548459) (lf 8264961094718503436332) (lf 1548459) (lf 1548459)) (node (lf 9076770979996205891734) (lf 139654083887216) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104664461525) (lf 9076590794773249785868) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12416589961) (lf 954868679756505152) (lf 12416589961) (lf 12416589961)) (node (lf 12953575609) (lf 1080959575597367342) (lf 12953575609) (lf 12953575609)) (node (lf 6510338135) (lf 1130493676355878932) (lf 6510338135) (lf 6510338135)) (node (lf 16980517089) (lf 8781532962685419290638) (lf 16980517089) (lf 16980517089))))) (node (node (node (node (lf 1335443) (lf 3514795) (lf 9076536755975767752724) (lf 1335443)) (node (lf 26941055082509) (lf 1144024264971190339) (lf 26941055082509) (lf 26941055082509)) (node (lf 117111747322053) (lf 8855256909476329340980) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843423) (lf 1130522263792844822) (lf 1843423) (lf 1843423))) (node (node (lf 774704907278172292) (lf 3162439) (lf 8781442902787499622436) (lf 774704907278172292)) (node (lf 11879702701) (lf 7822203199355556839452) (lf 11879702701) (lf 11879702701)) (node (lf 7315497029) (lf 900825483825446976) (lf 7315497029) (lf 7315497029)) (node (lf 1621353597059760200) (lf 1130537660042870852) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 100615985488019) (lf 3473789) (lf 8707836077074692112432) (lf 100615985488019)) (node (lf 93696104703966975552176150) (lf 8855256897381701435422) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704738771155) (lf 963886874261880910) (lf 134704738771155) (lf 134704738771155)) (node (lf 1144046262788374758) (lf 9076861008551869251592) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 303139) (lf 1080958479508570156) (lf 303139) (lf 303139)) (node (lf 8389107765) (lf 954857684640317484) (lf 8389107765) (lf 8389107765)) (node (lf 778333) (lf 1062934733338279944) (lf 778333) (lf 778333)) (node (lf 140204310421687) (lf 6493920524759159963662) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 13221568645) (lf 3359007) (lf 9002893894868871446548) (lf 13221568645)) (node (lf 130304812884133) (lf 639011) (lf 130304812884133) (lf 130304812884133)) (node (lf 98531217785703672605851654) (lf 9371864822732938641460) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990887) (lf 137999715991588) (lf 1990887) (lf 1990887))) (node (node (lf 11678236815) (lf 3359067) (lf 9002893903664964468772) (lf 11678236815)) (node (lf 16308953267) (lf 7527172387765978988572) (lf 16308953267) (lf 16308953267)) (node (lf 1062970472097415308) (lf 9371909865326282195008) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 68727060930637) (lf 138004682096744) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5972860937) (lf 864780749122306076) (lf 9002893914660080746552) (lf 5972860937)) (node (lf 135802505322647) (lf 1144001175227056158) (lf 135802505322647) (lf 135802505322647)) (node (lf 9002984002601856041108) (lf 16912449614) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7584161841) (lf 9076464693983683182604) (lf 7584161841) (lf 7584161841))) (node (node (lf 12148056197) (lf 819754099167117364) (lf 12148056197) (lf 12148056197)) (node (lf 4362592311) (lf 9371954890327439704108) (lf 4362592311) (lf 4362592311)) (node (lf 1826971) (lf 1130511268005314572) (lf 1826971) (lf 1826971)) (node (lf 2072827) (lf 7231862345302922264590) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4765048839) (lf 3326247) (lf 8781397859094644441110) (lf 4765048839)) (node (lf 91277957943850287122169894) (lf 1080987068958376032) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 4899528713) (lf 139650057355316) (lf 4899528713) (lf 4899528713)) (node (lf 7315693605) (lf 1130538757541249062) (lf 7315693605) (lf 7315693605))) (node (node (lf 12013707411) (lf 3260771) (lf 6789194543922755797030) (lf 12013707411)) (node (lf 134702591025331) (lf 9298113862040845713436) (lf 134702591025331) (lf 134702591025331)) (node (lf 630857) (lf 13422411848) (lf 630857) (lf 630857)) (node (lf 139104396091565) (lf 6493893499862860808200) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10478164980977407000588) (lf 783715955963707422) (lf 9076897063737167347768) (lf 10478164980977407000588)) (node (lf 12953526453) (lf 8264925065921484406828) (lf 12953526453) (lf 12953526453)) (node (lf 135804250415303) (lf 9298167937122211463254) (lf 135804250415303) (lf 135804250415303)) (node (lf 9224480056519836713138) (lf 9002749775282748817420) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15503646887) (lf 1008906383028650038) (lf 15503646887) (lf 15503646887)) (node (lf 17114325175) (lf 7822284274044454305838) (lf 17114325175) (lf 17114325175)) (node (lf 8389369885) (lf 1130500273023090702) (lf 8389369885) (lf 8389369885)) (node (lf 14093884496544902398014) (lf 8707655914397899292686) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13624500363) (lf 3440955) (lf 891795196571336726) (lf 13624500363)) (node (lf 8781505959783715651750) (lf 17046986878) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119310502125705) (lf 1080963973643878454) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986864231) (lf 1107982275759226928) (lf 7986864231) (lf 7986864231))) (node (node (lf 117110136283283) (lf 3424627) (lf 828759095439196208) (lf 117110136283283)) (node (lf 9002839869819446395028) (lf 7895981169550786134046) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309182611) (lf 9372081006510169096264) (lf 16309182611) (lf 16309182611)) (node (lf 62129856700463) (lf 7969786148149640167432) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12819095703) (lf 1134996726899245086) (lf 1108015258624950376) (lf 12819095703)) (node (lf 1564843) (lf 7822284272944942678060) (lf 1564843) (lf 1564843)) (node (lf 53332287348821) (lf 138004682096667) (lf 53332287348821) (lf 53332287348821)) (node (lf 1135041812513980628) (lf 828739304229896204) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 101166211170440) (lf 1080969474624847936) (lf 101166211170440) (lf 101166211170440)) (node (lf 12953526449) (lf 116559910174766) (lf 12953526449) (lf 12953526449)) (node (lf 6376054863) (lf 1130504671472320532) (lf 6376054863) (lf 6376054863)) (node (lf 139654890127584) (lf 972855591817641998) (lf 139654890127584) (lf 139654890127584)))))) (node (node (node (node (node (lf 548869) (lf 138554573062336) (lf 9076861011850404134926) (lf 548869)) (node (lf 7181017131) (lf 1135012667535679552) (lf 7181017131) (lf 7181017131)) (node (lf 581699) (lf 8855446057362144362542) (lf 581699) (lf 581699)) (node (lf 8523603999) (lf 1130533258775068692) (lf 8523603999) (lf 8523603999))) (node (node (lf 3020136461) (lf 3408193) (lf 7305658340891777351716) (lf 3020136461)) (node (lf 1450033) (lf 6420241642551826022428) (lf 1450033) (lf 1450033)) (node (lf 118760746303624) (lf 8855401025763917086774) (lf 118760746303624) (lf 118760746303624)) (node (lf 6912794663) (lf 138001058168888) (lf 6912794663) (lf 6912794663))) (node (node (lf 810733704834072708) (lf 3162487) (lf 7305793455477668479024) (lf 810733704834072708)) (node (lf 31339772698647) (lf 7895990176750040891422) (lf 31339772698647) (lf 31339772698647)) (node (lf 46734814781461) (lf 116561923440716) (lf 46734814781461) (lf 46734814781461)) (node (lf 69826438291503) (lf 828737105206640648) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 8191210140077751713934) (lf 810742501865848876) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1400987) (lf 7527172396562072010796) (lf 1400987) (lf 1400987)) (node (lf 5973385289) (lf 1130484879457419272) (lf 5973385289) (lf 5973385289)) (node (lf 1135041811574325428) (lf 7969876222341210996748) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 2483101701) (lf 3424531) (lf 6789194534027151147028) (lf 2483101701)) (node (lf 90673421238059478307651620) (lf 13691543628) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 125907571875973) (lf 8265006135112823734324) (lf 125907571875973) (lf 125907571875973)) (node (lf 942181) (lf 1130538756467507222) (lf 942181) (lf 942181))) (node (node (lf 918828892453707908) (lf 3440975) (lf 7969822192339821985828) (lf 918828892453707908)) (node (lf 132504104607919) (lf 7527082315773431414812) (lf 132504104607919) (lf 132504104607919)) (node (lf 112713566560397) (lf 8265060184905422045248) (lf 112713566560397) (lf 112713566560397)) (node (lf 7181262891) (lf 1130533262130511942) (lf 7181262891) (lf 7181262891))) (node (node (lf 117658348609682) (lf 3408255) (lf 1098975073887125552) (lf 117658348609682)) (node (lf 135802102669491) (lf 105563719991326) (lf 135802102669491) (lf 135802102669491)) (node (lf 134705007239381) (lf 1144030862041055310) (lf 134705007239381) (lf 134705007239381)) (node (lf 1144045712696983726) (lf 7305550241306580729868) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1368227) (lf 1144008874291871788) (lf 1368227) (lf 1368227)) (node (lf 12953559213) (lf 8265096202707324796972) (lf 12953559213) (lf 12953559213)) (node (lf 1007711) (lf 698136016963354636) (lf 1007711) (lf 1007711)) (node (lf 135805189939383) (lf 8781316789903305113614) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 13221666949) (lf 3522847) (lf 6125057705276382412822) (lf 13221666949)) (node (lf 8707709976289488486540) (lf 139648916504654) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 117661167575234) (lf 116560312827956) (lf 117661167575234) (lf 117661167575234)) (node (lf 1925283) (lf 792724804284579878) (lf 1925283) (lf 1925283))) (node (node (lf 3288457225) (lf 3539291) (lf 8781541981979301953572) (lf 3288457225)) (node (lf 31339638464533) (lf 7896125283639350624284) (lf 31339638464533) (lf 31339638464533)) (node (lf 7449731087) (lf 131954281152576) (lf 7449731087) (lf 7449731087)) (node (lf 110016382146554406048989228) (lf 1130537662861443182) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1261056277933637640) (lf 954852741669879836) (lf 9002902921859335503928) (lf 1261056277933637640)) (node (lf 9076626847213796245654) (lf 9371909846634584522782) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106488855) (lf 8855446078252865290324) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507124990128) (lf 7969669056758351577100) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 125906229436549) (lf 963869287243235380) (lf 125906229436549) (lf 125906229436549)) (node (lf 4228309023) (lf 7379508373079091216430) (lf 4228309023) (lf 4228309023)) (node (lf 1663131) (lf 1062934733606715404) (lf 1663131) (lf 1663131)) (node (lf 14020088513050675347548) (lf 8781388847497343172622) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13490004101) (lf 3457327) (lf 792716004769005590) (lf 13490004101)) (node (lf 131403519221931) (lf 1135030264486920288) (lf 131403519221931) (lf 131403519221931)) (node (lf 7047028805) (lf 9371810780636921724982) (lf 7047028805) (lf 7047028805)) (node (lf 15906676933) (lf 882802294390292528) (lf 15906676933) (lf 15906676933))) (node (node (lf 7748434236364146507923) (lf 3260777) (lf 7969822193439333613606) (lf 7748434236364146507923)) (node (lf 103916265447573) (lf 8855446047466539712540) (lf 103916265447573) (lf 103916265447573)) (node (lf 925769) (lf 117661166649416) (lf 925769) (lf 925769)) (node (lf 139104127393965) (lf 6789068426640514777096) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12684861589) (lf 918823944785068062) (lf 1107993268392362052) (lf 12684861589)) (node (lf 499739) (lf 7896017206044386557996) (lf 499739) (lf 499739)) (node (lf 135804116164759) (lf 131956428636256) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329300565) (lf 7231916387398939181068) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 11208532105) (lf 1135007172595253302) (lf 11208532105) (lf 11208532105)) (node (lf 1581121) (lf 7896107279136445759534) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 1130522263255973902) (lf 14832804045) (lf 14832804045)) (node (lf 9408965512754617893054) (lf 7969822180245194080270) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1138821) (lf 3293443) (lf 6125057704176870785044) (lf 1138821)) (node (lf 15772000427) (lf 109956397858883) (lf 15772000427) (lf 15772000427)) (node (lf 1630403) (lf 131953073193006) (lf 1630403) (lf 1630403)) (node (lf 17114587351) (lf 1130493676490096662) (lf 17114587351) (lf 17114587351))) (node (node (lf 95118293049483) (lf 3522881) (lf 9002758795676143108132) (lf 95118293049483)) (node (lf 4362477615) (lf 7895981168451274506268) (lf 4362477615) (lf 4362477615)) (node (lf 15772262603) (lf 123157516910646) (lf 15772262603) (lf 15772262603)) (node (lf 16577781959) (lf 1130537659237564472) (lf 16577781959) (lf 16577781959))) (node (node (lf 954862087519248516) (lf 3449251) (lf 9002893910262034235440) (lf 954862087519248516)) (node (lf 65424633258023) (lf 9371729702649489375262) (lf 65424633258023) (lf 65424633258023)) (node (lf 48933972254741) (lf 8855446073854818779212) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203907735787) (lf 882780300735184904) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 15101075613) (lf 900814494413422636) (lf 15101075613) (lf 15101075613)) (node (lf 1548349) (lf 9371846803936382615596) (lf 1548349) (lf 1548349)) (node (lf 119311441764553) (lf 792718755695558664) (lf 119311441764553) (lf 119311441764553)) (node (lf 69826975162455) (lf 9076689873965052117004) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 4630618117) (lf 3424537) (lf 8707655917696434176020) (lf 4630618117)) (node (lf 95119232770189) (lf 1144026466477916236) (lf 95119232770189) (lf 95119232770189)) (node (lf 7822338331541218279556) (lf 8265042163909842763828) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 106994141370981130044981282) (lf 1130500274499485732) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5301854223) (lf 3391829) (lf 9002839860469435924516) (lf 5301854223)) (node (lf 1080969475564880044) (lf 7379517370382741323804) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 130305886822541) (lf 1008911876090347584) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943819) (lf 138003205652568) (lf 16040943819) (lf 16040943819))) (node (node (lf 1543675913) (lf 3539327) (lf 9076861030542101807152) (lf 1543675913)) (node (lf 135802102669479) (lf 7896125284738862252062) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704738771093) (lf 1080987063388209230) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856946225) (lf 5534689831825006821388) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10773132750418740527108) (lf 1008901984982138926) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12685058205) (lf 9371900847131911159852) (lf 12685058205) (lf 12685058205)) (node (lf 1810643) (lf 1130493675819008012) (lf 1810643) (lf 1810643)) (node (lf 1112522164304265398) (lf 6493929531958414721038) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 2617319431) (lf 3309861) (lf 7305649325995941199894) (lf 2617319431)) (node (lf 26941189349415) (lf 14227767363) (lf 26941189349415) (lf 26941189349415)) (node (lf 1646665) (lf 123157382692916) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 1130512369261789222) (lf 1876069) (lf 1876069))) (node (node (lf 106505) (lf 3440993) (lf 8707836070477622345764) (lf 106505)) (node (lf 93089501971846011145191444) (lf 963856087936253980) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510207053) (lf 918844280381472840) (lf 6510207053) (lf 6510207053)) (node (lf 139104127639757) (lf 5460866824533992112136) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 221203) (lf 1080949679992627228) (lf 8781623057767711047736) (lf 221203)) (node (lf 35737953558581) (lf 131951999451166) (lf 35737953558581) (lf 35737953558581)) (node (lf 103366625961301253300994070) (lf 131955623329876) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 111830139851395719213236274) (lf 6493992581253686394892) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10846928735012479320070) (lf 12080144436) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8523341855) (lf 7379517380278345973806) (lf 8523341855) (lf 8523341855)) (node (lf 8389402717) (lf 1130484879860072462) (lf 8389402717) (lf 8389402717)) (node (lf 16980549869) (lf 747675610448707598) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 5033517067) (lf 3424565) (lf 7305739397988488773654) (lf 5033517067)) (node (lf 131403384971431) (lf 16107462768) (lf 131403384971431) (lf 131403384971431)) (node (lf 57729259970569) (lf 9371846809433940754486) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 972874286937866288) (lf 15369543845) (lf 15369543845))) (node (node (lf 5704491029) (lf 3195245) (lf 972868785957175334) (lf 5704491029)) (node (lf 134702591025301) (lf 9298239962830412316700) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839167571) (lf 123158724870216) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007368015970476) (lf 6789077433839769534472) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 8117414155484147122316) (lf 1008895937332641822) (lf 1107994367903989830) (lf 8117414155484147122316)) (node (lf 94905178124558540946620442) (lf 9371756731943835041836) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9076798002144061571270) (lf 139653010145376) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104664576213) (lf 8707655913298387664908) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12416589989) (lf 918839882200670272) (lf 12416589989) (lf 12416589989)) (node (lf 1441187619047702576) (lf 954858784151945262) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14832738461) (lf 1130534357884059662) (lf 14832738461) (lf 14832738461)) (node (lf 17114734817) (lf 9076626824669780443150) (lf 17114734817) (lf 17114734817))))) (node (node (node (node (lf 1204363) (lf 3416479) (lf 7969732111551181389844) (lf 1204363)) (node (lf 8633859947400709554314) (lf 13422362691) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926681115943860034904130) (lf 7379517383576880857140) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1843297) (lf 1130504671606538262) (lf 1843297) (lf 1843297))) (node (node (lf 112710479093893) (lf 3260741) (lf 7969786163542802956324) (lf 112710479093893)) (node (lf 62126769446957) (lf 9371720694350722990108) (lf 62126769446957) (lf 62126769446957)) (node (lf 1679437) (lf 9372026953419035902006) (lf 1679437) (lf 1679437)) (node (lf 13282160193960349040712) (lf 138001863475268) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 5838725143) (lf 3391869) (lf 8781541988576371720240) (lf 5838725143)) (node (lf 93694038668630720082395158) (lf 7084369466302363254814) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762089264516544363790356) (lf 131955086458956) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140203907735727) (lf 8707836055084459556872) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 15033958558) (lf 963864889196724268) (lf 15033958558) (lf 15033958558)) (node (lf 8389140541) (lf 112161729380396) (lf 8389140541) (lf 8389140541)) (node (lf 119311374647496) (lf 1130512367248523272) (lf 119311374647496) (lf 119311374647496)) (node (lf 13798700558169410289718) (lf 5534689832924518449166) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 9463472261) (lf 3473693) (lf 7969822183543728963604) (lf 9463472261)) (node (lf 130304007577765) (lf 123156241842254) (lf 130304007577765) (lf 130304007577765)) (node (lf 1630279) (lf 7896125296833490157620) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 1130512369127571492) (lf 1876163) (lf 1876163))) (node (node (lf 95668115988618) (lf 3424599) (lf 882795693897973796) (lf 95668115988618)) (node (lf 12148170899) (lf 7822284264148849655836) (lf 12148170899) (lf 12148170899)) (node (lf 1062962225558880396) (lf 116561118134336) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1941613) (lf 1130538760896692312) (lf 1941613) (lf 1941613))) (node (node (lf 5972877321) (lf 774708756574732316) (lf 7969876246530466807864) (lf 5972877321)) (node (lf 135801968418967) (lf 1008893184392675358) (lf 135801968418967) (lf 135801968418967)) (node (lf 9003002018649834406084) (lf 16107044942) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7584194665) (lf 7969660049559096819724) (lf 7584194665) (lf 7584194665))) (node (node (lf 12148121765) (lf 11677491246) (lf 12148121765) (lf 12148121765)) (node (lf 16980091037) (lf 8855446056262632734764) (lf 16980091037) (lf 16980091037)) (node (lf 1827027) (lf 828739301008433164) (lf 1827027) (lf 1827027)) (node (lf 1024123) (lf 6125057700878335901710) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4764852231) (lf 3227943) (lf 9076536757075279380502) (lf 4764852231)) (node (lf 61026049810471) (lf 14362632278) (lf 61026049810471) (lf 61026049810471)) (node (lf 40136939708425) (lf 9298239976024551850036) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258149) (lf 1130533259983028262) (lf 7047258149) (lf 7047258149))) (node (node (lf 1204243) (lf 3162467) (lf 1107975676206317604) (lf 1204243)) (node (lf 93091568025198314593222676) (lf 1134992876326469660) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7584096335) (lf 9298077857433082495048) (lf 7584096335) (lf 7584096335)) (node (lf 132507057823949) (lf 7969624018563054534664) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1269899) (lf 1144003926019784732) (lf 1107986671322595384) (lf 1269899)) (node (lf 106115288719541) (lf 7379481350381815316524) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441748167) (lf 139652204838996) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880275) (lf 7969732107153134878732) (lf 16577880275) (lf 16577880275))) (node (node (lf 88859811120685952352403462) (lf 864791194952532022) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 17114341567) (lf 9371765740242601426990) (lf 17114341567) (lf 17114341567)) (node (lf 6241820701) (lf 1130493675953225742) (lf 6241820701) (lf 6241820701)) (node (lf 2089087) (lf 7305703364793423233038) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13624254603) (lf 3506487) (lf 9076626829067826954262) (lf 13624254603)) (node (lf 131403384938639) (lf 16912449571) (lf 131403384938639) (lf 131403384938639)) (node (lf 57730333745161) (lf 954863182198456374) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986815079) (lf 1130533260654116912) (lf 7986815079) (lf 7986815079))) (node (node (lf 83418980840616371454885892) (lf 3244399) (lf 7231952435987167510576) (lf 83418980840616371454885892)) (node (lf 6936804533563976614036) (lf 6420241643651337650206) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295916691) (lf 9372026963314640552008) (lf 14295916691) (lf 14295916691)) (node (lf 62129856929839) (lf 7305658325498614562824) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10551960982613777399830) (lf 10603487262) (lf 8781713147352444665944) (lf 10551960982613777399830)) (node (lf 1548443) (lf 100067101294636) (lf 1548443) (lf 1548443)) (node (lf 9076798002144061472918) (lf 139654889193596) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664461493) (lf 7231952416195958210572) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 828759099600830600) (lf 963875879145463872) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12953575601) (lf 11677581358) (lf 12953575601) (lf 12953575601)) (node (lf 6510338127) (lf 1130494775867523092) (lf 6510338127) (lf 6510338127)) (node (lf 16980517057) (lf 9076680867865308987406) (lf 16980517057) (lf 16980517057))))) (node (node (node (node (lf 873787397950750852) (lf 3547567) (lf 6494001592850987663380) (lf 873787397950750852)) (node (lf 59926672416805) (lf 112155421147203) (lf 59926672416805) (lf 59926672416805)) (node (lf 125907840344261) (lf 100067638165556) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843421) (lf 137998776467478) (lf 1843421) (lf 1843421))) (node (node (lf 918820095354028164) (lf 3211591) (lf 9002803831672416895012) (lf 918820095354028164)) (node (lf 106114751783085) (lf 7895990175650529263644) (lf 106114751783085) (lf 106114751783085)) (node (lf 5167947789) (lf 8265042170506912530496) (lf 5167947789) (lf 5167947789)) (node (lf 1621357445551800392) (lf 1130538759554515012) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 118208171532435) (lf 3506557) (lf 8781623053369664536624) (lf 118208171532435)) (node (lf 93696104730989123407757334) (lf 100066161770526) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311307530389) (lf 1008922871206674510) (lf 119311307530389) (lf 119311307530389)) (node (lf 9372026984762366017710) (lf 5534662810227242549260) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 319523) (lf 11543085091) (lf 319523) (lf 319523)) (node (lf 4094009373) (lf 963864884029276204) (lf 4094009373) (lf 4094009373)) (node (lf 761939) (lf 1130533257969762312) (lf 761939) (lf 761939)) (node (lf 135805995245751) (lf 6789068429939049660430) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 10000375941) (lf 3408159) (lf 7969885233938512265236) (lf 10000375941)) (node (lf 130303739076749) (lf 1335374) (lf 130303739076749) (lf 130303739076749)) (node (lf 98531217821732469624815622) (lf 963869282075787316) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892547) (lf 1130533259848810532) (lf 1892547) (lf 1892547))) (node (node (lf 95668115988618) (lf 3391835) (lf 9076680879959936892964) (lf 95668115988618)) (node (lf 16308920467) (lf 8265042150715703230492) (lf 16308920467) (lf 16308920467)) (node (lf 5302214727) (lf 8855446067257749012544) (lf 5302214727) (lf 5302214727)) (node (lf 68727060930605) (lf 138005084799080) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5973155861) (lf 864776894858919964) (lf 9076680890955053170744) (lf 5973155861)) (node (lf 135801968320663) (lf 116558836432926) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002017000365523092) (lf 17046683726) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175194349) (lf 6051207673089068548108) (lf 16175194349) (lf 16175194349))) (node (node (lf 15369412773) (lf 864790095440904244) (lf 15369412773) (lf 15369412773)) (node (lf 4362592303) (lf 131952938975276) (lf 4362592303) (lf 4362592303)) (node (lf 1728715) (lf 1130512367516958732) (lf 1728715) (lf 1728715)) (node (lf 2089211) (lf 7305649321597894688782) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1122313) (lf 3375405) (lf 6789194535126662774806) (lf 1122313)) (node (lf 91277957880799342247591950) (lf 15033720928) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 57730333745223) (lf 9372080995515052818484) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852564549) (lf 828759092217905179) (lf 7852564549) (lf 7852564549))) (node (node (lf 14161191059) (lf 3309923) (lf 7305703377987562766374) (lf 14161191059)) (node (lf 99517816152213) (lf 9371900838335818137628) (lf 99517816152213) (lf 99517816152213)) (node (lf 7584096333) (lf 1135017065582280776) (lf 7584096333) (lf 7584096333)) (node (lf 132507057627309) (lf 6789041405042750504968) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10478164998020038606868) (lf 819744752982736926) (lf 7969885260326791331908) (lf 10478164998020038606868)) (node (lf 105565532897460) (lf 95669054717996) (lf 105565532897460) (lf 105565532897460)) (node (lf 119311441649815) (lf 131955757547606) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007157) (lf 9076536751577721241612) (lf 2007157) (lf 2007157))) (node (node (lf 127005875364007) (lf 1008913531129298998) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819226783) (lf 8265006131814288850990) (lf 12819226783) (lf 12819226783)) (node (lf 15101305045) (lf 1130504671069667342) (lf 15101305045) (lf 15101305045)) (node (lf 14093884496544365527102) (lf 8781442890692871716878) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 7453250302387237781643) (lf 3473723) (lf 9076861016248450646038) (lf 7453250302387237781643)) (node (lf 8781442908838841073806) (lf 17046683715) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119310502109321) (lf 12214452278) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449927751) (lf 1130538758212337712) (lf 7449927751) (lf 7449927751))) (node (node (lf 99516339626117) (lf 3195253) (lf 8707691961886615994416) (lf 99516339626117)) (node (lf 9002857884217955877012) (lf 8264916051025648255006) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8929188018558074372242) (lf 963882476215320652) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826438324303) (lf 8781442887394336833544) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14966579351) (lf 1134993975838007326) (lf 9076870070726705397868) (lf 14966579351)) (node (lf 2056383) (lf 8265006130714777223212) (lf 2056383) (lf 2056383)) (node (lf 5973401685) (lf 138005084799003) (lf 5973401685) (lf 5973401685)) (node (lf 1135041812513980596) (lf 8707691942095406694412) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 101166882275464) (lf 1080969471201927232) (lf 101166882275464) (lf 101166882275464)) (node (lf 12953526449) (lf 8265105211006091182126) (lf 12953526449) (lf 12953526449)) (node (lf 8523604055) (lf 1130511268542185492) (lf 8523604055) (lf 8523604055)) (node (lf 139654890127552) (lf 8707836058382994440206) (lf 139654890127552) (lf 139654890127552)))))) (node (node (node (node (node (lf 548871) (lf 3187075) (lf 6493929535256949604372) (lf 548871)) (node (lf 7181033515) (lf 1144019869408149568) (lf 7181033515) (lf 7181033515)) (node (lf 614467) (lf 123156980039726) (lf 614467) (lf 614467)) (node (lf 15101321431) (lf 1130534358286712852) (lf 15101321431) (lf 15101321431))) (node (node (lf 5167620109) (lf 3440961) (lf 7969741127546529169444) (lf 5167620109)) (node (lf 35737416622125) (lf 6641602571436743295004) (lf 35737416622125) (lf 35737416622125)) (node (lf 118760746287240) (lf 117659958689846) (lf 118760746287240) (lf 118760746287240)) (node (lf 16577847527) (lf 1130533261190987832) (lf 16577847527) (lf 16577847527))) (node (node (lf 954848892909928580) (lf 3252619) (lf 7969876242132420296752) (lf 954848892909928580)) (node (lf 65424767508519) (lf 8264925058224903012382) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327672078421) (lf 8855401037858544992332) (lf 64327672078421) (lf 64327672078421)) (node (lf 69826438094895) (lf 9076626821371245559816) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12953313437) (lf 819749701120606252) (lf 12953313437) (lf 12953313437)) (node (lf 2056363) (lf 900814488709169196) (lf 2056363) (lf 2056363)) (node (lf 6510288969) (lf 1130485978969063432) (lf 6510288969) (lf 6510288969)) (node (lf 2023543) (lf 7969885229540465754124) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630585349) (lf 3522835) (lf 7305703368091958116372) (lf 4630585349)) (node (lf 90673421238059478307651596) (lf 13690830915) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 125908377247941) (lf 8855301945472603127860) (lf 125908377247941) (lf 125908377247941)) (node (lf 942183) (lf 747687708499165220) (lf 942183) (lf 942183))) (node (node (lf 1171471) (lf 3457359) (lf 828752498369429540) (lf 1171471)) (node (lf 12953460909) (lf 8264952078723155656732) (lf 12953460909) (lf 12953460909)) (node (lf 130305886871693) (lf 112163071557696) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040960235) (lf 1130534361642156102) (lf 16040960235) (lf 16040960235))) (node (node (lf 117659959222418) (lf 3441023) (lf 1107982273276084272) (lf 117659959222418)) (node (lf 105015777091735) (lf 9371810767442782191646) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510599237781) (lf 1080981565829988430) (lf 121510599237781) (lf 121510599237781)) (node (lf 1974385) (lf 7969633027961332547596) (lf 1974385) (lf 1974385))) (node (node (lf 1400995) (lf 864786796906020910) (lf 1400995) (lf 1400995)) (node (lf 12953559197) (lf 8855392013067104190508) (lf 12953559197) (lf 12953559197)) (node (lf 778267) (lf 1130481581190922252) (lf 778267) (lf 778267)) (node (lf 1144050111280365782) (lf 9076464695083194810382) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 13221798021) (lf 3178789) (lf 6493992586751244533782) (lf 13221798021)) (node (lf 8707709974640019669132) (lf 139646433083459) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 126457260597442) (lf 8855401024664405458996) (lf 126457260597442) (lf 126457260597442)) (node (lf 1990851) (lf 1130500274633703462) (lf 1990851) (lf 1990851))) (node (node (lf 122889) (lf 3318163) (lf 9002902910864219226148) (lf 122889)) (node (lf 64325255864357) (lf 8265060165114212745244) (lf 64325255864357) (lf 64325255864357)) (node (lf 61028197556295) (lf 138551351017536) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104396091627) (lf 1130538762373087342) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1261056277933621256) (lf 954848888547205148) (lf 9076689898154307928120) (lf 1261056277933621256)) (node (lf 9076653869361651826838) (lf 123155906297886) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426915254295) (lf 123159530176596) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986913395) (lf 8707538819708075819020) (lf 7986913395) (lf 7986913395))) (node (node (lf 8412526040113556504708) (lf 1008905283517022260) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523341879) (lf 8264952088618760306734) (lf 8523341879) (lf 8523341879)) (node (lf 9224371956932425629850) (lf 1130533258238197772) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14020088513050675347516) (lf 9002749776382260445198) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 13422895236) (lf 3506479) (lf 8781442895090918227990) (lf 13422895236)) (node (lf 131403519221927) (lf 1144037461594194016) (lf 131403519221927) (lf 131403519221927)) (node (lf 4899512329) (lf 900819986267308086) (lf 4899512329) (lf 4899512329)) (node (lf 15906676901) (lf 1130511270421233712) (lf 15906676901) (lf 15906676901))) (node (node (lf 1220629) (lf 3309929) (lf 9002839861568947552294) (lf 1220629)) (node (lf 134702859493557) (lf 123155772080156) (lf 134702859493557) (lf 134702859493557)) (node (lf 925793) (lf 9298122893429356281928) (lf 925793) (lf 925793)) (node (lf 9298240007368016167116) (lf 7969660047360073564168) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14832345237) (lf 89620801503262) (lf 9076861041537218084932) (lf 14832345237)) (node (lf 1007677) (lf 8264952087519248678956) (lf 1007677) (lf 1007677)) (node (lf 135804653068487) (lf 9298240000213807661152) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727329169461) (lf 7305703363693911605260) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12416589991) (lf 1144014371850010678) (lf 12416589991) (lf 12416589991)) (node (lf 11806208975238779568176) (lf 109962840309806) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16980353237) (lf 137998239596558) (lf 16980353237) (lf 16980353237)) (node (lf 17114833137) (lf 828740403741523982) (lf 17114833137) (lf 17114833137))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 6493992585651732906004) (lf 1204357)) (node (lf 11745452171) (lf 1080973869248479299) (lf 11745452171) (lf 11745452171)) (node (lf 1663171) (lf 138550143057966) (lf 1663171) (lf 1663171)) (node (lf 14967038111) (lf 1130494776001740822) (lf 14967038111) (lf 14967038111))) (node (node (lf 112710479093899) (lf 3547567) (lf 6789194542823244169252) (lf 112710479093899)) (node (lf 62126769446959) (lf 8264916049926136627228) (lf 62126769446959) (lf 62126769446959)) (node (lf 13758980235) (lf 9298167919530025418806) (lf 13758980235) (lf 13758980235)) (node (lf 16577781927) (lf 1130538758749208632) (lf 16577781927) (lf 16577781927))) (node (node (lf 1237015) (lf 3187075) (lf 7969885249331675054128) (lf 1237015)) (node (lf 65424633258007) (lf 7527082316872943042590) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327403610133) (lf 123158993305676) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507192090799) (lf 7969885227341442498568) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12886196380) (lf 918828892922937388) (lf 12886196380) (lf 12886196380)) (node (lf 4362575925) (lf 7822338316140471222316) (lf 4362575925) (lf 4362575925)) (node (lf 123709622509769) (lf 1130500272620437512) (lf 123709622509769) (lf 123709622509769)) (node (lf 69826975162423) (lf 8707836057283482812428) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 2483200005) (lf 3375389) (lf 8781442893991406600212) (lf 2483200005)) (node (lf 130303739125925) (lf 1144026463994478659) (lf 130303739125925) (lf 130303739125925)) (node (lf 8412634141899923931268) (lf 109963242962996) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892581) (lf 1130504672546062372) (lf 1892581) (lf 1892581))) (node (node (lf 5301985295) (lf 3424597) (lf 9076626836764408348708) (lf 5301985295)) (node (lf 1466419) (lf 7896026204447548293148) (lf 1466419) (lf 1466419)) (node (lf 130306960629901) (lf 12885540928) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040943787) (lf 1130533263338471512) (lf 16040943787) (lf 16040943787))) (node (node (lf 3825393685) (lf 109962102112323) (lf 9003083061446384140336) (lf 3825393685)) (node (lf 135802102669463) (lf 112160789856286) (lf 135802102669463) (lf 135802102669463)) (node (lf 134705007206597) (lf 15033172046) (lf 134705007206597) (lf 134705007206597)) (node (lf 7584211049) (lf 6051198665889813790732) (lf 7584211049) (lf 7584211049))) (node (node (lf 10773348927599370608674) (lf 1008913530592428078) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 16980091061) (lf 8855401020266358947884) (lf 16980091061) (lf 16980091061)) (node (lf 1810635) (lf 1130494775330652172) (lf 1810635) (lf 1810635)) (node (lf 1144050110474928310) (lf 6789077437138304417806) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 4764803079) (lf 3326245) (lf 738672809240461334) (lf 4764803079)) (node (lf 26941189316623) (lf 1135023665269669972) (lf 26941189316623) (lf 26941189316623)) (node (lf 4899528773) (lf 9298167918430513791028) (lf 4899528773) (lf 4899528773)) (node (lf 7315726437) (lf 1130522264866586662) (lf 7315726437) (lf 7315726437))) (node (node (lf 401421) (lf 3490145) (lf 8781623046772594769956) (lf 401421)) (node (lf 93091568025198314593337380) (lf 1008892084881047580) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7583948877) (lf 8265060189303468556360) (lf 7583948877) (lf 7583948877)) (node (lf 139104127639725) (lf 5534653800828964536328) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1286299) (lf 10940022812) (lf 9002983986652628320312) (lf 1286299)) (node (lf 3825655861) (lf 138549069316126) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215151126) (lf 9298239993616737894484) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577896691) (lf 6789140486433576091660) (lf 16577896691) (lf 16577896691))) (node (node (lf 10847144912193109418018) (lf 1135006073083625524) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12953575607) (lf 7896026214343152943150) (lf 12953575607) (lf 12953575607)) (node (lf 6510321693) (lf 738668406630473742) (lf 6510321693) (lf 6510321693)) (node (lf 16980549853) (lf 8781397854696597929998) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 80396297311661228071944203) (lf 3359031) (lf 7969822184643240591382) (lf 80396297311661228071944203)) (node (lf 131403384971407) (lf 16107044931) (lf 131403384971407) (lf 131403384971407)) (node (lf 7047159881) (lf 7896125297933001785398) (lf 7047159881) (lf 7047159881)) (node (lf 1099008066820014244) (lf 1130522265537675312) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 5704425477) (lf 3244397) (lf 8707836071577133973542) (lf 5704425477)) (node (lf 103915996881045) (lf 138548935098396) (lf 103915996881045) (lf 103915996881045)) (node (lf 7718232147) (lf 9371954905720602493000) (lf 7718232147) (lf 7718232147)) (node (lf 9298226494919463764140) (lf 7305586267904576503816) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1302559) (lf 1008913529518686238) (lf 9076861042636729712710) (lf 1302559)) (node (lf 1564861) (lf 7822239236948668891180) (lf 1564861) (lf 1564861)) (node (lf 8191327264458147414166) (lf 9372081019704308629600) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104664576181) (lf 8781442889593360089100) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11879620745) (lf 105564055650368) (lf 11879620745) (lf 11879620745)) (node (lf 1441187619047669808) (lf 963865983540903982) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16980353181) (lf 1130537656418992142) (lf 16980353181) (lf 16980353181)) (node (lf 17114734785) (lf 7969876223440722624526) (lf 17114734785) (lf 17114734785))))) (node (node (node (node (lf 1335435) (lf 3449251) (lf 738671709728833556) (lf 1335435)) (node (lf 1417261) (lf 13423370312) (lf 1417261) (lf 1417261)) (node (lf 97926681079912863791333380) (lf 7896026217641687826484) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457348696) (lf 1130511268676403222) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 112711552835717) (lf 3293509) (lf 792723701350400036) (lf 112711552835717)) (node (lf 7583703085) (lf 7084333436405832597532) (lf 7583703085) (lf 7583703085)) (node (lf 5167996997) (lf 138550679928886) (lf 5167996997) (lf 5167996997)) (node (lf 1621357445551800420) (lf 1130533261996294212) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 5838921751) (lf 3416479) (lf 9076689893756261417008) (lf 5838921751)) (node (lf 93696104730989123407855654) (lf 7379517371482252951582) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726248130400632852) (lf 138552156323916) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203773485231) (lf 8781623031379431981064) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 15033958556) (lf 1008900885470511148) (lf 15033958556) (lf 15033958556)) (node (lf 4094074925) (lf 9298077842039919706156) (lf 4094074925) (lf 4094074925)) (node (lf 123159866687688) (lf 1130522262853320712) (lf 123159866687688) (lf 123159866687688)) (node (lf 13798732086115580952630) (lf 6051198666989325418510) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 10000343173) (lf 3490077) (lf 9002839851673342902292) (lf 10000343173)) (node (lf 103915728511117) (lf 131952334995534) (lf 103915728511117) (lf 103915728511117)) (node (lf 47834058006599) (lf 8265060178308352278580) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876131) (lf 1130522264732368932) (lf 1876131) (lf 1876131))) (node (node (lf 10604372106) (lf 3490135) (lf 8707745998485074772004) (lf 10604372106)) (node (lf 16308936883) (lf 105563585773596) (lf 16308936883) (lf 16308936883)) (node (lf 1062970472097464460) (lf 9371900858127027437632) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68726792478797) (lf 129752774836328) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5973155863) (lf 783715955829489692) (lf 882806689014251576) (lf 5973155863)) (node (lf 105015642742935) (lf 1080950779504345118) (lf 105015642742935) (lf 105015642742935)) (node (lf 8117540287063797563540) (lf 1135039055815114830) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129722695729) (lf 8707529812508821061644) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11611185285) (lf 1135002774548742190) (lf 11611185285) (lf 11611185285)) (node (lf 9298023808193998979228) (lf 123156845821996) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1827019) (lf 828739305504964620) (lf 1827019) (lf 1827019)) (node (lf 1040507) (lf 6493992582353198022670) (lf 1040507) (lf 1040507)))) (node (node (node (lf 2617434119) (lf 3260711) (lf 6494001593950499291158) (lf 2617434119)) (node (lf 61026049777679) (lf 14362001475) (lf 61026049777679) (lf 61026049777679)) (node (lf 5973286983) (lf 9372026952319524274228) (lf 5973286983) (lf 5973286983)) (node (lf 7852630117) (lf 1130534359494672422) (lf 7852630117) (lf 7852630117))) (node (node (lf 82814444134824463330082835) (lf 3195235) (lf 8781713118765142343716) (lf 82814444134824463330082835)) (node (lf 101716973740197) (lf 8265096193911231774748) (lf 101716973740197) (lf 101716973740197)) (node (lf 794703) (lf 1008916274136858696) (lf 794703) (lf 794703)) (node (lf 132507057823917) (lf 5460875831733246869512) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1286173) (lf 1144000075715338268) (lf 9076861034940148318264) (lf 1286173)) (node (lf 12416639157) (lf 7527055302971760164908) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415315) (lf 9372081013107238862932) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880243) (lf 738667311682322444) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282355879) (lf 918834390481076278) (lf 12282355879) (lf 12282355879)) (node (lf 12819292335) (lf 7527136368864564609070) (lf 12819292335) (lf 12819292335)) (node (lf 8389369933) (lf 1130494775464869902) (lf 8389369933) (lf 8389369933)) (node (lf 69826975227967) (lf 7969786151448175050766) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 11476787339) (lf 3359035) (lf 7305793441184017317910) (lf 11476787339)) (node (lf 131404458745999) (lf 16912769148) (lf 131404458745999) (lf 131404458745999)) (node (lf 119310502125765) (lf 963870381587415094) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047274567) (lf 1130534360165761072) (lf 7047274567) (lf 7047274567))) (node (node (lf 99516339626131) (lf 3285391) (lf 7305739412282139934768) (lf 99516339626131)) (node (lf 9002857885867424759972) (lf 6715389548831227346974) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309215443) (lf 138551887888456) (lf 16309215443) (lf 16309215443)) (node (lf 69826572574799) (lf 6789194527430081380360) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10551960982613777399822) (lf 10940039198) (lf 9076861052532334362712) (lf 10551960982613777399822)) (node (lf 2056381) (lf 7379562415175108132908) (lf 2056381) (lf 2056381)) (node (lf 9076798001593970114710) (lf 137997836312584) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664330421) (lf 7305739392490930634764) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 101166882275492) (lf 1008911880586788928) (lf 101166882275492) (lf 101166882275492)) (node (lf 1581247) (lf 1135002771931119662) (lf 1581247) (lf 1581247)) (node (lf 8523620447) (lf 792718756500865044) (lf 8523620447) (lf 8523620447)) (node (lf 16980385985) (lf 8781541969884674048014) (lf 16980385985) (lf 16980385985))))) (node (node (node (node (lf 1089541) (lf 3457291) (lf 7231871355800711905300) (lf 1089541)) (node (lf 59926672416781) (lf 963882476215304259) (lf 59926672416781) (lf 59926672416781)) (node (lf 112713432342661) (lf 9297978767246163886132) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843417) (lf 1130533258909286422) (lf 1843417) (lf 1843417))) (node (node (lf 918828891447050372) (lf 3260743) (lf 9076590807967389319204) (lf 918828891447050372)) (node (lf 132503030849709) (lf 8264925057125391384604) (lf 132503030849709) (lf 132503030849709)) (node (lf 7315496973) (lf 109964048269376) (lf 7315496973) (lf 7315496973)) (node (lf 1621357445551784008) (lf 1130522267014070342) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 118209782145171) (lf 3539325) (lf 9076770958549554233392) (lf 118209782145171)) (node (lf 93696104730988573316399126) (lf 9371765731446508404766) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134704470319301) (lf 1080980466318344270) (lf 134704470319301) (lf 134704470319301)) (node (lf 1080995317913796782) (lf 6051171644292049518604) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 352291) (lf 11544059948) (lf 352291) (lf 352291)) (node (lf 8389107757) (lf 1008900880974069804) (lf 8389107757) (lf 8389107757)) (node (lf 1007709) (lf 1130534357481406472) (lf 1007709) (lf 1007709)) (node (lf 140204310323415) (lf 7231790287708884205582) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 11074117765) (lf 3440927) (lf 9002983966861419020308) (lf 11074117765)) (node (lf 6936768500368374268044) (lf 639043) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 98531217821735768159698950) (lf 1008905279020580916) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892515) (lf 1130534359360454692) (lf 1892515) (lf 1892515))) (node (node (lf 1006739465) (lf 3440987) (lf 7969885242734605287460) (lf 1006739465)) (node (lf 8929043885775664726162) (lf 109961632350236) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6375989319) (lf 123158187999296) (lf 6375989319) (lf 6375989319)) (node (lf 62129722466349) (lf 138005219033192) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5973155849) (lf 900809546141335580) (lf 7969885253729721565240) (lf 5973155849)) (node (lf 7010591510958326464662) (lf 8265105202209998159902) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834291348) (lf 1144052852273938510) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 132507192107185) (lf 6493929530858903093260) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 15369281669) (lf 864790088998453300) (lf 15369281669) (lf 15369281669)) (node (lf 4362592287) (lf 138550008840236) (lf 4362592287) (lf 4362592287)) (node (lf 2056403) (lf 972862741059141644) (lf 2056403) (lf 2056403)) (node (lf 2056435) (lf 7969732108252646506510) (lf 2056435) (lf 2056435)))) (node (node (node (lf 73735) (lf 3391789) (lf 7231916392896497319958) (lf 73735)) (node (lf 91277957943850287122169870) (lf 15033172035) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48933166964745) (lf 7379562420672666271798) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852564517) (lf 828759098861748272) (lf 7852564517) (lf 7852564517))) (node (node (lf 12013723795) (lf 3342691) (lf 7969786164642314584102) (lf 12013723795)) (node (lf 134702322573477) (lf 8855401011470265925660) (lf 134702322573477) (lf 134702322573477)) (node (lf 794701) (lf 1144024264971239496) (lf 794701) (lf 794701)) (node (lf 139104127590605) (lf 7969633025762309292040) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10478164998020038606860) (lf 864780749256523806) (lf 891820485338775620) (lf 10478164998020038606860)) (node (lf 516157) (lf 9371729710346070769708) (lf 516157) (lf 516157)) (node (lf 135804250415255) (lf 9372026971011221946454) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727329415253) (lf 6494001588452941152268) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1035927981531652258) (lf 1080963977066709046) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 17114325167) (lf 105564793733166) (lf 17114325167) (lf 17114325167)) (node (lf 15101305037) (lf 882790748645785614) (lf 15101305037) (lf 15101305037)) (node (lf 17114783983) (lf 9002803819577788989454) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1155085) (lf 3506491) (lf 6494001601647080685604) (lf 1155085)) (node (lf 8781505959783715651726) (lf 1144052854756982908) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 118760746303684) (lf 8265096208204882935862) (lf 118760746303684) (lf 118760746303684)) (node (lf 7449927719) (lf 1130511270958104632) (lf 7449927719) (lf 7449927719))) (node (node (lf 117108525670533) (lf 3277173) (lf 8781478938181588418608) (lf 117108525670533)) (node (lf 9002857885867424645268) (lf 94568603549726) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1744981) (lf 1008918473160114252) (lf 1744981) (lf 1744981)) (node (lf 69826438324271) (lf 7231952413996934955016) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12819095695) (lf 1144003926154002462) (lf 9076897092324469669996) (lf 12819095695)) (node (lf 1466539) (lf 105564659515436) (lf 1466539) (lf 1466539)) (node (lf 6510288983) (lf 1130480481410842632) (lf 6510288983) (lf 6510288983)) (node (lf 1135041812513849524) (lf 8781478918390379118604) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 101166882259080) (lf 12886237248) (lf 101166882259080) (lf 101166882259080)) (node (lf 1581241) (lf 8855401021365870575662) (lf 1581241) (lf 1581241)) (node (lf 6376054815) (lf 1130512368053829652) (lf 6376054815) (lf 6376054815)) (node (lf 139654889996480) (lf 8781623034677966864398) (lf 139654889996480) (lf 139654889996480)))))) (node (node (node (node (node (lf 548883) (lf 3195139) (lf 6789077440436839301140) (lf 548883)) (node (lf 11745468587) (lf 1144019866924638272) (lf 11745468587) (lf 11745468587)) (node (lf 680003) (lf 9298167915131978907694) (lf 680003) (lf 680003)) (node (lf 17114603743) (lf 1130537656821645332) (lf 17114603743) (lf 17114603743))) (node (node (lf 5167751181) (lf 3473729) (lf 747687705076613156) (lf 5167751181)) (node (lf 3288719405) (lf 7084324429206577840156) (lf 3288719405) (lf 3288719405)) (node (lf 1663051) (lf 9371909859828724056118) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 1130534360702631992) (lf 16040911047) (lf 16040911047))) (node (node (lf 954862087519248530) (lf 3277175) (lf 882802290967740464) (lf 954862087519248530)) (node (lf 65424767508503) (lf 8855220868584682405918) (lf 65424767508503) (lf 65424767508503)) (node (lf 51133264076821) (lf 117661435084876) (lf 51133264076821) (lf 51133264076821)) (node (lf 110621361578709332567834670) (lf 7305793433487435923464) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 15100797085) (lf 864785697394393132) (lf 15100797085) (lf 15100797085)) (node (lf 2056347) (lf 8855337969871575646252) (lf 2056347) (lf 2056347)) (node (lf 12691792317210438565960) (lf 1130493675550572552) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 69826975260759) (lf 8707754992490189996044) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 1409392645) (lf 3178773) (lf 7969786154746709934100) (lf 1409392645)) (node (lf 90673421238057828838834188) (lf 13691805772) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 117111747289221) (lf 105565196386356) (lf 117111747289221) (lf 117111747289221)) (node (lf 843843) (lf 1130494776941264932) (lf 843843) (lf 843843))) (node (node (lf 3154239499) (lf 3178833) (lf 8707691955289546227748) (lf 3154239499)) (node (lf 16174686381) (lf 98966515908636) (lf 16174686381) (lf 16174686381)) (node (lf 130306960629957) (lf 9371864829330008408128) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726091) (lf 1130537660177088582) (lf 15906726091) (lf 15906726091))) (node (node (lf 117659959279767) (lf 3473791) (lf 8781713125362212110384) (lf 117659959279767)) (node (lf 135802505339063) (lf 8265042151815214858270) (lf 135802505339063) (lf 135802505339063)) (node (lf 134704738771141) (lf 14362001486) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129856946281) (lf 8707502790911056789516) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1466531) (lf 918829992434565166) (lf 1466531) (lf 1466531)) (node (lf 16980123837) (lf 116559775957036) (lf 16980123837) (lf 16980123837)) (node (lf 104576584825608356753915930) (lf 1130484879725854732) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1144050111280365750) (lf 6051207674188580175886) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 1006706695) (lf 3195173) (lf 6789140491931134230550) (lf 1006706695)) (node (lf 8707709976289488437388) (lf 1008922877850550356) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1035945575462789314) (lf 117659824472116) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990819) (lf 1130504672680280102) (lf 1990819) (lf 1990819))) (node (node (lf 401423) (lf 3375457) (lf 9076689887159191650340) (lf 401423)) (node (lf 64325255864341) (lf 112160655638556) (lf 64325255864341) (lf 64325255864341)) (node (lf 61028197523471) (lf 139650862661696) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057873101) (lf 1130538762775740532) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 237595) (lf 963856087936163868) (lf 972878681561825336) (lf 237595)) (node (lf 9076653868811560468630) (lf 9298167906335885885470) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65427317907527) (lf 9298167936022699835476) (lf 65427317907527) (lf 65427317907527)) (node (lf 7852679219) (lf 9076473701182937939980) (lf 7852679219) (lf 7852679219))) (node (node (lf 1368103) (lf 12080021539) (lf 1368103) (lf 1368103)) (node (lf 4228243487) (lf 98967723868206) (lf 4228243487) (lf 4228243487)) (node (lf 1810525) (lf 1130534357749841932) (lf 1810525) (lf 1810525)) (node (lf 14020088513050675216444) (lf 9076536752677232869390) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1138699) (lf 3375413) (lf 9076590800270807924758) (lf 1138699)) (node (lf 131403519221903) (lf 1144037463741677664) (lf 131403519221903) (lf 131403519221903)) (node (lf 57730333745221) (lf 8265042165009354391606) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547845) (lf 891809493645049904) (lf 16443547845) (lf 16443547845))) (node (node (lf 5704425491) (lf 3342697) (lf 9076626837863919976486) (lf 5704425491)) (node (lf 101716973625493) (lf 9371954881531346681884) (lf 101716973625493) (lf 101716973625493)) (node (lf 12396716473472877428808) (lf 9371909869724328706120) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 9298240007368016167084) (lf 6124994647185017716744) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12684861581) (lf 86866653634590) (lf 972886378143219782) (lf 12684861581)) (node (lf 516147) (lf 98967589650476) (lf 516147) (lf 516147)) (node (lf 122609976533143) (lf 9372026976508780085344) (lf 122609976533143) (lf 122609976533143)) (node (lf 64328208916533) (lf 7969786150348663422988) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 11879637129) (lf 1144014369366499382) (lf 11879637129) (lf 11879637129)) (node (lf 11806208975238779568176) (lf 9371846805035894243374) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 14832803997) (lf 1062934733740933134) (lf 14832803997) (lf 14832803997)) (node (lf 17114833121) (lf 8781478919489890746382) (lf 17114833121) (lf 17114833121))))) (node (node (node (node (lf 1335429) (lf 3326211) (lf 6789140490831622602772) (lf 1335429)) (node (lf 15772016811) (lf 1080973874818842696) (lf 15772016811) (lf 15772016811)) (node (lf 1728707) (lf 139649654702126) (lf 1728707) (lf 1728707)) (node (lf 17114587295) (lf 792718756635082774) (lf 17114587295) (lf 17114587295))) (node (node (lf 112711552835723) (lf 3178821) (lf 7231916400593078714404) (lf 112711552835723)) (node (lf 7583703087) (lf 94568469331996) (lf 7583703087) (lf 7583703087)) (node (lf 15772246155) (lf 9371954895824997842998) (lf 15772246155) (lf 15772246155)) (node (lf 15503777959) (lf 1130512371275055172) (lf 15503777959) (lf 15503777959))) (node (node (lf 2080563219) (lf 3219847) (lf 891809490222497840) (lf 2080563219)) (node (lf 65425170161703) (lf 810734799580200990) (lf 65425170161703) (lf 65425170161703)) (node (lf 51132995510293) (lf 9298167931624653324364) (lf 51132995510293) (lf 51132995510293)) (node (lf 140203907735783) (lf 891787499989942280) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 15033680028) (lf 94568939372588) (lf 15033680028) (lf 15033680028)) (node (lf 4362575917) (lf 8265060173910305767468) (lf 4362575917) (lf 4362575917)) (node (lf 123709622493385) (lf 1130504670667014152) (lf 123709622493385) (lf 123709622493385)) (node (lf 69826975031351) (lf 9076770938758344933388) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 4630683653) (lf 3391773) (lf 9002803822876323872788) (lf 4630683653)) (node (lf 130303739125901) (lf 116553870327875) (lf 130303739125901) (lf 130303739125901)) (node (lf 8412670170696942895236) (lf 9371846808334429126708) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925349) (lf 1130511269615927332) (lf 1925349) (lf 1925349))) (node (node (lf 43433863667727) (lf 3539285) (lf 7305793448880598712356) (lf 43433863667727)) (node (lf 3691421747) (lf 8264961085922410414108) (lf 3691421747) (lf 3691421747)) (node (lf 1062970472097464516) (lf 1135012667535769664) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15772246187) (lf 1130534362850115672) (lf 15772246187) (lf 15772246187))) (node (node (lf 5972877333) (lf 1335363) (lf 9076870037741356564528) (lf 5972877333)) (node (lf 100617327796375) (lf 9371864810638310735902) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510330671253) (lf 1135030259721961550) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129856913457) (lf 6493920523659648335884) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10773348923200854310916) (lf 1080959579020197934) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12684992669) (lf 117659287601196) (lf 12684992669) (lf 12684992669)) (node (lf 2056413) (lf 792718755963994124) (lf 2056413) (lf 2056413)) (node (lf 9372058511608756486326) (lf 7969669057857863204878) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1543626759) (lf 3162407) (lf 8707601875600417259542) (lf 1543626759)) (node (lf 61026184060967) (lf 1144030862041055299) (lf 61026184060967) (lf 61026184060967)) (node (lf 48933166964805) (lf 9371954894725486215220) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852597349) (lf 137999850209318) (lf 7852597349) (lf 7852597349))) (node (node (lf 401417) (lf 3514795) (lf 1062939679261524004) (lf 401417)) (node (lf 93091568025198314593337364) (lf 1080949679992717340) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 647245) (lf 8855355999663247949896) (lf 647245) (lf 647245)) (node (lf 130307900154029) (lf 6493884492663606050824) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1302683) (lf 10469531676) (lf 9076770962947600744504) (lf 1302683)) (node (lf 4362543159) (lf 139648580960286) (lf 4362543159) (lf 4362543159)) (node (lf 103367511405016791359471638) (lf 9372026969911710318676) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16443662547) (lf 7231862344203410636812) (lf 16443662547) (lf 16443662547))) (node (node (lf 10847144907794593103878) (lf 1144013272338382900) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12953575599) (lf 8264961095818015064110) (lf 12953575599) (lf 12953575599)) (node (lf 6241820749) (lf 738675560569667598) (lf 6241820749) (lf 6241820749)) (node (lf 16980484317) (lf 6789194530728616263694) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 9597722763) (lf 3408183) (lf 828744801788035094) (lf 9597722763)) (node (lf 105015105872015) (lf 1135039058432458864) (lf 105015105872015) (lf 105015105872015)) (node (lf 5973286921) (lf 8265060179407863906358) (lf 5973286921) (lf 5973286921)) (node (lf 1892455) (lf 96767425970224) (lf 1892455) (lf 1892455))) (node (node (lf 5704687637) (lf 3162479) (lf 8781623047872106397734) (lf 5704687637)) (node (lf 134702859460757) (lf 139648446742556) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430150867) (lf 131954818023496) (lf 14430150867) (lf 14430150867)) (node (lf 9298240007367613317292) (lf 7969669054559328321544) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10551816850382935736334) (lf 1080953531370700830) (lf 1062968266563846232) (lf 10551816850382935736334)) (node (lf 1548467) (lf 7896026213243641315372) (lf 1548467) (lf 1548467)) (node (lf 9076798002144061571222) (lf 138554572243056) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 134706483601589) (lf 9002803818478277361676) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12416491657) (lf 105558351306816) (lf 12416491657) (lf 12416491657)) (node (lf 1441187618913452080) (lf 1008901980485697582) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1826911) (lf 1130538755930636302) (lf 1826911) (lf 1826911)) (node (lf 17114603713) (lf 882783599270068238) (lf 17114603713) (lf 17114603713))))) (node (node (node (node (lf 1597579) (lf 3482023) (lf 9002749779680795328532) (lf 1597579)) (node (lf 59926403964965) (lf 1135017065582231619) (lf 59926403964965) (lf 59926403964965)) (node (lf 97926681115941660810297348) (lf 8264961099116549947444) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321433) (lf 1130512368188047382) (lf 15101321433) (lf 15101321433))) (node (node (lf 112711552966797) (lf 3342661) (lf 8707655926492527198244) (lf 112711552966797)) (node (lf 7583834161) (lf 7527055294175667142684) (lf 7583834161) (lf 7583834161)) (node (lf 6241755205) (lf 139650191573046) (lf 6241755205) (lf 6241755205)) (node (lf 13282160193960349040712) (lf 1130534361507938372) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 47832447049751) (lf 3441021) (lf 972874283515314224) (lf 47832447049751)) (node (lf 93696104730989123407855638) (lf 8264961087021922041886) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726246480931749908) (lf 139651667968076) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140203773452463) (lf 9076770936559321677832) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1335331) (lf 1008913530458210348) (lf 1335331) (lf 1335331)) (node (lf 4094074909) (lf 9371864818334892130348) (lf 4094074909) (lf 4094074909)) (node (lf 123159866671304) (lf 137997836943368) (lf 123159866671304) (lf 123159866671304)) (node (lf 140204310421719) (lf 6124985643284297842702) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 11074084997) (lf 3522845) (lf 7969876226739257507860) (lf 11074084997)) (node (lf 130304007577741) (lf 131948912164931) (lf 130304007577741) (lf 130304007577741)) (node (lf 98531217821735768226848834) (lf 112162266251316) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1925351) (lf 90170356203556) (lf 1925351) (lf 1925351))) (node (node (lf 11678113930) (lf 3277145) (lf 8781532974780047196196) (lf 11678113930)) (node (lf 12282388627) (lf 9298023790048298139676) (lf 12282388627) (lf 12282388627)) (node (lf 8707854107422429315212) (lf 117660629778496) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792478765) (lf 138004547862632) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 3825377289) (lf 810737553593761820) (lf 8707746009480191049784) (lf 3825377289)) (node (lf 135802505322663) (lf 10603839518) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002018649834406036) (lf 1144046255204073550) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7584194609) (lf 9002677717688710758412) (lf 7584194609) (lf 7584194609))) (node (node (lf 15369347237) (lf 1144009973803499566) (lf 15369347237) (lf 15369347237)) (node (lf 1564735) (lf 9298167914032467279916) (lf 1564735) (lf 1564735)) (node (lf 2056415) (lf 1130504670935449612) (lf 2056415) (lf 2056415)) (node (lf 1007731) (lf 6789140487533087719438) (lf 1007731) (lf 1007731)))) (node (node (node (lf 4764917767) (lf 3309863) (lf 7305658333195195957270) (lf 4764917767)) (node (lf 91276186993368266130636814) (lf 1080987066810892384) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7047028807) (lf 138550545711156) (lf 7047028807) (lf 7047028807)) (node (lf 7315693637) (lf 1130537658029604902) (lf 7315693637) (lf 7315693637))) (node (node (lf 10134659219) (lf 3228003) (lf 9076861023945032040484) (lf 10134659219)) (node (lf 101716973740181) (lf 116558702215196) (lf 101716973740181) (lf 101716973740181)) (node (lf 925775) (lf 1080973869248528456) (lf 925775) (lf 925775)) (node (lf 139104396091597) (lf 5534662808028219293704) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10478020865789331144716) (lf 774708756708950046) (lf 9076870042139403075640) (lf 10478020865789331144716)) (node (lf 12953526455) (lf 7822203208151649861676) (lf 12953526455) (lf 12953526455)) (node (lf 122610110881991) (lf 123159664394326) (lf 122610110881991) (lf 122610110881991)) (node (lf 16309182643) (lf 8781388846397831544844) (lf 16309182643) (lf 16309182643))) (node (node (lf 15503581351) (lf 100066497511478) (lf 15503581351) (lf 15503581351)) (node (lf 12819292319) (lf 864786791201767470) (lf 12819292319) (lf 12819292319)) (node (lf 6241755165) (lf 792718756098211854) (lf 6241755165) (lf 6241755165)) (node (lf 14093884496544902529118) (lf 792711606722494478) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13624270987) (lf 3391803) (lf 882787997316579350) (lf 13624270987)) (node (lf 7010555477762724118670) (lf 16912449603) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 110514274869385) (lf 1008906378532208694) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274535) (lf 1130537658700693552) (lf 7047274535) (lf 7047274535))) (node (node (lf 117108525670547) (lf 3482023) (lf 7969822198936891752496) (lf 117108525670547)) (node (lf 9002857885867424759956) (lf 7084324430306089467934) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 139651399532616) (lf 14430134419) (lf 14430134419)) (node (lf 69826572574767) (lf 7305703361494888349704) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10671546511) (lf 10603749406) (lf 1071986461069115496) (lf 10671546511)) (node (lf 1564851) (lf 7527136367765052981292) (lf 1564851) (lf 1564851)) (node (lf 1777753) (lf 137998641618964) (lf 1777753) (lf 1777753)) (node (lf 134705544077493) (lf 7969822179145682452492) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 96768164659336) (lf 1008913531800387648) (lf 96768164659336) (lf 96768164659336)) (node (lf 1581245) (lf 1144009971320078382) (lf 1581245) (lf 1581245)) (node (lf 6510338079) (lf 1130500273425743892) (lf 6510338079) (lf 6510338079)) (node (lf 16175079617) (lf 9076689875064563744782) (lf 16175079617) (lf 16175079617))))) (node (node (node (node (lf 872488965) (lf 3408145) (lf 7969741118750436147220) (lf 872488965)) (node (lf 59926403915789) (lf 1008918479804039244) (lf 59926403915789) (lf 59926403915789)) (node (lf 125908377215173) (lf 9371765743541136310324) (lf 125908377215173) (lf 125908377215173)) (node (lf 843877) (lf 1130534358420930582) (lf 843877) (lf 843877))) (node (node (lf 918828892453707914) (lf 3293511) (lf 7231952429390097743908) (lf 918828892453707914)) (node (lf 12953460911) (lf 95667980976156) (lf 12953460911) (lf 12953460911)) (node (lf 59928551661581) (lf 9371846814931498893376) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 138001997692998) (lf 7449976939) (lf 7449976939))) (node (node (lf 118209782210711) (lf 3359103) (lf 1062946276331290672) (lf 118209782210711)) (node (lf 101717107957927) (lf 7379562407478526738462) (lf 101717107957927) (lf 101717107957927)) (node (lf 117112149942421) (lf 14227767374) (lf 117112149942421) (lf 117112149942421)) (node (lf 1144046262788374702) (lf 6493893502061884063756) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 417827) (lf 11543273516) (lf 417827) (lf 417827)) (node (lf 8389107741) (lf 11543363628) (lf 8389107741) (lf 8389107741)) (node (lf 761883) (lf 1130537656016338952) (lf 761883) (lf 761883)) (node (lf 140204310323383) (lf 7969660050658608447502) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 13221601413) (lf 3473695) (lf 9076861015148939018260) (lf 13221601413)) (node (lf 8707709976289488486564) (lf 1597518) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 127008023060679) (lf 12080234548) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990891) (lf 1130537657895387172) (lf 1990891) (lf 1990891))) (node (node (lf 3288457229) (lf 3473755) (lf 891802893152731172) (lf 3288457229)) (node (lf 1482805) (lf 9371846795140289593372) (lf 1482805) (lf 1482805)) (node (lf 7449731143) (lf 9298167925027583557696) (lf 7449731143) (lf 7449731143)) (node (lf 68726792233005) (lf 1130534364192292972) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1261038683465875464) (lf 89620667285532) (lf 891813888269008952) (lf 1261038683465875464)) (node (lf 9076653869361651925158) (lf 8855401012569777553438) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 117661971955796) (lf 1761367) (lf 1761367)) (node (lf 16175194289) (lf 6789077436038792790028) (lf 16175194289) (lf 16175194289))) (node (node (lf 99517413499013) (lf 918833290969448500) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523358271) (lf 139649520484396) (lf 8523358271) (lf 8523358271)) (node (lf 1728667) (lf 1130522263121756172) (lf 1728667) (lf 1728667)) (node (lf 2056427) (lf 738668411193950222) (lf 2056427) (lf 2056427)))) (node (node (node (lf 73733) (lf 3457325) (lf 7305703369191469744150) (lf 73733)) (node (lf 91277957943850287122137102) (lf 15033983072) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 57729259986953) (lf 8265006136212335362102) (lf 57729259986953) (lf 57729259986953)) (node (lf 6778560549) (lf 828759096714264624) (lf 6778560549) (lf 6778560549))) (node (node (lf 14161207443) (lf 3178857) (lf 792724800862027814) (lf 14161207443)) (node (lf 134702322573461) (lf 117658213859356) (lf 134702322573461) (lf 134702322573461)) (node (lf 925773) (lf 8265096218100487585864) (lf 925773) (lf 925773)) (node (lf 139104127590573) (lf 5534689829625983565832) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 85837127663780156267462668) (lf 864777994370547742) (lf 9076689904751377694788) (lf 85837127663780156267462668)) (node (lf 499763) (lf 7379508371979579588652) (lf 499763) (lf 499763)) (node (lf 135804116164807) (lf 138552827412566) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329415221) (lf 6789149493632830849036) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 11879637157) (lf 12215148598) (lf 11879637157) (lf 11879637157)) (node (lf 17114325151) (lf 9371810776238875213870) (lf 17114325151) (lf 17114325151)) (node (lf 16980386013) (lf 1130511268139532302) (lf 16980386013) (lf 16980386013)) (node (lf 17114718399) (lf 7231952417295469838350) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 5167489035) (lf 3350935) (lf 6789149506826970382372) (lf 5167489035)) (node (lf 8781505959783715618958) (lf 7379409283991684235292) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 110514207752328) (lf 116560447045686) (lf 110514207752328) (lf 110514207752328)) (node (lf 7986798663) (lf 1130512370469748792) (lf 7986798663) (lf 7986798663))) (node (node (lf 117110136348821) (lf 3309941) (lf 9002839867066505691184) (lf 117110136348821)) (node (lf 1499191) (lf 9297933719155262193694) (lf 1499191) (lf 1499191)) (node (lf 64327403610195) (lf 13690847308) (lf 64327403610195) (lf 64327403610195)) (node (lf 61030076637231) (lf 7305739390291907379208) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 14966579343) (lf 783720896249823267) (lf 14966579343) (lf 14966579343)) (node (lf 1466523) (lf 9298023798844391161900) (lf 1466523) (lf 1466523)) (node (lf 5973401673) (lf 698136016694919176) (lf 5973401673) (lf 5973401673)) (node (lf 1103514964915290292) (lf 9002839847275296391180) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1400875) (lf 12885450816) (lf 1400875) (lf 1400875)) (node (lf 1581233) (lf 117659421818926) (lf 1581233) (lf 1581233)) (node (lf 8523604047) (lf 1130522263658627092) (lf 8523604047) (lf 8523604047)) (node (lf 1144052859925168320) (lf 1071934784022577166) (lf 1144052859925168320) (lf 1144052859925168320)))))))
set_option maxRecDepth 524288 in
private def p40546 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a7633385272539469620491a4a61b00ec0b092c4a6170c4497d530990fe239c34a53078cfe152421d43458d16111a1a1c34306ee0d12982c03325b14a160cc9284a6071de415a86eea5f7066c97d530183360c140e892ffa54e1a6a97ec00d02414bee33b805503a11106205844085fb06e408082f985fa0dbc17c4f6d8ab211023c1c0d702051df67b4872d1ed91bbe3c186310ef91bae377862f0dd54be62ee84b8a5ef1ecc2ea808724ee1afc11289199232217e47b885ea5eb19d434c52f38cd60712978c33b065a07d228fc51f0b894bbe0378098a5db1d343bd52eb8e9a199c3bd52e98232037417d835a83bb0f5c1ed81dca5cf0f5419e52e581ae048a971c66309561bba970c4d709ca137c67e519f84ba1ed48cf4ac5810e2b120d7c1990052087c0d752df81ae042296ec0ff05ed4b6e03780b2a5b301bc04e52d781ae4b56037801a8f5b1eec3dc87fc8f531ea431c87aca5a7068c968c68d03b949c61e79270a59f0c5c966c92510e3242c43852cb8d0a1f743d352c98f760e22963c7a70f4a0cec2b652c580de026a961c153029a026a960c4f10eb123ee48788faa57f01bc05a52bd834a082400d52bb860a074295cc683256f100c21c52b58806016421d52b3909223f647a88fca5630ac41c452af80860412956c1a30d121922955c6972553073c953c72111bd229e94788a6a54b11c422b8d92a547081c13b52a189aa335a94fce8b0586381a456c90b11594a76204847b007210ba94dc6490f7a1d4c2e2529986d62204490887492270eec1f348139226204c4648614a52f0e441f4529587261f12949c40108294a462018436a51f243444c528d833206ba3e2c7b30f894a2e03281fca50f1ef49435289880219442318414a50f1d3c2e252858586194c01681b0a50719442338698a503081c03a80b28147035c082409f813e002c0515275a4ea185293fc5e3083212c293ec149078604440b9527b82920f1c0578174a49b0eec92652798ee21dac3245277873a1afc3e4527587d649ce46688cf111149c6103829b04f9042e2a688151079041e083800d02152026009860d0169201e0048809100d49be3558490a4db004c03981250ac61712935c91f118d20ae485882a8893102c2b4868b089149a61ee87e2a4cf1cbc338869aa4cb194c0d7452d8a3a14b42e25263867648ca930c07504d202ca92fc7930c461a6292ec17724b7048c92cc0130169495e0c985e1031948ae00280012455495615c8388a4a7178c25a525185620cfa925c177249602ca927c043021149361c983eaa497004c0915249921a237a8f9c14d23e5491e1f68ac7248b021c547524381ae04923f1c7bb0fc5490620481a1008a006a47fc4ef0b8923be48688ee901b203447f4de99bd637a42e2523f908e238291ec66b008a10b291dc177024248e600980b2a46f06141554847921e211a91ac177017148ce3a687aaa4630afc1ad522f81b20e22916c0d7234701041788108909b05dc8d148119022213203dc15300f548ae328869923d2105a45bc8f5116d48a603b80b4a3e717141ba816a907347cc41c512f8ce219cc89744438816110a222c40b0889489e343868f04f1485e2059216a44b479c6eb5223836a006a906d20d10714886378827ca43f205c41f47c38f661f0a8d1c0b500260482452d1a3114948763528718a4370ff482d52198f760774344868d0fc5485e3478444a42b068c0ee521381ba0482908c0d70241483e103829904f9483649088c6a41703f407b801aa413081c13e52078bc614d2902c68b2407102c224520188161a3c22451ff83461a3c0ee51fd89de14ea476c90511d947ee3a68778a3f3177425851f7921e2242458c921116147d641788c8902f205c452485d922a21728f9c921122122d646788b4902b2054459484b912a231442551f18bd212da8f7c3a3239947b6435890b106147ae34c91e99122243c47051e7829e054c05a51e590d6242c48b51e38d0a1c628f0c20704f1477e10386e1036e08fa8eec62d0f4d476e31c863f0e314766316862f0e31475e40c891aa3ab01f435991cca3a71a143d351b5873646d28e8c34706fa0a028e7c1a5034e0e228e6c207048546263da86f52311472e24685c4a3931ee41d886e30fa1469e3d991a6a3530ee48d451c7a3560fa28e2c883105f245441751c383660ea411e51c1859e46fe4418869922a21a28dec40d081e17128ddc2d5235d46e6072875b0a6d46de35d8224a36b176435d87c8a3670ac48d751b1815618048cb51af840e0ea41c451ad828e17640ad51aba332220a8d4c2af062d469e2ec87c6a34b199c2175191908a1c86486884e8e3f1c7c31b8720911702ac8c8481b9036222a469c7b50bfe1f6a402c80511a618aa8cfd19f0fb5468e47b8926a34309748cfc92710c723dc4314861924221828cec0d70035466e2778536a333245448951918f6a46428cbc149052e0ef41f58175232b22048c9c9211071464630081490dea0f2c3ed8175231f24a4420c8cf1081247e490891ea31b01f4121518b875208fa8c4c3bf0bfe1f6c8c3c3eb230b247c4908880903f0eec1c88147050a0fac041888902ba206640c883487df20bc48a881e87db020c0428b9286bb0fbc1ae83eca307122c25744db89b6132e68984cb1a6546061a783b907d9136e26984db19fd45fe35883830b89) (ReplayFast.packedGroup 6 0x46de33b9300a36b00ec99548918cee22428d4c64d26b945fe33b9266924319dc9e0467b8cf64cd248ac39d25ed242e0d19218920f1efc8bf48f9873a46da47bc45b274523d6204931091bb01649b148db88064c1a46cc0592701235e0cc9264919f1ecc93b415b828e056a0b7c14902dd05d60a48174835b06640d641ab833206aa0d8c199036105760a3815c82bf051c0af4157828e055a0acc14702b1104e2008412919b0d2c8d44173829205ca0b8c14902e1074e0cd81d28397066c0e5443b880610ea0e7c19b039d07360cd81cc8fb31ed43ec47d78f6a1f5a462c29923bd230e3d991b48f8f1ecc3e3443d880610f23e4c7b30f911f6e3da87da911b119c98740d5911a0352421c88d108520de446883690ef233c43b487f919e2332407c87f101d00264628008913f231444f406d91ee01b2410c8f710411d2e485874a9017242c405486b921621aa412c9151049207648a881c90f3248443c486d924221b2460c8f5120d1d2e47c874a8c57237431548bf91b618aa45ec8d90c5522ee46b862a8b4f230c2d348b9917a169a43dc8bf0b4d21e645c85a690ef23042d348259176169a1b5c87906d5208e43d836a903b21dc1b540d5904a0352405c82301a901b640e806c8013202c004480f901e00229ecc63f0dcd4f5e341805927ab130495b53858d0e110299dc05327094bce02c933a868b102c1a241dd83460772960c1a125e54ae63de92c0835f19640d7527b80b24ae2937c40d24dd1d66300927a81c7054407146b18f7a1d62109c1a504251246206849082d705340b541c583420712215c409085510c6204843089f71efc35842bd834e0af2207c40f09f5060e0a781828fa31ee43e851a7873e469a216c409085910a62048428888f1a2c223523d881248f28e4c5e923914f4e02980591f654f461be8379067d4f3e08f93cd83aa02e221bc67508064c7c21b53cb89de15aa9e4c47927714efe3a287688873119c21c41d18cee066c9df81d0848f0b7c1c4424184820dc4123535f88ee11129a4c7270d254c3e017930ea65705840818013013149263438444a36719cc9df930a9edb11e42058f6c86730ce40bc8120921b19d49a4924925e92266331935e909f066c33a840325ea237c486884f11324cac0e8487d87aa46ca41ac83506d6233c43e534381ae4d0a9e3c2bf0211216643f8858a78b1f743d453c387b6064a9a4c19b0806213c44c81d1269210ea9a1c33b02494aa624684b4a4cf066c933824f25514aae1fe8192921f002c05b48b38d0a4d0a448c19b049e1cbc9554503a54e1a5a21cc02f250647a49874415805e100c4288859121e21fc44888a10829105e017840311c2237c487890d1122226420ac415082e10ec21c850f0a0617e424485a7116615329e0d2bb277f4a9c34c53bda63a1a5a9ddc48508894ee62ad932c9edb1a2c7b648ab91922454455530f8802194498753b7846a02629dad1c507c94ea620193a8a7674a1c2e280df09f54b8e11b92e28a5f0ffc0ca451f8a5e147a473c67311cd4ec62008416a75f066c0e85373833619dc9b9533583364e1412a9334a6871f743d252d183460cec968525f8cc24d0a473c8e71212497a310c6210d2d4eb60b08102a75712ac37253a98a8610ea98dc19b2635164e2948592916722cc48588bca74f19dc99c53a58ca219c43978696a6ab1d343339354a747193c97a53a18d4a1f7438c539f8d4e17129cec4190b214e6e8f492f4a6bb1cd434b45658aca4d729ccc8590c5621fc46e451b8a361712223c40b0ad2111a9cbc5e30a6d4e562f385c4a7270f8c0c648eb921e23aa482c65b0a221da2479c90511e54e462258064a71f083413b490190b21da443f8900a71b05dc091538b8072019243ac92110ea0daa9c4c3a905f54ce60cd9338a70f1d343d253858cf6131c95b53838c7e1c729c0c30326754dfe01a806491ab1e4c46a88588a7b14ac2cb45398a7216ac29e536f80b24dba9bec3a3047910be204842ea6f718bc38e53798b7616d42b5537786e209da9bac03300c94dce18181d0a6bf102401f935ea6e30b8c16b8388a6df4cbc99492bb83364aea9b6c69f0d854dae29f87a8a6d305840c6536782ee02d29b2c63b0c7a006a9b1c40306224c1c99d9329a652227a9b0c177257d4d7e255842c895312a425185c4a6bb157c2e2535b849202da9acc1610076026a19bc1d50f510cc6198833707114d5e35287cb0dcd235643f8908912b243c46a862a901b203444a4903921a240a9aac53105d61dfa9a9c06f016d08a601d816100e208a404c535187fe064a9a7c19b00964aee34092baa69b10040128416a6971a9438e53498a7e4d1e17f8124a68b4c6437253438e9a1f2c3bc5341905e20ea3cac20f07111e463ca86250f214cfe0129316a67b066c340831103a14cee0cd868303a14ce612681ce8177092405d53378fba1a0c0cd840325961ea431f853f0e3610ec1249335913e4ca40e7533381a60492998c1610076028a997c4030cfe150421d5309a612216211ac23504520e22996c61d0b294cae08a843aa653231442b5327846e12ac04e53258c9a1a62991c6850f5e4c8631f8722a63f1a6498ed28f11bd4c6e12781cea63318fc3bc53178802196c2848416a62b05dc09345738f4e1c5432445718ae216cc2b9531389de15ba988c74d0cce1922987c50b082d)) (q (ReplayFast.packedGroup 6 0x19d495b8651263d08dea0b87e12142427c26093d70ca24f8444d928f05fe47dc46f812527ca004c06b8733201e429c017823711e51f860288893024a0bfc3f093ae91270144009815101ba1f849d781cf25760bfc12482551126049a479d29309260272449c89327ae4a3c46f823527ca42ec9e290b6846b1c943998e250f521eec1ef823511e5389686b823711e748dc04c4893a18e4f1486147e190ae1c8444f88df27ae42bc32886988c4b01a479681f1068a018c225847b0c4a38e471b90bf210e429486484c100a64dbc9eb867b282e4f8486988a121a20bfc42c8125024e073c00980dd01be092499193ed07be1f847a785c48c4b07c4031844b0c4a428483f84c10cea4f5c9f0928f05fe237c0928013264e4c94853462588f6112c3129083210a13040298675256e4a3c46f88f70d364c94845872511e64222312d4170896189417f88930249189602881d1275e189432788570e42227c46f93d70d36431439288f38f964b8a449c05100c6112c009815101ba037c993862505fe0c14093889327ae19ec94788df0d364c9439290d724ce4352449ce3302f205ec11a8099013a05a42518e308c4b01440e893af0c9a215c860889f27ad01a679681f1068a018c225847908ee01a483f90a5213e014432888f301ae0494114c2ff03a101a603490c90276405406b92e502c2040c09281790562112419f406980d238947139085210204ec328900b01ae4b949988161020608a4092817909fa0afc1588389046a0bbc04f908b0926104c44991f711fa23843b48625250501a6028867700d242c4328938105fe049434c801301ae23847ab901323ee00bc944406980a204ec03486511eaa4e02034cf4900d240427adc5dd095d3d5e2498499013a08dc8654f5592420bfc09280d7089240627a7c169276d3d260e88f490c9e42e27a4c67703a24ebc325864d0e4242d446f82370d361c943969357216d3cb60f88345089647ac7aa92c71e5a03047a88f491e9e1304029867527ae19ec32893e1251e3d5c49082ff11be3d6c9f293118e4a499a796c44b08f64fbc09d80c11ea23d2479684c101ae4d1c9f052c781823d327aac0c11ea947ae0f88345089611e423b931123d6035c09282ff01824ecc9fb51eba7de47ac96353ef81823d4a8f5c13b20163cb480a867723d54ece0288f55270319440e8531181823d3a963d07f11e7429433b940e868b0d1447981e7258d23ce9d993ef068a4c44027927703d2079c47984c1018e423409a9380a7b703e40715381a12a424c33a9375256e3d2c44d928f23ee237c996908f253a426c9b1c64f0d314cb601593daa62349dc82580530982079ca0a52ff8cb64ec2479d0a1265a42f21a2c8f3068a4b1e7da80cd26ea3c72828d3af265210ea827c11508750d164798fbf27664fbc7d38fb3068a3eec33b805503e23edc9b9941110ae1c8444f88df0876150c7de812d1f2a00d426b93e50d2e3ee432590498a5210ba1a2c055068a4e147e38fc30e5a46dc0f88fb691e7110c9f793b311e6412426090bf21064b1c848867725fe4e9a824cf3b009e031c84a909120fa19ec9f093d711ba426417f928f213a237c3429233213623dc99693809e77412c260936291e7110c9f793b303e223cc0278f3b098242fc84190a10cee4dcc39088df0182135c9888f509e7707c49f7937501824fdc7a894111e9923ce825904d20864f5c33a928f11be030479d92f5264a194482788992091214e849854521391886826904320a2014412a872d039e214c39088f311be1884384541986da0d1a9f7d32d27dd505e33b8683217d42f609a90bca7df4e2c9f75415a09a411433a873928274adc98e869aa6c7410c028904b26c64112a08c30327c1503e84f900f214a10e4851540d8566038aa05c50b2665502615b80e2a80f178ca02c5350b7612c2829d04d208e412482990430ca2014449053efa7de42c423190c8a8070a4c8c4469d91be1a6e34e861f0d35469629891a4a803183c0c153ff891a01ea718ce311c6617128e8c3d523a14ff61be8346a7f70c0c1829052a7f34ebc0048856a7eb031c0608f4aa76701940198039003a003409282ff2766110c9fa8fbf1f763c747dc867527b6223c8fb872111c24bcc9f28fb30e72079c7da53f58886019401c8033001a049417f93b327ea13049f093f7818e03047a581e71e914fd60608f50a7e747a49f253f1a54e4f929d9c443276642fc23190aea7df11b423090b28c2f185c2e253ed80e6128c9375333a7ca194401788e123ee4ec2988c69727ca193485788992181009e83e802727c24c44034c2ff2485009e9e984031f6a41f47a5819b24f64f84034802711420bfc999880ea7d7464c0b953e98cea4ada9d3c051274d4f9e33b81cea7cb194434b53e38e721cc486853e1a4f64f7e99492f2a7bb1d3445953db89364a229e0c13b1f294ece22b844d21654e069e98fbd212642149b1c683049a4ba6974927aa6bb198c21650cf8e721cdc86753378cea1ce434d88df251e4adc94880531f7a15047e35335885a14ea995d2f71f76130c8615311a7a640347ca900b261f4f5c3419307849a4ba2980d1db116547ae24d802b0ca247ac94452f7898212fc7e152e9914221640e752c7a1221ce485f52778d1e1102933c685266d499606b92e8a43346f49d945738d0a15ca8efc68d258d) (q (ReplayFast.packedGroup 6 0x45948ba9003046a44ac02886510cee07c48aa938108721a64181903f11c241ec8fb884701ae07b47e0d0d7097300c49d881b109fa4f1a11ac677046912ce25985ad09713efe3908fbb25e6004c9a34fbd8d06016412784bf25d13eee34180590e423ee69ad81ce9f6f1b6c3a14fa78ca24e6c9964f9584e63cee34492149b9b006c08c80b28a4b4fcc996451b803602cc15b849787ae0d0224ac4f90eaa038a1a2c67511c2237c8fb928f2512133c95b406d8a4a146a013c02700da0d149008fba868b01b40138345089607a40f38fbf1f6a19d439c869b11be238c94788b7092a3ef42a384971f4d151e02b93a8892f3edc7de80cd1e3a112c79d8fc7266e150426a858709fa04ec8094495868a112c03680271f7e19d40f38fb50e721a6c46f928f11c247dc0668f1d08f63ee43288dcd25ee4adc948800100ae4a249d88fa709ba125c24c849509fa13ac9988f950a223f146e885471f8d374634692629b9b3efc23d8fb90ca2112c0f481e71f6a1ce434d88df251e23848fb80cd1e3a018c6e68fa700ae236c8268fc7099e104c94484fd005e3e540b08107020a0acc009809907524f7417a4dcd8d12033478e8675089641fc26784dd092e126424a92b7245613f49988f950a223f149318fc7252213ac2a3cfc51f8237346e8854710f224443e1861d0f9635a283fc65108264a2427e802f20274cc47ca4f3b9f6e4d0c9e0424b845e1aa47d9406da0260d142258f3b00da11ec12580530982413633a92b7251e237c82690538e721a6a826c7e1211d01b68098f3b00a613042198345089611f401c80c727ea42548498675256e227494788b711be4c9484b8663095610c427e869b11ee139403685410b0d412e06b924ea08f1ce43969098a0870ac4179500b85724ae279dd01320163cea80cc20f0c9140562a28792a027079c01350118a6210c2807c6370dc9402e90080269f871ab47d9c07104251a4e8f486929eaf41147aac13521193d3e30981929e9315f46ad4f3b818e4242796c533021138de0c6925702d5389624c928891e70f641c448938c26063a34ec4190209189634392028c430c84092441780aa4dca034c2eb0a65009e0348027082d143e2ed85348977014498744179f7e092e0639094846f176c2e2402780d20d14013844b0976092c7d98fb51f76015433b87390d36237c9478237109d092e027824b20fa420c39c84c10d39092e02786212122130446e867b27c2092c20b90988977112c23c847709763ecc7da8fb900aa45fc3288fc32366074420b8fc6897712ec31244bd87fa065225dc04f0cee1884849908f0ca24a0c8d981d111be427417f8721039e09549e29098804f01a4013834484970144863930f213908d69d3873927e101b63968739213242749ee909a804f07d42258235004e37446e68fa71f663ed47dd819b0cee1ce420193d30d3645fc47088df23ee1c8494792f3039e49ec21d82ff0492092c25d84bd248604947ca80d311263ef423d8fb9265a00bc99988070a1e13ac036887a91270bfc7e1932f11263f1a013cf3b004e41f484187390982014c34ec6752825009e02886770c42424426093d70cf6009c947909911be1a6c34c93250e4a192c3278651212e426c84786a50f964eaa11ac063089611e423b82351f4e3ecc7de8fb90cee194421c8f9501ae490c17f835503a2042427e922a846b08d4312c0c720f908d63109093046a423a310d3a70e721c8434e42358cee014432892830872074446f82ff0e424e9c8229243201901a61a2844b03e201a411a8fbf210e42943128621217d189626094108c4307c423c90c9026a429220ac161020d08d603481f1068a112c11a8fb31f6e015433b93730606215c44f81d1046f112c32786511f8a3ee494e84771f7a4ea47dd423580d20d1411a82370cde19d49019082846f07c483f841521021944027844b0d32237c947823727aa420a11bc1f120fe11e411b441588f608de09a9084846b08d411b8414882f0bfc9e2441583e2427c328867708961a648d988df215a4a3c9eb9205214108de027844b26e60c0c42b889f27ae04d411b8479270242ba11bd381216108d602781f1089611dc23d82352142428c26088dd27ae19ec9f090ad251e42a417f868511be23dc91990aa846b013c9b98857113e4f5c85e406983e20d14031844b00d237446e68dcf1f4e3ecc7df8fb70cee08dc7dd93d30c4a3c74310847d1f7215dc328892103a20bfc09281270026037406b8f95082a105c0e7869b049208d2312c1f11f6e08dc7dd8677089618847dc8651265a248444791f71f8e1c8494788e1039e49ec34d824925ee1c94399868526963f02310c1f11f6e08dc7dd8677089611ec7de936f1f8e188431288df0e424a3c0e7927b04924bdc449c7dd264518969b78fc70d361c9439692671f85188633b82ff275e4f8439088df09ae1a6a11bc677089611e423b8fbd1f7210e49418f9511c2035c8fb8125265a0bfc78e9381245613f4998406983e20d142258069209a410c8238677046e412c26086210896412c9eb928f11be13049f093fb05fe014482693110d3508de0f8844b08ee4814829406983e20d14031844b1e5a01a43128237217e421c85984030982014c9eb819b282e4f8444d88a105fe216409281cf01a6035c80a802f014e201a11bc2372106420426080530fc3) (ReplayFast.packedGroup 6 0x49be07282f8a4cf0bac377526387961f6491cd18f02e948de38287daa4671e3c6ad523181d2056a8f2d1e5059d47ae1e7827c8a3314642e251b38f1e1f628d2c115062d45fe414813e916b22d449451798d16111282bc4910b8920a641788289de714ac3774eed821a1e141a04ee783aa09da024c0491dda016402b8ee69ddb012477980551dd90126024804b009a415a859c65f21654356018909f10964c5a7e3c683039d3e4629f81289e33036415e4823a2f20712094c177247204a2027c67700964f9c9d782af07820974431882280434354010804f1e32032c0678fc71f21144628892fea0a314fc17f9050a2fb19dc941517b90ea216c1125179812e041a8bac639270506ae16181aaa2db48c40d842318cd608c28aac55b240512e632f84b8a2570e24878c751057910ae01f842aa09311d482450d78ace480a869c653216541ee3358045086140fe039926ea0071ab4109455781b6103a2a9c63f0c5e1dfa25dc329242108c6022842e8043013c78c802101963e42023c5570aa61712010d179009e3c642388021009e3c64024804720f64d848014021809e3c6486991790462435c329802122f619c40278f190e5a031434b900311c2237c423872111ae06c410a82bf236a40fc09b84bb22aa43c496d4fb980760584998878309fa0afc7dc93b08463013c78c8231207e45b48018137018645540f5912aa2db08c481f92bf0977013c78c812b097508c601e8230a2cb09549f34021809e3c6400e80230042435c81f8231809e3c6406280cf200644ac0b0823125dd43c60f2824927ce43c286ad003009e031478c50d3819e44aa85ac6710e5a12fc85a50d1a51e12fc95b50c7a3ee238494150c580864692861c67d263542fe0b092eea17b14fc901509f858a427a85bc65f2525427e32e81b0a09b122c27d4fa785620d0225dc17720f5013e02790b7097645b423c9374897712ec33a9178897745e485b803300ca427c85b804f209a44ac225847b22ca42e47d388df21e21c8402c84bb039e400c1249352a177243c03250b98e72115c34b50b79f224134066912aa16b4ef495b46938d264a4a7d3c463209a3e9c89550b38052086494650b1805e0b0c0d850af80aa0c0c9d7509f809e19443279165253a45f27d3c7391f4e3e4485787e100a6427a857d04d22561ce433a84c1213f400c840909ea15722b445c509f83c6435a844c03108a206c491f92f4a1070ea48e65013908e238434b4fc18062197c80982c31f73225c40881b0809f45d40278fb922da420c7e09178a10f0164341931aa027142c9d84fc1a1ae4134895867508b6194c7e0901322aa1a640fa88e111be068c8fb8847251e4a1481f80d709724594204801b210e0afc16281090a6245f2843c1ad036208640008f91256e01bc26090029f834134895801d007200d40199165207e3e4428582191f81404e0f4901321e1420e7dc916d009e45d48bc901303c643c2809c45b00b219d4826912b0e7212ec34d90031f8b237c9478fbf0a7e10ea7dcd175209a44ac7dc801d007200dc01a803322ca435c81f8f910a1608648bc8fc188ce42927dcc04f22ea3ee4801840b209a44ac7e090f100ca112c23b916522f2194433b87390d2e14944708f9123ee01bc840888d21ae40fc0d0919c9f8301940d1840b209a44ac225847722ca45e439c869b11c247dc446932d207e4b5c7c84fb9809e45d4826912b014a0194225847722ca45e43288fc50e7243c434d88e123ee211c446903f01ae078c7e0404f809e45e228dc161031d013e027916d0a36420c7c880331f7243c40328fc588963f127dcd07b213e45d2027d07b0a36400c02791750a863ee4878917903c619d422d90d70876194c8094fb9809e41348958683260e428228dd0831f2241ec8ba908721ae42242258fb921e207a48bc86530a3645b402b85430cea10ec809d31d25e9146e0d1844b00de00cc205847720264594840867122f63e54139851a9f73112c84390d71f7245b423b916522f2404c33b90809f73015403785430d0610ec45088591f7142862a184550875421e0f79086a10741ec8ba90a1210542a601b8064a14b197c946884b2761428e98e843aa14345d4225907b209a44ac84f90f1026a45540f790d722f200a410c86530cee235c42388e10e721a5a84fc1e9210d422683d91752107019401a812f207d41fe1bc8242a09b413483f4fc588ee3f12826d089210640fc0f881ed22f2455486b8677250a48fc8265089889645e4231938b22c9420e841916d211245d423c937ea107420c9bf508b86060742841d08922ea11ec8b291792106400c029844b09821f82844c0352106400c844907b01ae422c8b6805300ca112c0f381ed22f243c486b86531219422e2bb908303ce0194878844b08ee3f148bc508983e2421e09a9154a10745e4843916508c6421c8419164a10f07b486b91790ca6421c0f8915503ce43c49c5844b08ee45b4826805903a2237c1818fbb20f6004c48650878cee41fa841d17921063e440f390f10cee4cb48fb88e1209942160098108a10700cc037901303ce07b487890d70cee420c8b284632101420e9c886530cee1a5c46f8fbb22da11dc03250818062194c34b88e123ee211c949928d09260854982507f83ce43c2826c1ed21ae194c34c50138e5a1ce48bd8fc7a256099c9a94fc580c6)))) (q (q (ReplayFast.packedGroup 6 0x17121b2c66101010c6e33a865125ea009447088df23ee4a3c9d8857b021d0c6618d836706310d8e1b2836310f5036606c90f0a7cf012c9f344b9a3ee211c25c5011808640429a4c64d26914d16089811516354b0e0a88153290d48962ac87a89cc71a1c38c4ddd8cc24d126ccc2c90361362e02c90b49aff07ac17b45038a06073a504d2251412362c6cc80c71afd373e233940a9b3351f40344a0980d2053c95f80691cc628249fc949108964b0c2558d9902a6053404c8215092637746e78da38cbe368aa48d37500d1398e01980689b3338a473180311b3119ee02c867a9bbb031c6ee4dcf818e373a946c0310cbe4a32a47c6db01354fe60a6815327f13666504814d02a6026c04c8493042a08ec714865f1b31523637280950dcd42c632f90b0a90f068401e801aa8fb053c95f5225819e031491253f9847602629b2c4cf2525413e390928f209e4bca8c8c65125253ad63e58ea187f61fea482c7a1068d203640689049ca31a1438e4de7806a04126e1d1912519368e0188d99a16e225c408928c941305440a9947d1b86479c6f39487081200fc9b28ea10982366400d93f9141136666cc94871b46112c8f38de726ca3a8426080531d6a19d495b88a110b2053c0d189651ca202a40e75365a90e51f46e1803f1b3211dc9b284449b33479c6cc8de6a91705440a981a300355226019809aa90f16c42e184af23ce379ca3e8dc3258600cc6ccc0c51b3152162e1814d0b62054c04f8099290700fc257547d8182479c6f354558cfa1cb4292c4630a494fe622b8eb4a743180c0ba52418c9a1a5a859c5d9073e1f2273cd19507d139be2ec87c89ccf05340a7818c9cbb20dc48e87c89c8705340a78df49c1f06d4032484b8062197c42590b29beb0ff40c6484b90964a4a6ebc4772491368e0a88153081200e400d406980d2479c6eb80c71b45375e0668068832305340a781909b5f08f43754a27a48207da4b0c14d029e063a49ec04128a924b631f86ec91cf1cec34293a0909f010c3c1410f809a10ea040c6a5255901a651380691cba520c0348081017706840d181f4810339bc51380691cba11b4040857702a2054c00d8409081611f47378a2700d239742368065010300e401b80351cc638a47e08df480d3289c7378151029e01a4091812105fe0ca41968e431cf20204a45948503a239ac02588e11b1647dca3e40818b7e15dc2dc856b081639e433b853f02a2054c0a7846d00360684714865303a2239c02888591bae02ec0e64069944e05440a98e0f290e01a420480810036068c72140698aee52240a8814d0b6216fc08280690205020670780551cde19dc513948708da36bc1c1815106e6054c2049241003608f471480290ca602040998d8b08ee213c733408180aa066c0a6814f125a24f44c589610102043c08893f8a90f521c513548b88e6119c6c580391cc5521e7079487006a52260978df4a90f383c0998d8aa8fb00e401a8e63111a37d2513ce6f144e51f4a4384711b15521e01c84631cc551f67378a27290a00746d785c3029a16c4a3e8039006e00d47318e291bea12c4996849b112e20440d880e900c62ae2a3ed47d1b5d521632886531cc601147144e6b8ce61a62513ce6b02a60544513801b0342068c0a6814f03ea18741fe8190944f36bc2e185b10812398c258849b144d520e09e8d8aa9030bfc979536582a2054c9b2547f8c6e1bb2a3ec0cb1b1551ee3938694a8f3112c34d5477893e11ac94954398bee50e2a3ac3bd07d151ce23b81f6a027404c46b5471822605c2a37c08902b951b636386d30c9151ae33186610a6551a61dc831307d2519e4388884a8cb1efc35585c4a8c706940d18276a8c31734918545f883a1212a2ec11b0035516e36b85e909de162c20c94410a66460c93c54598ae215d42778596a8af13bc2c58534a8ab0bc413f5453841a09f2206c409081a12baa28c76d0ee61922a26c201015a5132a27c6390c5a1dfaa26c28728970f24382919ea893023400d54478b9a50d2a22c5cd286a47d430a544382d643142595441887e11f2a1fc667218a10bca1ec09302d550ee2dd85b50add50e60ba920da41a1852a1bc2a1286150d61cd808302b950ce1e883df100150c60ea827aa85f18b431b86ed0e8550b63538490a85713ac2bd8514a85340fc2e25427871e0a14a13427f8cd2071213dc27f06f209eaa13c201044950960ea8342a8474f4413c54218e0a0972a0fd1850fb1507613e81e50501506e42d886104ad505e0d48220a82b08041438914a82713dc07153bd90c2216a48bd3bd122d50461e586030fb5503e87d87cb21fd49ee072927aa7f717543e453f78ea6103a9f9c7551e3148860529220a7e30974432c84110c94fbe0ea8278a7ab19a433287d0a7a708041448224919f175446753c78eca47929e2c5d10f8d4f0637887daa77b22b428a53b78f321e7c9d9c6d50d9219229d5c3bf0fb14bfe2ff92fea7530e643b287c6916b22d42a6539b83660acc179539183660bca9c1c6f70fb54dce15882f6a6b716d425a5357a3561f1a99bc663085d4c9e3c2810d06854c7e8d587c8a63716ec25a52cda59a1f628f2c39923ca1f1a988c87110794c3e48f87daa60f13cc07148af906e22ba97fc6f50fb54bde1cf85d90d661f22974c1b325ae4b8e3e5823ea5af06cc17a52c789de15b293dc75b05ed) (q (ReplayFast.packedGroup 6 0x242c0fa554185160a5c601537b8c5a4deaa9fc1ff071154f66b18bb529862b92a9dc41b29fd54e61be837107064062a9bc37d06e20bd2a9ac0b1003532066408113162d54c615a86b0901b20342884997932a265c3244a59869e2dc252bca5714b21922a94c2b30035532e1d491af239e0ad432454498baa174468042d585aa32f29f8c5e30832532c29951bb8eb20f1c9f84e5d84ae0c240b742d7873a176472e94c685ab1ff4625880323760b543a082d72a4e1acc1c983492a521b1c369873b06ba220c8cc87c90f8a171c2e8875b032a1acc504819307561eec30783df29e246f48e7952b120e018c6a2841901fe14ec0b584f3289154b62f5816aaa570eac2f591cf237a192415a875307124e742e2552985ae549c1c9834906ba220c42e9528a9cf01f40b542d7aa3e1d0416b47df94b6297ca3642d78e260b5c0ca45b18eb60bea2aac79f29cd0b5e3598a0907ba1eec1d585eb239e0d540c9860f237a0b5c0b584a5011a024c25585c52a56006c23e84f309ee164216bc3ab239e0b5c07d80f507121036106801a85ab0e4c3fe8c4b100646ec1a487df05060a841aa926507ca220c417952d2a3e0d540f895312a6617ac20683ab0b621eec8e781930c1e1f8c48382d507124e7425a8555011a084a9cec48b091a084a16ac37d209a0b52483c68b0f3a11fc9ce84828aab18dc31f87e3120e1eac2aa855f090554c6a8f85eb081a0eac2d887bb0e161c3c16c95312a670f7c0c95531a39e0b541c4552f813a4b649368182aa5b2ed4a638ae4aa571eec93485c50d161d4c2af87aaa90b083414045b18b62170ca4284b4aa4700fc2425019a39e40641c44e4398ee02ac58b47df8ffa312c40191bb2a461d0c3dd870b0e1e1f7c72181950756473ca8f85eb081a0b541c482d99f86084c03c84b485ab0b6416a82b5298a1922a94cc05176a343410094beaa4f0a2c1488b58aa4b00f4977526587764992a91c7fd29ba200aa90d40104f604340e38318aa3f2ed414889151a1954768e2835caa370a4448a5517a6220c628ddd1bb197953d60d981f6a72b058412051bba9ea1d048dd526587722f3a8ddc73b03261acc50486db0d920ea43dd860f07be1f8c8e791bb28020cb422481b3032a545c3ce81250026499406f8491272a497aa8bc1b30752546c2ae951d0f5546ee3dd83df0c1e46eca8b551d856a1d343cb82fb01fe1642a8dc6db0daa1b24241847d00c6102447a8431276603fc2f387530a6d46ee1d486b31412473c36a86c92376528c0ca8169237954661ee9208aa2f02dc03a806f2385545615a8388a9eb0a9ca7a5513815205d2a88c41f0eee19b2a87c6310c5a1eaaa7ad4f50e8554361c491cf04161922a85cd2d099e3432a84d50917de02ac5825509815202b459955079cf249f2a7ac3932a0e1bc41d483490f763014696828b077602b41f28881232621843ac825d168a07fc0a783df29e9541e1d483dd0e260a7410391e103c208faa82c8df251e4ceaa81c03f086154060098124a9ff480c23e51bb840e0ea450491bb047953f620c84aea9f701d410954f9815618040ba54f7852e0a445d954f5847e53ce16a8388a9e3183c1ef87e2a9df1da447e88bca9db03fc0b554eb8e2e1922a74c28b2499539e3cc8648a9cb13c429954bf8d7e52faa71c20b209953861dc91c6a9bf206c1f454dd8e26536e1508742a9b317f40ba54d7875e025c12154d5822205baa69c715209924561c988cf122a24741b4881b07d553461eb8388a99f045c2fe8172a99b0ea40d982a729320beaa65c5bb095d53261d480ff012e05aa9fdc6b927f5531e2ec9434a98b106c33654c3918617648eb9434a9831d7444a54bf810e0892a5ec25d10c22202a5dc16105e5125e1588496a97306cc0fe54b787520a740e094b5840e08faa4ec70d0e221922a21c5eb2885208e01d88228637114418d4d8b88ae362a75ac7411d69490633b9240a16b115c85a50898cbe422285cc675217108d62318234a703119c9c047e188a21f82a1fc667287d4e0e1e49382a8e30a74a4e53498ce24d22a26c64f1cd5366632e8d98a67317fca2652d78bfa51c2931c60324c548c61cb9230a2cb0ea496b41ab805a06aa850c057214142960259164901700c4852462181ba18820a5c051267103560a580d48f6f052c405474b8f6e1d2aa37c39b28dd52be30194aea3670f148d95497873e525a85bc031216d3f1e02c8fc6a75317449d4533f88d24cfa288c02f0a21435e34390d69ba315746e850498086412246dc05711b54fe633293f881b30b7c06c50118cce4042a45c40b29154b0602292c0a8df175ca3754b3a47a226411e54b181fa05aaa57c3cb0fb149ee1cf85d9105e46640ad927b234d52b62e880eb073e056aa55c1d525cd46ce2fd91b2a9530e3c14883e4a87f10a42f5943ea94f174ca1a43078c06464c48f8173060e1f62a49c5d7292552962fa8614a947527432487bd056a46baa50c2070f760f7438991af293f0acc96a549d83ae1c448f04dbf8be2173430a4dbd9b7e36f42e2410b821605caa4dc5fd022605ca935c61524d61f62773c3d51dcd169e24485cf0b4d52661be836f036608fa96ad2d504f9525e2ec815ca92b010c28f9336a92702140ae549185e6521e07a92bca8fb06cc15381fca8030f7ca00540b8602095a9fcc03d0476071243dc4a1094e) (ReplayFast.packedGroup 6 0x55640ca82072386024404b83a9036608fc0a682bf038252cc4ed83b90726471ca2449db853a276c4ec94a1191d51261d4823f0d6651243e285e701fe1d6c29d853909de1652a24c23d047e025c35994490f91575e048823cabab047c1a055d382220c5aab5d56b1ad1574602d81f6ab9f470c1be82f2aad70654ab583932b9e247440d94e91809573e1aa83a903660ac417980ff22ca1d6c3e387c50baa17443598d012b9b025cad4556b857e0704ab555cb85163012ab5c19524ca55641c983e9110a20ac1d495cb0bce5324ab58ceaab9733ac0308583028a0394a96956a8b07160c6a254ed8bce53b2ae4c4770ad9571e67584d11a595716301927cab871f4c3fe55c183660d54adfc1d503e956f61dc834f07d116c607285b0ab7704543c78318ab73183c1ef890aab6f0e4c3e355b58f421f8aacfc38f2b3d56ce54695b1a6722b329dad3b502ad56be5728d450ba6056aab3c6d92acd56b62ff87d8ab57075c13c51a5a34a0882ad4c1b3054e0902ad3c71724d156961c8828b0776174caaa815aab4701f4043816b0bd6343aad0c6db048155b626b8d2ea84f509c1c7885d2ad9567e1798389035207fc11045a3a32602a472e85a302e95676aaa9492ab374d04a4950fd980a2d1487e8d56ab3306e4179559787ba1c5c13c868d29e156563e582449a872ecca538d42ab271f2c17c55919ad6563e3f28d68ab1b1b6c11f558b8722524a91bc5ff246d5626ab8816aab0f0ef4a7c54dfa9be24aaa4fc37706fa527aac2d4af2b07463c0b94eeda95e3bb40b955818b5616ec25b557f905e0a44ab6557d83520be2abdc1a72a510c1e1df8306a443504491093a0aaf301f4abbc7c923ae525aabad199105e1764a4b87c900fa1acc841535b8b524d6aab9c7bf04160e2272ec1492326218472e8874aae317ac68655138c06544a183c911123a0c1ca6f552d812e54b2ab7d555235955b644183ea96b32d64a638a9caad71364686556980fa494aab3c2a7293155961568874aac30f1c0ba555ba3321f22a97c151056646baa95c5d9073e2fec0ad54d98f420d029cac1c11979479e07d943ca34b06a417950fd81520f1ca6c4bfba3ae469a5e7d427101b217c41947df837e4b120e0c1c103250b66048801a838306543fe8c4b05aa200c8f381c1272a0f7c307814f0f760eac16c94f10fbe0e2440686370f3a084c00980752a8520363fe83df0f76312c16a880323ce07049ca82d90fbe183ca78814f2ab618c431f952b2a3d1f7e1ef860f29e2242c3c287bb029e5564ab091bd0726549c93283e5110221b41d591cf0f660ab415a82b3101a1e745e787df17f607e4031801b024a5004037807702d6171407f840e97f70eac1ef860f029e1eec16d81ed037205ac483952e979f2fec8d28bce901b0acc15a837d055a053caac9561237a0e4ca93926507ca22041d591cf0f6630143ef8741101a19240dd81f92a3e018c20d801b011a12ca406d04d2a3d1f7e87e8e5b21b2094c43a470f8832515a16cd56107560f7c307814f0f761c2c387880d0712084c009807500f2060c09285c509ea547c3ef82d8aac317aca8f480d8e1e1c2c1c9952724ca55641f2888107be053c3dd83ab239e1ecc22582ad056a1cfc3ee873b1cb6440443a95612aca0b6c4069022aacb43ec846821717692036334866b21fe43cc3a2880caac3265c32482011359551e35f80871ed54e560ca955907be053c3dd83a9239e183c93283932ac20e2410594bb272a53c41f488832332559caa3862d03660bcc17a80ff0ef1551e1c995472aca1d6c47a86d50f8e17542598d0caacf1d348b2539587be1eec0a783a9071252ec0ff860f24ca0e4c3d986f112161cfc3ee83e9272a22048808e5b21b23d84430887501820c2c12e8bceaacb551c32487790bce46f2a5dc3a9045652eaab0c3a906fa55840d99563848a1d0411e55618c1e0f7c159814f0f760ea48e781690122022caafd1bd0035550e0928182a85305a404b9428a72b0f7c30782832a8507069ca81c1032555762bd8d44838353c43cc879f07b20ac43dd81c1032a556e0a783ab239e0e241d5952714be2ed448a8d0d28da4e742f584b5095e058420d8419276f1de417b41c1a9e21e643cf860f029e0f6415887bb0752473c1c4820904160654aad95470eb653c41ec814f0f760ea48e782b10712082c1c98c0514be49342aa93b711060704a889199278b4f146a2539583264e540ca9527029e1bc41ec82b10f760eac1c481ff2ab94e569ca8194aabb301469683bb249a02b4a5e539587520ac439d873f03664e54179555b87520ac414589ad03660bcca8cc0f501f6006aa15c5d12855479e8f388030ffa0b546259519032555661a78c8aaaaf46540b75519aa320a4448a8d0d05421c4ca788c8b1a5a0d3c87e84bf21ea1a2c90187970fbe1d0aa8ccbb5053a1c4ca78860f029e0f743dd83a9040e46bca8c91e1239e0ad434681b3238652640fe86db2766018c8de81692589479e40187fd23ce312aaaad1c507d553f62f194fcaaa346541f551e7832655448f35553883212caaa8c291122a343438994f10f3e1e643ef94dca3cf479c5da554f8eb64b761d592dca3cf0ac438983dd0f760a748d791e72a3155368ca8174aa971acc3e2554987520df416d823caa8f0ea417a82f7038205948de8648aa8b03fc0ca55438366))) (q (ReplayFast.packedGroup 6 0x87c7da459d832a167454e81c1151a23e43f48ae6959b17a4566548785160a1c5bd459d8b3a0652566c6d70fa116760a388f9075a2b340e095b1180a52ec3f495b30736020c100956d290e0ab415894fb10ea1ed42ce8d67286a20cc42f93d30d661af43e885e91a2154fea9f9486abab222c5f755b18fe623e2406c80d044955f60e3833e91f323e45724ae7ab622b9aab2c3bf07d523e60ca8d6903823014ab294bb07422b34ad98083040223e41589486aacb55946b4556d873620b442d81572ada0882a43c39b05ea0bdc0d480e5290d559660283a1028e2b343d9839f2b66020c1438201298e20b4419885f044206a417a82ad056221d43f694fa9913080411048f98402020c1cd81c12976051c3d994c7105a20cc42f822111f206a464482f507825592a43d48702ad55b6072957caacf18340c14acd959a0652a10d1ab07d546868d591a69a870f240569420959b2b343f48d4315c9352615895d49a872b343ba81c1180a58145da828704021fccab394a7286a350c6a485990dee0f248d09382aacf0804143882d10c22b8a5acc499216d2b8e6b58d6307921bdc12e4acd96b2559c57184d71599559e5ac95672ada3592af4c5e3095d559eab395b383822ed25acc7ed16b1559e3ad8bfa96b32d64ab38ae7038256caae5c60d023e060aab3cb592ace1d6c5fd8d6d267234baac8c68b0f4d559e0e08bb717720f240e0875b234e244448f9237173953ee1e083c9191d46ee37c91ba97671a343d34819903224a257dcbb915f657e45d954bb851e0a1c5d94bfb97f6531aa43c80d0441502e41d883f103a218ca054b598eb607045ac43ef81060fba5accc07153a2fec5ac4b49878e0f245a452e9a9f60e224d6c5bd0b5e14d228dc0cb1db507060e083a92c1217b428d87d10db24724266451b836607041d4851b0f9657b228dc1c12c1217b40a6851b0f720ea44d686e3012e54b40c995a905d60b7c400860f237a4ba24d6c9ad099b358c68684cd1a594ba61ef814d03660ea417995e9290e0e224d6c1c10f824ba4a5d834906aa4994ae5835d1102247c60289ad2b2152ee0d981c10db20ea4153823f2b52559ca5d96098a360652a50c3d905621dcca2885552941581e8e283e8821717f408555ed840e0a6411f48299052051252bc5d314ad579e38f8690a5d3146c65e51098ba60e4452bc0eb02b526b691b8d2c8f9b02f477a451b83820ea415283590366146c1e7820725d2470c11f82b50dbe1b8c3e582f9261a4d6413e8277002e020228dc3a903820a941ac81b30fe61ee428d87e922120ac48b282f325d21dd43b687730f9a1f2c1c181a5041609049989577068207643248a570f4a26b453391bd07921834a5b896ca213070415283590fd206cc3f98215057e358c6b581fd180a0a3c37b91088a3706cc1ac82a507520ddc1bc83d10a3506fe1d481bf2bad190631d86410e31578e1d481bf2bc557766a280eb15c91c6e344871aab0b180c1e582b1067e55dcabcc785021a56120acc08502b154ce1cf949285b31bc4a0841c183820b641e995328bdf0e7c8d642d98ffa0fd40e0c1c10bde55e4aee95e713ee27d40c987bb029e46bc16c8194abcf55e43fe55838796180cac19410abbb55e42f7829d100555e61fe95e7034617bc14d82072af206cc8e1818f14be5772abcc5ef053655e46b454b3879652caaf3c5ef05360d64b035575873e55d2abbc2b1067952462ff930e8bdf07042f78cbc85b30df415982d88bdf0ff42f7525f80fa57b2523c39f0bb255da41cd48f047917beaf381c1075217bc4fb89f50366291c15882f3032a03ec41c4a478bde064c2f78a472b721ff2523c5ef2bce06cc0f99603038227d44fb8195107306cc1d494908bdf579c6b483a92c1206ccb07961105624594179875b031e0534af4816101fe059407a91c304820e1495e86b324be26b44b691bd148e0d0405485ef0ba204340b888390f8558460d981fd0366068c1d49603242a18ec0c79491abba470c1be9490ac1f35a4af39579aaf20614572560d9db2032c78f4ecf9db20304767560b8ef20bd2b04d5e72c0f06cc0fa557983660ea41cf957922ca0bcc3ad80e5234e475c8d655798bb20e7c1be949923861accabc5605815a34b2b01c1b32b9f0ea401a80332b9d53262f394c8ac030e242e0807aabff002c05955fd881e17121f7d49707de0342afdc841125252ba08bc5fd079646cc08b9582abf30f1ca5b55f78e0a34aaafac6f91a6145fe1cf917f235957ce16d8388abe321b441655e787fe579aaf7c91b103252b2af6c819292d57ae0bb807aabd30ea40df80fb05e5579e0e08cbcabbb0244aee55e590e20c62af1c033047952ce103827723c2029437894b3274157860068124abbf076c13c55dd87520584045952905e50b668e1808b05b1146e179851b2385576e7b38ef9017a3f52897d11b222e1c9c88c510983ea47fc79d92d32226448484c912f2112194c88481ad0072211c03288e12bb3112c34c55c38b2243daab5d2d303e93ee60188fb8a96f1bdca8994b3a31e5042a50c1d9067d07061f181c0a89317ec9c141c18382200a4edc6d5296d0706ae181c114c62984ab5829d040e06540a68d6d23860244a5041c1aad6081c14e83a9036608fc35981952386025cae083932ab207041df83e9110646643e485d51a190706ab5829d2b82) (q (ReplayFast.packedGroup 6 0x7ea52cc71329e21d343ad8a590bce1ddc2d18997278b075c0fd53bd844e1ff29abd4df0fb54c0e3ca8649203227d44ec8291069e3982932d31101f6499252ccb7b14b22dc45d183b9072617449ab83e8a4cb03d4a9a9453003548e611393c30445343e3ee9264844f088c87e83ab079e053411382b126060bdc17a80fb01ea068468787f90f760e241068a5f0035343e1d582b105ea068417b8223079e06143f68d0f24720754a5581bb067e52743cd92e4a607089c1588223079e43f41d5814d2606506c11190fd029a0eac1e7822726064ef41588795030a1fb468793c5293a4ab40d081f4a78b088c33495bea77b0ac43a69265171d4c0e1138223079e43f40c293030756053415887f90f760e2410680b528614c460d281a304f14c0e87e8223044e0f3c0c2923983aa50dc13c8f35841a02d2687c96d277a299a113cd69044e343a767c60b0fc5390e87d908d043e3d82599d3110625089e11183cf21fa06140e087ed176a297c1138e43166634342ce8f35034e0ad47674f35830a0eac3f68223079e07045da8e43166634342ce85eb0e76297c17b82f501ea05840d084b5091a006a721c1850fda297c0e08bb504460f3c72181a706fa0ad413e827903ae4afc9148b331a1a17aca3684b496670e7446784cf122231dca8a8b329c870eac52f8223079e05343ca82f705ea03ec07a81a103761034a6c4227a1fa06141d587ed14be07045da839d04460f3c3ad82270de2390c79a94ed0eee1dbca4e92bf28c5390e6478b171c863d16a0883cb0c0648e279acb452a2a4f12113d0fd030a0eac0e08bb504460f3c113837d05be54f490995892b3253b498186611ef63cd40968f44ab334afc13e558986fa0acc0d38a5f0d661afc68685eb0b3a4134a4f9588844f43f40c283ab14be07045da8223079e05343ca94bb044e03fc07a816502c224f4acc959f0c8e18d43bc559f875605343ca801b041a0e24a6c86611ce6371410c8e3aab33297c35986bf1a1a5624ac7c015016a518aac4c01b041a1234a6c89198cce12da113d0fd075607045da953d05e606a40d0956d04460f3c0a687950eb60e74a6c940f03fe1f1448c8226aa7b01f40439588a78b24449e25515a326479c16c8d30a9b30eac0a68b8f04f2075c32454c58cca1b9aa50c1d704f543f60ca90fd1ad11e563df8794a8371fe43dd87dd07124996135833ea1fb506c93290fca9230f2ca08918f29f143f66b490fd28370704a9e50fd9ad21fb4ad9941b0de243f2a0dd5b328362b92186c4ef0b16178c20c853285b3247c16c87b5078605248c9891f27420c34052887503fe09f2a0dc2d7281f1acc3a153d38232006a932c3a104460f3c3f682b112c2063c9e982f705ea0104a07871103aa52ac19f8177023e028c77387a5070a1914932540f85624aaa9e9c1d529564aac19f811f27b94ef60ea9584a55752ac0bb9436a5170df415a959729a61922932c3cf0742473c17b838901f210328f3c3c329f10c361e28603295e0c340b950fd95ca531c6b590031a5a524441650039ad60f146454ecf8e7652740dd94c525152e3e3de9514958b00ecacc48ff8bc623fa546cac5151a02145c74e5f80ea400a111c2232b621f94687cd6309ae34b2582cecf018a5832562c0831589088e1118d68897b133c68742dd875606a417395a30441088e11182dd097a061415f82d52b8d21960308cea8b470eac03280fb006605aa2cec5eb0756479a25ed2ab04450b7625e822284b31d348ee877884472c140e085a32b622194a43859d05ba2ed415887b907be0eac0a6838903fe473c2f6860f237a397c3e882f50d661aa40dd85550fc60cfc37881c7197a30141c783bb04b24ef41114e5f856252ec87e8e5b0f720f7c1d5814d071207fc8e785ed0c1e46f4a5086af0422486400d94012aee03d405281c702d601f465e8c052b3e0eeca0d4e5b87be047ca6c42dd8b3a21940a683ab0b461ee4ad883df160a07043f282ab290e17b45da82dd0fa21acc65e838f24ca2becaac88831cb6397c42e8223055a20741008c0485bb07042ce85a3160a521cad887e5055621945da83df0f720eac0a6875b2b1e0e3c9328afb2ab2220ca0793d303fe085c1c482dd2119563e5828cbcaa1313dc2e254bb875603ecacc53d39cbe1d6c42e85ed0756396ca07881d055a46940b58f61127a087c8464a5994b22dea582d60510cb21940c94afb871e0faa432cb050382168c3f987e915f60804a5d88649693464c430816f04ae04340e3833c90cb2d244328b44960b168c3f48c09160a1fccaea8c02a1fb1dd496e45a3ab1e168c4014d65907a20ac0a045a38382563c60294bb0b3a06142d18d65176d216e94387788b4716740c295b3073a301410087b32b620f4c0e0958f297616741d58d630d76168c42d891127a61f2403e85d129da35122d1cb45078e0524a8491930b4621d40b790fd19160ab408694d8ab1f56c4ac795b10fda0afc9ca95c6943f05348de85eb143d58160c2859cab6307046028bb51ad64ce46964eed8c060f2c8c9891f1dd955b6179866905ed549e0bd9218a9f70f5c19f51a5875601f40b091a4a9a30ac4a685487aa4e521c5ed4ae3840246ea432c0a91ad62b8c432951284470bd41c481a903fe088a6b2cb471aca080405491bb1a5d3f6641e882b027d2b9e90a81f4953b4e741c448f99fb2) (ReplayFast.packedGroup 6 0x1b143e787d103821f340b580fb01ea2a34483837d056a200430791bd0da233a436e950a8da350041ed828129e204940f384490aba1b42483c223044e1ee4206814d075a07cc0c983db239e17b43e6816b01ea03ec54686c507120834400860f280246f4a2e924290330efc97f47cd8382089c1d6840d0bda1f3c3e886c5029a1ee411181f303260f6c8e781611002183c8de84cd056a241c1118227081a07cc0c987cf0d8a0eb40e08161099a0df41ed8ca3283a0a040ef82f8899b35fc17d41c1844e0eb420685ed03e61b140a687b90446064c1ed91cf038205ac07d80f5151a200430791bd003612f426647539ec21f347e741c1844e0eb420685ed0f9e1f440e081f30d8a05343dc822303260f6c8e788010c1e46f43a982b51032241e67486dd09992066a4f859d09991d4e0a687b90bda183c8de8161075a1f441ed91cf0712206417d82f7041a167436e84ab094a46940f785c50ea61c5c3ee8ce925721644a7f8bb68ea753c43a987ab120e2eda3e7c6c5081a053411383ad0f72088c0f9819307b6473c2f681c11002219430791bd0f9e25b40b582df01f603d46ac496d829a0eb43dc83db239e1db43b985ed0c1e46f4674877514ce25b2674c71529d5299e159837d14ce328e65184cc94cf0f6ca78814d0c1e46f4a00828124da11246e8801b007e299a4b6c60f237a0f6c1c49019041a098c13094f128021e743458591243225b42518a6788fa2eda4b6d5e101391f3e206814d044e1ee42f681f30326200430791bd0f961dcc3b68775075a088c1ed91cf12da40643e7871724ca539a4b6c773251613323e7c40d029a089c3dc85ed03e6064c400860f237a07049de822307b60eb480c871703ae53c413d879d0d1602942c88cbd06ba221c41080d100b61b462418bb68d8b10340a68227075a1ee411181f303260f6c8e785ed03820a843e78acd0fa21b44362873b12da20640b580fb01ea297c6ac4819829a058440c496d87b605341be82b304fa53640088a8c90330e2417d820d037202723e7ca5f081a053411383ad0f72088c0f9819307b6473c3b9876d293a1f2ca6d46418d121c62206c19503e70ff411387e904460f3c11383ad0f7225848e781f305620e24106840d0bda061414f81d5297619043e7816b01ea006a3e7c22303aa1904158833f12c2089c1d687b90f2a473c0b082f728a21a1495f827a8c8325b4ac28a66881b0ffc158818f075a0f3c4b087950f72473c32087cf2956075420647cf875a0044a2886bd85ee010417a46418562076cabb833f02ee1a1413d41f383e606146748d63168a35ac4458d2c83e70ffc113896119d2088c1e781c1031e206477d837d056a0acc35e87cf099a0eb43dc91cf0dba1b2c320817f151a46f40dc864905f2075c01a81f28c8309dc13e864125592a360bf91bd2a691af61d687d10bd2027c5468d63176a0a547b586bd1a193bee40c8223079e089c1d687b90382358c5da8ae5052a020ca9f48199ac607045da8ae50736089c3ba8d6b2006577469695af10324bfa77bc603079605ca76cc3ad0eea17943e84d2f87964e82674c7f3044d33362138101240d2ede5db8d2b09c633525dbc4d719d1160e2c18cea943f4714a544865aab232f2322c3e9232a5712206c33f02ee047c08c840d0c8e18f43d2440d85aa1e94322840d171d0b5631d8685290a006a113c22305aa089c15088028b4710fc24144bd841a02349ff4217842e1f1216ec75b24dd0b561ff8227844e0d541138349044607049818195032625841d583db0b460b545db8c8d197e0a441dc838f29522204441886d10ba1ff43dd88030e2634bc43284bd071207fc13482dd2ba12196a7887852a410b562d1822726060afc16a8864922b198437645a39ad250c498181930ffa088c401871329e2183c1ed8195075625843d691cf044e0d2415f82d5197a0d7444388212b66245450f95710b463bec6968ccd0b3a4e54a008ed90892131c77b4ccd89a23332a18c1c1260632f41488bb4a8371bc413d53bda9ee2dec14a8cbaa34b51748d2539587560294a9a80d101ea539a8d2c3db0c1a060c058859d234a006c07a9412a6070ff41134f3584f23cd413d4b3d822a044459e52ab8de2029413d52398c7e18dc3d550fd905620f26b6c58b09de0c4e20c9206844f089c18982230ffa064c40182b10e264aaa6acc01b2a6a0834b004ce989a233a2651c17f234927de6518caa86270c4c11388028c6719843734313a472089c87e8223038218cc156837d13ee2edc6468cbf0772064c1a78d2f2952220443684bd04fa09dc38981c71ada56ec1898d59021a559a25ec22302fe469425e49f78c660df491c822721fa088c0c993bd0e26183c13e8223234a0704a8f89f6a34b0acc1c081a70926167450f95348387070c17c49f78566069c4fb8cab2a6a1674651c4cf1945298e34687aa8c6748e411390fd0756053411181c10c6629845318bb7191a32fc1dc838f0522064c1a78e6129520e2444181ff10ba46947b095a301f603d4a9a8a5981823f3a319d239044e43f41d5814d04464ef43dd91cf071208340c9860f0c660bdc07d80f502ca557a319c2230e2653c430783ab029a1eec1c4820d239e0afc9ca879503821d3452c93030c6618b4ab687ab01f603d4a2e953503054c0e3a6860f0f760eac0a687790bce168c8de93030d1a))))) (q (q (q (ReplayFast.packedGroup 6 0x5a2e784968b1e215a9e05f80c31da55a962dd85ad0a6d5a8e1d687d0a61f4c3c46356a1850e2e02b4fc5f527552d76145829116b95a76009800d01395a6e06d8104ad1b0684b4647df875208fc3ef8242ad3317b43e8485b8cce216ab4bd07b08fd5a561cf8b7ead2747fc0fd54ed875653b29edc4f327b55a460308142a5730ad495c54d1829e5342b47c39102b9456e8ad916108a6459ab46c1a5047d5a2e2288f0ca2b7117c235915aac770e4cab24b5587565464abd963a952b1acc5044a8785162d52541ca95150e0a2c5414a9585220a1c54a56898d1e51b2b43c0c91eed5a1626e84e119a14c6633093190dd95a0e0668ed2ad030d643fe567f87260e3c57f52cd8f1e32da18ed2cd063959f68ca8afaacf70efca105679977e303c40f8aeeacef3b440668ef4aceb0ff43fe5673875a51443e8526b8bea49aaafec2b32bf924b6318892cabfb0e0415a95fcace30eacabd82f705ea0684a8c566f8342068c0fc566d85220a2c4c040a1958a0282b35c2b107b20cf29edc2b327b559a631a86430dd951fe316947eaccf0ef41f556658eee0bd295cc76f2571598e2be858519c5148ea3586ec8a33148c28c56618cc61d0aa86c3a92a192b662e585cd0b922b62a81c6632a05597e94382f6acbb0ddc1b682faacb70acc17d5659806a0bea906c5f7241a05caaa6c3bd2a9953ce2aa87e285c30b84a7948f38f760ac4479565782ee038ab2ac6511b152bde333877895e72bcc57b565386fa0dc417d56518b021614670564f8c260652b26c38f07262682b25c3ab029a54a68e79529071159268d5835c95ef2bdc1438b00ac8f094412690eeac8b095488d56438c7218b43bc560b8342069cb05542187265084adb560b8c8e18d4b054af385220a2c57956419ece087c849563f878e50e2b1ec3b917a158ee0b5801b0b56038ab1ccfe301863c02ab6d62b1df204dc813474d85ee1d349dbd56d276d58de8308ef90256409ab1ac57d0b0234fab15d0f71dea04e481155f59fc63c0405e8f76ab33053cb1581829cdf0e7c4179199292e39bc03e959899031d6cafa4b3d967a3202ae9c3c32ba558ce1c99196ac6319a43bd55ffabfe0192b17c665038958b62a18fd2ac570ccc1c455d7836a575ab13c32d06b50cce199962699470ee4651562980664b12b13c0dd2c4b1d5415e552d875e54b287ec13f21fa05bab11c5d928cd52c62f383af012252c2a89c3c92a252b560748ad4ac431834989517f87aa45fab0fd19329353f661e2860302223f640b942cf871a0b3ab0ec3e30325586e020823cac3305dc2b75617871a0e3c5b2539983364e640e6561587261f22b09d3950e9a1b12b08c4f50b894a6e345929a981318b460455d3907a21c4ae9560f87860f2c647560d84020e5440e56098db6535aae9c2af069a574ab02c62d0cca2b9aafbc639264157d607282ceabbb0d34167508580164212aeac09102d555e61ea81d50796180ca559579067d57462cf87c8aafb20ec41f881d10c60ab4abe8256a8cf0d44a8e9230862b0abc1dc8a6728ce0c52ab8c1b52ae1566eacd94f8ab971bc4a9f55c787620e22adfc1b70481328e1a58ca2ab77199c3bf55b5836e07d2ad9c23d0d4a199437240b3802a02caad8c077092156be36686df0aa9568e00980b6ab3f0d2c1f24317869a0c5aacec5e30b8a128c29d55998d660902ac4c7510ef547b68f69230844f0e5c074822724611f361cf87ccab0b00ec0815571812a08f2aafc75709ee0af2801c29b079e0e8c801464587961912aacc29903aa0f54a5942cd855e0b32a9fc29903aa0f548f05357877e4d5aa9ec4f90d6151a61579468aa430d6c0fa5469869651a2a8fc297231154563de82bb0711542e31e86430e3153de009800d013553ae009809aa9cf06d40fb496da326247c4b651e58eca174407791e4a9b30a2ca67c3912b392b560778ad4a93f2edc8eb93a89acf0d44b0392308ebf1d7c44a4c098c5e1c8a601cc031ace3022a31c1b5012a0902601d46318061bd45f754638dee57daa18c0b7030546b608a91aca8470adc1a053c7817a04fa9dec3b9077e323a9d0d193123e34bca0880a5274147560fa91d503f54e863788280a72b1d343d3530387b256d26b3d5f51acd4bfe1eb95caa59f1d34a2787a686d721ac1b5528b80b60342937c1d523a1343e0ea8ee704f60df4687526d87aa075414f835724da210449494af28221e143789422a4db0d5c14f83cb0c0634bc0b980a5021a4996773837d2955088e1cf8222a4430ee4a544e5f84da397a903c29f2379475601b827ea37b07549e8942502ee3b9a8d6c3c50f1e4b3c8d951a5865e09da8bfd193123e3bb41be896ca007081c2068923107625b212fc0e922fd096e12f836904b53bee18985bb24fd2d261e38b489ba33d848da90229aff10943364ca3994623326acc5d92461328ea3383e4976f0e5c2e980f102b52a362ec80f1278d241e277890694cf0ee41f4440d873e17644179199081925b61e59220920f1e142b747cf806a040a3e6d53323ae4fea368c3c3299d1b16316877a881b525c8ea87c8844f20c443582ca844720bc8cc91ad058e469a0f9cc8b1ad61e3c6ab41c1844e0eb43dc822303e610340a685ed03260f6c8e781c105620d54a558389297605ec08c820d2abd0706206814d044e0eb43dc822303e6064c1ed91cf0bda) (q (ReplayFast.packedGroup 6 0xdec1c0849f067e2f2c6f18df31e5a392423b84430ab604ec7264f2d88724f247264de3a48610fc0324bcb87020dec0f181ef093e0cfc20580370f7e1ef42d785bd034242f43248e490cd206ec72b85111be6490c06b855b1e59127e20587bf0b820e1c2db85af03421a2c7b6929b217a393433286691c92394c5e68e56802f078c0f681ef111e105c82988e123ee1c843df85c10f7a0e1c2db85af0f7606840008bcb002e102c3458f6d0ad24a6c85e87af0cd20bfc24f8e4d1c924c5c72b449fa74e0734124924b1bc6377c98b8dec802f2f2c00081e303da07bc447841720a623848fb87210f7e1eec00b80592dfe127cb7a824f2de63a92b7ac1cd05fe48ea24fc3850f7a0dec3dd824904f2073434282ff217a1ebc747855d0ca24ec474e84fd111a4c5c6fe922d1d4d005e0f181ef179600040f6888f082e414c47091f7070a0decb7a82790d0a42f472491910d0a42f47248e4b00a637543df87bd0f7606840bb92bf016a1c646d68017293a127c3328e52adeb392c02992351ba92f2e0f181ed03de223c20b872117965bd4b7f8e4b00a63752b7fd3a700b23782b7ac38106f65bd25e5cbcb2dfb0e041bd81e303de5bd619f884c97972f2c0f181ed03de223c20b87212dea4e9c6f783051bb52f2e1bd81e303de00040f6888f082e1c843df83850f762f2c13b96fd2dfe4e9c12794811bd55bfe3df87bb1baa0944a408e54adfb0734b7ac0c71ba92f2e205838106f6078c0f7833f03da223c20b905311c247dc39087bf070a1ef40d08bcb039a48ec13c86871bae192472486651c4a394aa40c6870e452f2e124838106f6078c0f7833f2475105e390837b070239147308677082e38445e588e123ee520419f8e7b060a4aec97981cd1cd24f243dd8e6d2dea399423b8dd718d639d43828c64adeb000401b843924564c5c6fb84fd1cee0bc496f54818e4239845e588e123ee105c708928f0f7e17041c385b70b5e0684a408e6d2dea39a4205868b253642f433286691cca39cc5e68e76adeb398420b8e110f763f1c97992b504920bfc29f93231cea19ec92e8dd8a9031c843dd8f6d0aba39a47e392f304920bfc9918e750cf63efc6ec4bcb882e38443dd81a12dea39ecb7e8e6d1eda157473494810f51223e0f781ed03c61ee40d0888f11be2f2c7388e451cc219dc9b18e770cd25bd473d96fd1cda4a7473291fb0ca213f49d8852b005e37dab7ec67726c639dc3df917d1cca1a6c47a86852df71cb473a56f58cee4d8c73b869b0d32194473290bd253a39b49b78fbd8e5a39a43438e749797237c44781ef03c60dec1c090531d06393c5e58e9f00b23ef43c288dd060a4aec19f8e1b27c2215c44f92b50a7e049c0bb84c11bc93ef60f188df20a6393c4478bcb1d3e1a0c02c8ebd2dea073c42b889f256a14fc7de86852df53ef67278fbd1d715bee3de87bb0f495be692e8276adef18b43d256f59d7a078c72787bf0f7609241278eb92de71a1439150bd8f7e1ef40d084090cd619225e6c65517992f2e0f181ef03da1efc2e083870b6e16bc0d0840b2de63a4c5e58ebd25363db432586650cd23aac75b8ebb179b142424c84129797078c0f681ef2de63a4c200840b1c9e3a0c3df87bd06f61eec1c081a10f0a1a04182833f1796192432586650cd23adc75d8745179a3ae485e939984921c8a85ece4f060a1a040e68855118242f43c94bcd849e1a7c9cc4bcb9c9e0c141c2837b0d0e09e475c824f179610fc23c8bcd1d56151409d8e1b24863802b79c40b1c9e3a0c3df83850b821ef41c385b706f616bc1c081a10cd611dc94d86491d7a0cfc343830504f23ae41278bcaa35346a49b18ec0ade319d433b8e4aaddf1c9438f56eda51e1c849d38e552676392ab75ce9f1d26114c6cb56e98ca2193c74c56e780b2140a7a9c21b1ea55b96328845125e93c6634481f68cb7142432d87688cff150433f879285b70b6c78c56e38cee1a62b70c44d0932195c95b80012525140e33b8502a34b0df48d24ae38b925292057c0af15c553ce1ea94f2adbf044493e834d1ac95b7624584b4a56b1a0c95a52b3a56606c2ab7c3932add507e1df85fb283e58eab6dc82f0bdd537ea6f93aaadb3176c29956d78b7616b429956d58c0a4b1a667c4e109ba333ab69c5e30a655b4608883c324195b3e2f0816aa337176c2c4919aa73f1efc9cf51ad855e46b2b66c29315f55b2e1c982930d764c7c57d56c987c6593ab63c6cb20995b1636e87710fa146ee05791ba922f4ea43b28916ad870f24935520786ae481a0acc5d702b1570614e95c0ad2b0e44b4a54d3841e534a91bc3c9246d36660168d98a8c30e5ca30553d857654f2b60c38314121acc1b98242921b016448652d5a6224b52b5ac3ab2a3255ec17d4bc9878a2f22b44c3912d6954560a89514a61f17d4987861497a70efc1dd83b917a5591e20581a32d113c2678484631e2159162be8baea1bb43747e48ffd049e3f5286ed6472c8a4372b5fc39d0f8d5af60098104ad770e6c0ae56b986da0d02b4ac39b2d29556e1c9955aad6f1a2c3d756b5ac0e0572b59c66708615ac629382f6ac7f02a4b1f56afa3ae233ab56c3bd2935463693d949706fa463294bc3bd252d55860549560ad4f031c5824ec9819e033476455db8d1e192276ed5db2d4e3b740648f24aa0712aca8156ab818e033c76e56a9a2b6) (ReplayFast.packedGroup 6 0x32c6db4eafa4823a145e5c7411c41114e7238017179639fc0fd8e830ca2005c6c784530d0600940258e19068a1a5a70cc7251c421ccc7424bcb9d06391c02480171b1e223c746868107020dec19f840b08d607ec5e586871d0e38649f28e638e4a1c9c7108e849c33012c6f1c8df0e42073c85282491e592f2e00b8d8f004a1efc3de81a10c9219940dd8e851bc623848fb8e24911f1ef43dd856910ab1a2c3d24049802e1ef41bd87bb07020cf45e580491b1e391c7418e130cee223c7468e191cc639f442a8eaf1cfe1a2c09987af0ab23a0242ac7bd0f764f943928e2123a621547424eaf8cee012c82788de9cc742f43428e870b6e068420485af0f7e17041c3866b253639fc00b8d8f1d061ef43dc8eaf1d16398c0d996309d5f193c6c54e63a5820dd43dc8381127a04cc74085270e993866235845f1cfa39fc34590bc911f005c0248d8f1c8e384c741837507024c2c39088df111e3864225847308d6117c7408e7d1cfe105c96096b104613866a268e8b127a04ac6fc4de38f7a1ee4235944d2c623a2a447cbcb00923a0c7238e1326161c8446f8677002e363c15382331d0a223c22f8e7f1c322f34743488f8c9a391c709930b0e42237c3c28677111e1a5c70c88558e4e3a1a00fc01f0c9a51da024cbcb009221546f190489c1b149c3bc4de39796012442a8e0d1bc6398c710867310aa4d3c39088df179a3aba731c8550e4a398c238869a9cc7237c390934f1bc538360248bcb10aa398c706873f1ca93836706804b08e246da731ce0d1c42398c3268eaf82623872731c6730d2a237c3908e63269e422c72a4e639bc6012c4904e0d8ce61c947108e631ca6383472a864d21161a6446f928f11b63aba845c45f1d5f38647254e638e4a3884339804b25761c8446f81311c3e3874992845f1c32385a710c7bf0f72388270cc7bf0f76398a42bce9d1d223abc34390bc90ab005c6cb8d891b0a215c42a8e231b3a1a1c6c988dd1c32116c6ca4855a6161c8446f8855118201541828677002e46dc34a844b0c46194432787931b22367c2a282310a4e3652711c7bf0f721c943938d9b1c4308cca624857a6161c8446f8677002e1efc3de87bb034242f46c886512dca1a546c98725081619243328d9b0e4e1c646ce404987020dec19e80170f7a1eec02488572b22368242bcde31c421a2c42b4e218096102c3df87bd0f76068485e86490c9638848248e230f5e15648574e23a116388a857c7bd0b6e1eec2de87a70add41260988e1a9c431ef43dd8e211d7a3a4c3d784690ab23aaa710c7bd0f7611cc2358e9b1d2215643d7404987020dec19e8017009238827e3c45f08d63a3a710c7bd0f7638843d38da09c4304c43de87bb0f4e388a024c017009236246f1c1311c19012600b80490d0a368442bc1311c45012600b804907020dec19e87bb0d22215c1818d851c361ea470b845f0c5a19bc3de85b70f7216f429f856d0876226c44f91f711ca4d8c71087790a4e13f470a86512699215e33780170b6e16f49d78857113e378c29f856d1f8e385c0988d929f8f005c21d844b1c32117c70d96eb025a08c42948e009c33112c00b8d971b0a11440968d911b0614a41184de38f761ea25e6c64d28f52f2e00b81fa911f391c7098e7f11ba3a3224fc46d08c63a4220bc66b209107b61a78cc28397115c2318e8e82971efc3dd9480802f005c22590a8802f005c0a581cb1d3d052e00b888f0e4207bc74181e31c9e07b473884171c364a3c3dd80590d063f1c97992b52186052c12482ff1bc614fc9918eb88397005c447872103de3a0c0f18e4f03da39c420b8e1b0f7a1eec24f8de5049a01440a581cb257619bc17f96ed1d79127e0f181ed03de005c738888f0e423a0c72784171c361124b7e44178f7e1eec02a90af0606430c33781cb27323ae200bc88f251e1c840f781ed03c61efc1bd87bb0702105c82988e123ee005c19e849f0cee492c5e587bd0b6e1eec2de8e131c325be47118bcd1c2e15b402c87af21861a1470f4bcd8f7e17041c385b70b5e0684205868b253642f433286691c2a38745e68e20adf338642db85bd0f0a0c149b7856f039a385c12786251c3d492e33b924b1c265be4711830525e6073470b824f08f2492470f56f98f763db470b80591f8e4ad486182490a7e4c8c70f524b8cee1efc3dd8bcb80aa42bc98581cf21863a1c74682492de5127e0f1838106f607bc00b833d111e4a3c3de87bb1c1a127cb788e4b00ae236c21d92b71cb214fc3d78685097e395224fc01703c638340f78e47006e127c23c8064893f04d4726401783c607b40f7888f082e414c47091f7002e19bc33b8bcb2de1005e0f181ed03de223c20b87210f7a1eec00b849f274e073c9d7824905fe378c92596f58d165bb62b487aea4974a3c39090c3275e0bfc0e78249274e17043de85b70b5e1eec2de924b0f5e1a1491d8de8a49714fc21d923b1bc1378e17f81ef1bc63cb691d8dda9bc7223c39092bb247637ba24fc01703c607b40f7888f082e4a3c1bd8381093e392c21d853f1e5a492c19f8de2a4971efc1c2837b0f761a14b7c87229e5b5bb492e8dd49bc7078c9218df31c9607bc0f6888f082e414c47091f7251e00dc72c932f1c9a5404854847b1c9200bc9968e25232236b472984930476027224fc1e303de391c0f6888f082e414c47091f7006e))) (q (ReplayFast.packedGroup 6 0x7463dc87bb1922325435d8b73054a1fea06ac01f002e365a015c68300b21ef43dd87a520a21e9a00fc4530092005c1bd838103f608c400f8d891b2219dc328802b1b26035400080511b02112419f8da1060a0744b7186950896388c9248d9c83a3005c6d086510cee1ef43dc88e111be47dc3908903039a0924094853f0ab61e4c6ca874508ce10e46cf93b11b0619a447d40d5802e00ac6c986770f7a1eec06a88df0e424aec9d78da105fe5bd206ac0170056364c328867722fa36542ad80d51b42248434a844b1c464e146ce40d58f7a1eec42a402b8ca219dc00b805908a224846d0802b22fa4f949b18d951c46367c2ae93dd1b3900ae328845100b224846d084010cee066c6ba810d0f621eec47088df11ca47dc390928f039e4ebc21d93e904920bfc180853f0bf24c8c6ce867b098a1bfc6c0889526a63eec2768d7d00ce00ac00493b12526173c2d388b901aa14443a5401f8462005c0fd84530092007c026845f03a2009432896e50fc223848fb936483a3117c02686751c92074474d841104521a6a208c45f009a19d43dd88df0e424a3c0e793af0876092417f853f26463a5c33d81291bbd07469a792a70821007e118801703f6114c02481a1003e392402581d1269e1c8446f8471082319dc8db8229a64a1c947108e9483a33a3c3de87bb1d3610442b4868b088e192c3d7844b0451007e22980490ca211ac266888f003e47dc47086992dc65bc42248e58803f012422984cd111e11ac00f873d03a2395c2888df283a311ac32887bd0f76012c0e882ff026e105c6fe855d2d6d007e328802508d64a4c249934d09fa012422984cd111e1efc3dc81a10082035c480804b027a074417f8109020a06ec0d986ed121a3a8c0b0801f1b7524363df85c1070e16dc2d7840b024a4a6c2ad8eb29203035c02087bf0b820e1c2db85af0342392c72c840b253606ec084488f88d619441bd83810f0a19cc19f869911c2237c8fb8721269e392c72b933f0a2239346f9855b2485133623586510f7a1ee4334888f0ce61a6447088df23ee1c849a6934f09fa1e0417884cc911f19a423586510f7e17043de83870b6e16bc3dc81a1111e102c324929b0cde1a6447091f7269a1cf447dc4fd05e21e02447c46b0ca21ef43dc8e4b2dc623848fb934d09fa1de239ec1371c1110463df85c1070e16dc2d78e9b1d1e08ce205929a8463114c119823108221cf4024841701ae398c447864f027a3ac2447c45f12191cf620b85310e79215e72681391be51cf633587bd0f721e041788417827a04dc6ff4411846608c422f804d0cd6005c0fd84530f7a1ee420884170e7a383472b473da17a1a1472c866f0cd601142e085af0f76193c9b1874511c2237c47d928f256e215c21884c11baa099c9a9871f0e7a12d242bc4fd0a521da41638df2882f01343358e55082e395c32790b4899b04dc6f94411846208cc85e866b08a601243de87b908221a142ae8e0d217a19bc2668e0508be19ec42b936311be3efc09b8dca90af04dc70344cda17a19bc335804501ae14a4218845f099a237c9b18ec30e5a032c9208dc909563b02266c721268e4bca208c2330462117c0268433217a19bc00b81fb08a601243488411099a3b1c9b188df251e10ec29f93d71f7e37ba266c66b082f1ef43dc8e0c8823117c02687bb124246dc326864f0e4a388438f8ec1053224f44474231846619ac00b81fb08a601243de87b91b1210447068059217a005c1ba83811b3e193c20b823109fa14a46c184cd058e4b0415382a510ae368495d87451201215e14187b90f761e14342855d1b3a388c6298c2518aa507c622441780b2112c4908da11b161a146ce441180b2005c85e866f1b2a116c9b78da10d0a3674711867b0d363f146c04233a17a19bc3358409002e07ec22987bf0b820e1c2db837b0b5e1eec1c081a1046636246c9819b25361a1c19f8da11b3a0c1471184111b2a105c42b8e211926366c5e688df0e4207343828c7890af005c153893d0276360a20bcda10f76367c32787451922278464b8695054223845e886fd1129104600b83750702105c23a8d830462149c6cf84cd058e4b041538c188467005c0fd885704662f2c751423390ae114c00b81fb082219ac20487bf0b820e1c2db85af03424a6c1198bcb1ca60084756804b08e646da119c3750702105c23a82310a4e13349608233111d215e229801703f610440248de31e5a42f42db866b034210242d787bf0b820e1c94d864d0cde386442b8e63827a393270cc13d1d65378e3268453002e07ec20890bd0cde0124725804b10ae3aa46f188df0e424ebc17f8e19027a3a7270cc7bb0aba1ea26f1d0bd0cde193442b8ea90d0a2f347524857a6124d3a208d0bd08221c947108de31c963a8c025864d0e4e3a943428ea91242112c239823110ae14a409b8dfc9bc742f433584090f7e17041c385b70b5e068494d86871bc63b1439380209bc742f434384111bc63afc72a864d009624842398857082e381609b8e049bc71c9c09e8ead082e223e09b8e0288a7012400b837b0702363c72384531cfa42f470c8e7f111e1a1c19f81fb1d063a1c73190bd0d0e3a1c741866f0096378c7574f2d8ab611d42214eaf9d0611c47574e199d06114c73e90bd0cde005c6c78e470096117c0fd8e191d5e237c390928f039e4f5c1248ddb26a6) (q (ReplayFast.packedGroup 6 0x3adc205868f070d07ae08780a7003e07840ef87bf0f7a068433790bd03d60d1474f8eb708160e1e3328648868b007c0ef81e1014e043c33790bd002e06840f58387068a1efc3de86730ce2117c3328649081611fc752873b141d117e74280211d821a6c47091f7267e04c475684891c390e1e053801f03be1efc2e083870b6e16bc0d0845f0e7219cc7348e7b1ce6102c332929a88bf029c00f81df0f7a39c474f8eb70e62102c33280811d7107ae0f587370e6639c20f5c1eb068b39f47498e8f0ce63a6c0988e150ad2052a0f5c66f0c3e009424c929323ee238434d8e831d3e04f40988eab22aa386a087c0a7003e077c00b87bf0b821ef42d781a11b2e36346c9840b0d1e42f43248d910c96199433481b70376366c6cf87350d36238447591f7095e1264209810f0d821d9461b410f8f7234543b286b716c1035647594c10d81029e00b80d5068a364400f801701aa365c32881eb0cea077c6c687392172149447088df1afa47dc94780a71b3a105cb70810f0cca366a20bc6890f7e1eec260872304e63602087c6750f7e1ee49f496e10002366c0879190814f007c00b80d51b2e19440ef8d8d2172237c94788e123ee1ce433a85251afa07ac3df87b9097e42d4b7080011b36029c8c8410f8476043a1a2c1eb003e005c06a8d970cea077c6c687bf0f7a102433590bd0e724ab40eb81d90d1a36746d0869b11be4a3c99d88db1b02361425f8f91252107ae00b80d51b2e10cc95240d581aa07aa19dc0d702ee4e349e7921083d7007c0ef802a821f124c37640d5803e077c3df87bd08be0354204866b255a043c34d81298e725bea087c1eb003e035485e81d903ae1efc3de866b08124ab422f8675009a237c94792b7021e14fc25f84c1026237ac0948e1e83d7007c06a87bf0f7a19ac20492ad08be19d402681e103be3984743872f0d36434446f40d588be007c0f081df01aa07ac7308e7d1d16194419d81b9036642e401288e123ee464424980c9018636dc96c8dda83d7035422f8675009a1ec40f580250636105c6bd8137068912262ae80d2882f0cec178831b004a117c33a804d0f6204dc6bb8345adca1f8447088df23ee4a3c2299191021e173c2758515091217e4855433b8f7a1ee4b1841eb81aa3a6409e813702623a446fd8e150a5648b20a5c7bd0f761a3419d87ae81ab117c33a804d003e07840ef80d526c6237c947810f256e14fc73e87bf0f7604dc0988dfb1c2a4d0c06b92e5024a4e348de81d91bbe1c8c2638e9681ab117c0268025068a4e8a069c7bd0f761a343d240498f7a1eec069401f802e01246c4801f03d6033c7224049802e035433b8049003e07ac6c684c511be1c840a582ff251e238420b8d9f0c9e13346ca862b1b2611b46cf82ff0c7636843a2840b1b2a47dc0cd87bf0f7a16bc3dc85bd034213b485e86491b2214cc33284010a12366c44a8d510d6a104a276c2ff0c7636846c6838506f61a1c13c8d9d09da093c21f8be48c771ef43dd95908c571eec02c845b265e4ad49b58da0899b035400b8049003e19dc0f58d8d098a237c39093a71b02052c17f84cd1b424c2c4268d8489db36341c2837b0f7609e46ce824f181e1e3c5ff414b839a4bcc124824f1b26052c6ce44cd899a0bfc19692fb1b0913363de87bb244a474c6c990871b3913160248017003e07ac6c680d50cee1ce434a864f082e367a235c46d1b29034e34585590f49012606a80490e42237c069801f03d611ac06796e51cc911ae06a80d308be012439088df0096007c0f590bd082e11ac2628e7688d70354024872111be034c22f905301a9114e328846b2699034e024872111be035433b801f03d6105c06990bd08a6193c0678e7688a711c434b87391f79034e00f841700921c8446f885123ee03540f596e908e219dc34b80d30e723992069c6770d2e009426f9190814f124c332807f84761bb2024c0d508e2007c0f580d50092033c33b804b27ce066c7328651082e39dc34c8651004a100447091f723224d34288849309fa37dc02082e70212034c40380a700fe37649868db0882f1ef43dc84168093035400f81eb0f7e17043de83870b6e16bc3dc81a1081219ac067804908a64a6c73d944d082e39da229c049217a012c73484c508a639da262c64f289a39ec34290b51ce9114e33587bd0f720ba43c085310a4e37dc09c8e6c809342f433b804b275e0bfc46f928f08a639d434386851cd239ec9f4930b1c2201242608dd888a742946ec88df251e19ac204867700964ebc17f93e704921efc2e083870b6e16bc0d0923b1c224c2c08a8e7b021e4a6c734441785d258c2208c3fd0f590c063438e9e83a3116474f40d5803e005c6cb81eb0055012694792b50a7e4c52015c0cf1ce1007e06a801f08a601243df87bd0f76068418090bd1d261004015840b0c92192c3328669036e3adc75d81d10ad21e920e8ce4f03360dec3dc8381067e3af43408305269e1d1442c8c9516e61adc315402b803e0c0485e8e4f002e3a7cb75802b03a10c0606a801f1c9e114c02487bb0c760744345868506021ea42088dc1017a49746f244119d723a7c2088de508b219ea208c03d034201bc00d93d324b10c062ae8231827a3aaa0e8c01f1c9e005c0fd845306f61eec1c0833f1d7a0c140e882a10e7e3ae464b8bd10e0a31ea0e8ce2103a23ada114c1371c01) (ReplayFast.packedGroup 6 0x10043dc87bb237a1d8467c8cdb0df620126dcc6510f72475c6e44b91802e38f43a58dc68c830c0420984630e721efc3dd8b91019e36e46ce873b0c8136e600b8d870ca21efc3dc8671274a3e444708493108e4a3410a86ed0cc2475c6cf4b918506005c0fb4413802e38bc20982191b724dd45c8441388262e460678d9088270e141418375002e104c4c6d3750479104e39c898d1b22104c141838506f62e1c39d81e91d2e392413c824f16a5263600b8e2f08e2008c5c388d70e76211c74b88e10ce21f82180c283002e0e141ba823f060238bc74a821b17123a4c209c411093d0c062d785c1095e005c75b84130cda0c0424c846319a10c060088017070a0a0c1ba823f0f7e1ef471c821b09321cdc5c18b91131a11343a183010c91104e75b85af0b8212bc00b838505060dd411f91f5082619cc33b846309322e0c10d8e41021e389a8fac017070a0a0c1ba823f1c72086c24c8b830caf11842088eaa8827118c39a86572026126400b87b90d2e1a4c470802f23ee37c420982eb23df13f437750138e6a195c018821b20253ade00b87b91c763adc39c80310cbe118c8f791f527ca23848fb88470e7a06c427e82bf0ddd47d633986770042043c72951ef80223adc00b87bf0f7a19b476091ef0cde19dc32481a31ca547be00b8e3b0cbe1ee49f288e123af46f467a51c7843a36aa8e2d1c5238e2ff437a8c00a38f1c1437c8d5ca38b34a45f686f71a4946f601891f7108e1cf43b281b0a36f0d4474c51a989de1624299519182d614d429b803f0cce128c216518fa9d24654a89517d8022090c11f806f2445456e00883d5056221f4a9781532d822b1400d4ecf87a63b3a8aac37d06e20bca888c6eb0cc612c277fceff08ae3c0a881d5032b761f42868c0110cca0202863c011258601a2861c00d024542f691b918f0eb12d861a48b60a15f0a4457d50ab8c261ff2852c61310013abe1df85f50b963aba1b5c38d06d523ee1c888fa863b0abc18e508b87fe3f6a827c3cd209d421e1a99250a10717d49c15051879e0a6c8f0504f86a63e9a824c3cb293540261ff83fd03f93f1e00b8e351c5e142471f4fc5802e07f27dfc6751f213ef640987c89d7f0e1475f4f0788ae11c478344ed89da3a9252fc5d109d603bc48b4a3f86ea0e1400b823c802328fc52f861d00213eee084816a9f23194401886929f1b1f6c8c2963a9e5b0ef4b664ec787760faa761c61310053afe00b823e805700acb754ebb873608740ae4eb9802e0e141ba829b047d3ace09b90089d5f0e4c93a4e9b871a0d445334e99ad5a4654a3a4e8b877617c42be92749cc7184cb0e4ccf89ca333a730ca5701d620a272cc57d0226483270ec3dd1c39395e93983e89c9b03bcb6f4e4ba3ea518251fc4d5147d388e2f1853a844f0abc1134e218e821f42457cbb7115e14521b5c35107d10b2e1b582ca9c3b1c4c13e4e198db252d270ac3b302d537ae1d08dea9c0b179429a4defa38a056a6f5c2b106a60bda6f1c3932b79377e25f84c11f99285689e854520d5102e14d91ee8813062c3fd40118812102c23e80111429373e302856a90ab21548864d838c0a15b26bdd1112122087c7b24d77879e4a8a687d10f08ce440a649c5491e85314e1ec8d0e802300446294c7988a24412234c2191f1911768ad845d08e611a48ae4c558c161712629cc5308161024b45840b0812456a629c46f08161024612c46108aa3c1a475c8eb0bdd306615883a927210046225801097975abca374b61852e0d72008c01100c906760ce819f1039283e14e908292430a34926490d815634ba480d5ef2165144e41888ad0a2523ee1df83e891d7475c85948db8eb60394a9548b980fa291a447c0332a45215688e854920c121463398dce90971a94354827c901718b431b86e88d3b058401c809900ca004c34e480782c24d6404f8013042a041427e880a8cb7197401892b30cb51f8632986968f5f19843e592ec8e97126c425473d80624ec238dc5471c251bfe21f856a8d6b0e7c8e390b28c57016499744118c3a104230fc6130ff1173e26084bf1bd5117e3dc87bb08bd14463dd87b90ff113b62618de0899b431c98b44c78d121c8a262c05309824fa21a2ce2523d20d1222fc3ff0ff50d1633a873327c9099629981eb9d761424670410f8f7a1eec346832b0f4d029e3c4889480ff1efc3dd82650e3500ae7e38d9308a2364200fce9f089a3a4a00bc01f0056112c90b802b014e005c6c984711d3d01168248e828057068400f802b0cd20e1c05381df1cd2033c087402b821e007c0f081df002e06840f5804500fe1a3c1c390bd0c96117c01587330d2e23848fb83451cfa04c470a445f8d1e455434793ba80ff011435981eb021e029c00f81e103be39fc74f8e69235223848fb81311c2e04f409b8e9d1bfa01fc7478345804a389203fc5c10b5e14a483d93310969011608780a7003e07841c285c1034201fc20480450cd642f41c381d91cfe04c470b813d026e3a746fe85290146035c9089331249e57acb38407f868a07ac087801f03c2077c03f8665037a06ec7428e951ce63b048d488e123ee114c288813109fa380c96f8e1c80ff0d140f5810f014e007c0ef87bf0f7206841c38e691d4e3a3c39c9363004a14944708dbb23ee4a24249807f1d450e1e3df87bd0816576a1a2c0a7003e1efc3de81a11d3e)))) (q (q (ReplayFast.packedGroup 6 0x307409a8eab07fe18746088eaf182d0126032803502d5001600b87bb03d6066400286530c9a0e1c7158eb51c75001600281eb00fe105c0248199014e073417f8017009e04a447088df108e4a3c1fe820303923902101c0170f7618ec3d4853f256a38cc0e4c02322d904a633b87b90f761a5c39287fb07f65bea027c19903d601fc20b8049000a073402788e12dc5013e09481c9033207ac03f8417009200140e686770336211c0278894825307ac03f84170092066400280a7039a0c3c33b81290692005c3dc87bb1432285c0fb83fb0d3227a446f839307ce1c8444093e7123e48dc50541c98092072405341d1a5320f9a027c1eb00fe105c0248199000a029c0e6830b061e04a41a480170f621ee43dd804f19f207dc1fd8c9f07260f9c4408883233207445c58299054e2f9c67982050de635e443a41d184061adcae88874809f19dc00b87b10d32237c39093e70dfa081471e8d79004606c446b80c5072a013a0e6c1cd1ca907263dd878919ed029e0028199009207ac03f8417002e1ee43dd80a71cea38f472a83fb0cee012c9d787210ff6237c39287e0814f00140cc804903d6005c3dc87bb0ce2072402593af014e1c8471588df07f61cb492087fb0e8238ea0e4c1990ce20014024807f03d6005c3df85c10b5e1ee47138e450ca6008c39687e111c2211c0d888d7057e08540e48dad035e074472941c980fe072400241cd802e389c01186710e5a1f84470884711ae085432981b1057e032c6d681c9882246d442b40a78ce24ebc39088df0e5a1f82002c0110252066402481eb00fe105c1a480170f6236346c48d9d1b0e35d41fd819b0cee1cb432987e11b16238446f8d9323ee211c39088ef03963604132807d00de0b04002800100aa06c446b8d85072a08542238da1014e073412981c904924b6c155811f0e8211046cd863d16b2373401f8d9083931ec43dd8c6b18ba1f5437e83e7112a22043a48874814f0e54002819b03920c3c1578301014e1c1a180c6a10d3e45ea160c0171b0e19dc3f088e1108e099446f87210ca6140c9d7824905fe18ec96d8da1261605dc6c24265802e361c3df85c10b5e1ee46be8029035e235c6cd821503a31d0488886e68253066402481eb00fe105c09441cb84aa0144281412983e2005c7228e2b0cee04a43f0806511c200e401991f71cca4cb46d8419983d639c40e581eb1ce20fec3dc87bb0ff607ac73880c51bca0fec3a087ad054e0a8444b85c10b5e4b6c0c392ef2906027a024c1eb009239c42088300809301fc0f58265009211c40f88d88809307ac03f826503320b0402481d0858307ac03f8265033211c416081f11b410b060f5807f04ca118c23882c10b2607c46c845938f7a1ee43338e0c858307ac03f82650f760fec3dc87fb0e82105c1a4838703e2367c3a286770336005c3d887b90f7636746c38d751b361a7c5e688e111be211c44a87210006001453d89ff14ee235c0d881cf0faa0e4c1f382c108d758344414265882e005c7228e2b04ca19dc094847108da118c32986951b1a39b473288e111be012494e88470e4239ec73b8d99261637dc708855b0b25105e20b8e7108d611b4320446b882e11aa320c4111cd911ae73880171c56194c72286770f7633dc34c88df0e424a3c23592491cd111ae3de805908764bcc29f878f116639ea20bc7b90f760fec39f87fa870f005c329864f1c7d0c060cc8eab08de072e0f88d96833307c4238846a80ff07ac0cc81cb0e7e01fa0e5c8111bb207a40628d8c833307ac0cc81cb2df639c20e5c1990e4a1ee43dd8ea0833307ac0f28e711cea066473480171c56194c0f490b5009a36320ccc0171c56066473a8e710ce2194c18081a30f720e1c0f487e11b1a238442381cb004606c473286670cc639dc73987430d3e33c4506875e8397005c71587e111c2194c3dc80310d261264739866123ae39da00fc1cb003d0c06180921703a307c495281d11b2d0c0690b82659ce2115c73441eb83d64e2c14181eb04ca005c320865711220c048678e391c76361c7198471170e193485c874311be07dc94784c51022374a180c283002e0c04952865303ee414c47088df108e4a3c46b80010046364c85a93e9082e3672448c657050609943df87b90cc6226437386ed0e7622446cb889781963702448c01111221c9414180170f7a1eec952898b17162e14a3681f70cde075c3f08b5311c21c1442390d31b8d224600b88968caf005c32b88991122225e6c380cb1b55224610c80cf1af9195e067865690231efc3dd874b8d1209cc3914657802e361c10d8d9a8c830a0c00b921703ed104e00b8413238e38ea209c21b04323712132c017070a0dd411e88991d7d07ae20981eb04ca0c060678d9684cb0e141418375002e26320f5c4131d26195c2098e93002e38e432f803106021efc3de85af0f7216f42088eab03d61bb424990b7112e20440d882bf0ef609920f5ceab0b5e16f4330946b03d5104e1808283002e0e142e083750b5e1ee420986410e961cec9ba84b11b5d1d2e231874b26ea2e423a5c74b0ce2118c3288739002e36e42088fc7245607a44488e269b73005c3de87b90cc21de43bd84fd05d64ccc6f8474b8ce2118c32887390f7e1ee43a58f910fc2124c47088df108e4a3410a86ed0cc236e48408e95018e37b274ac031108e06c48fb873d0332) (q (ReplayFast.packedGroup 6 0x16002801f002e00740fc41298b9617d47de402b807642fa00ec005003e005c0fa801d06ea16bc9bf812926ea05aa00fc14b000a005c0fe814b003e0664015801d0b8216dc1bd85af0b7a06bc9ba861d26fe47cc032818f001650c20d7c1cd242e06bc0bb95fe835f005c0d781eb1d4a38f4329937525ea371c470884721a507ae00b872f0d3623840f588471c66434c9ba8dba83d7005c47088df108e4a3c99d8dd321a64dd46d241af802e38ac73a8e691bb2194ca8292f48297052c00e401f8056485c00f81e72549007e00f81ae839b1efc3dd84c6835f00147e24199800a007400b814b03fa00740a5801f0c3a4dd42cb8011070a0dd400b823d03461efc3de85af0b7a4dfc03281d70072192429d8661009e2e2200fd2172716007a0a5c61d07fe1eb2094c61d0a5d01162e88916803b007490b801d033201142de85c1002e16dc2d78e31025207340a587850ad6338a0a5c01d008a16f400b85b70f7a1eec8ef8e408253005c29f85410a8639040a58e0a808b0044002802b003a07ac0e681a3002e1efc3de83750b6e1eec1c085bd0ca604a433390c50c920bcc337868d0d3215ac4708847008a30bc61481b103b200b4609878f1c110116008802b0ca6001400e81cd0f7a1efc0d181eb0252199c324866f0d32238c45b88df251e238442387b9002e0e041ba90c505e61e0427e85bd0b6e1a342b5875b03321eec02281af265e15040008ce719ca10dc2c388d703ae172cb5f8be31222080e48f9236835f39fc1618dfc808b01147464129802200ac3298005003a06640f581cd0346071c00b87bf0f7a0dd42db87bb070216f417a81af0cc61924337868d0d3215ac46f8ce319ee30b494785fb03b204a42a38c690a820f1418e41af802e0e041ba800505ea07340d78e851d820b1461641af802e0e041ba800505ea00ac329819903d60734101812900fe19d497a804311c2237c423928f035e151c1028db71c2608a606b93ac840b0b1409e80651b3d080e00b838106ea001417a81cd185906660f581cd003a00ac00280170b8216dc2d785bd1c6a3a0432982031d3a4bd44708847250a37fc8628eb10332427c0d68023005236546de81e7113239b410d8eac83d7073400e802b000a07ac7489217002e38d401886530f7a1ee474e908925ea0afc0cc88e123ee1cf427e87810cc2389475641eb839a007401580050406081432981eb1cfa3a3c97a88e1108e4a1409e8dfb26fe36420f5c1eb1cfe19d4329831b25ea10e46c788e111be37e4114928f0e3507ae32987bd0b6e1eec2de90d503d608c418d8ea704a600c432987bd0f7247dc423873d036213f415f87810cc2389475142318ca61ee46c98d9f21124bd415f88e123ee47bc39e41eb8ca61ef42db87bb0b7a07ac118825391c239ac8ef8ea884633f046fe8229026a385a0f5cfc121aa194c3de85af0f7216f484492f5057e23848fb873d09fa4dfc70381ab0f02079c33081ea8453035c01a84b8840b005c2e085b70b5e16f47178e310cea005c18d84391b0e4dfc6f84203a42e00720f5ce031bee38243399012839b00ac00e846d242e115c74e401d800a005c00e81f880a31744b3d401d8056005c2e085b70b5e1ee42de805b039a07ac1418741054e080c02880a526fe4dd48f984b5003a36ac71d849d19a62e0c1f78ab8803b07340f58741054e0144002802b04064dfc39f82050cee1c9432987e111c2211c00b838106ea0bcc032801d0362072403f4205802e391c7138e531caa4d2447091f7108e2d6494281af1c9237cc6d6869d26090146002802b039a07ac10182a705421cfc3a08725002e1ee40288e471c4e394c6ea8e552692130c4708cdb17c22e148fb8847018250545ac92851b5a332c724869d1be5014600b80511c7a38ec6e9864d0395014633b87e111c2211c0288ddb250a4dfc6e540518cee1f8446f928f0e42194c02881cb275e3a1c1828303098a3b1470f84471d49080e9c5849e83d7001400b81f4839b001400b845f03e907263de85af0f7216f43bd86ef0cce14d20d5c6ef25d614d20ccce81058a3ac2094cea7058a39fa053c34f0c8901fe00b807f1c5a38fc1638df080ff4a7c16282c91bf1013e00b84131c5636c410f8e72808b005c72082c31c1100ae002801706ea0e04741802b1f8a07d4022804f05e64dd470080171c7239c41c285c106ea16dc2d787b90f7616f46e0823d23e608640d58b6916d62a14424813b025a03ac2ec88fd1d56386c30e848916ca3af42fa8615119246648d3865d277d013e9bf8fc4808b3f1400b8e3900fe3a0a015c017000a013c0fc8d97008a365c01592770ab608c4741402b9d06365c01580171d060dd41c080a70252431417a8043021204f42948eaa825308a474140a79d06035c114402b9b2e005c71c8e930056197c09b8e0101963ee46e0404f800a013c0f380171c723a0c7278065001a00d401c8e011d2642c44228721251e029c09281291d7a4aec02c813b1d3e4f2475541298a7e111c2ae8e9f1d56113c95a40a79c9e0dec1c082ff067e4bcc2238e9e809f005c71c80051d060dd41bd83811c36013c15f82f505e6431474981e70cbe00c419e8e4f00aa06c442287212576236475e863b1d3d013e00b8e39000a3a0c027807f85864dfc700404f800a079c70d82831d060dec3dc87bb07020cf47278303183e) (ReplayFast.packedGroup 6 0x6940d383a32d1a2a541c44c1d8dc60ec4b4643d187a20e9c8e748398746003c0d281a1002a0aa441c968c982703a44a14c11834600640d3812329f60492489d237230a244a5aacb5512f92f9e372968c93330a4414b8998946b26645388a35267226ba5f1d01f2042142480e4be182da06325e6c78f062d2e5691b896497230ef41df897c971701940fb4b87855e4792546c2af1519191630183bd06a20e340d181a506d619144c6888113c626d41ea93a096d30efc5accb05275124de07580ef126d2d56a7c8a4296a70e5c6b34b05923a206c1b549bb869a0d3c4dd4aff853a3862562c14d0f720ecc8e74ab98c7a068c32381a7067a0d0c1ec87a4952722042cc93ea9523180c4c64931829a24c2545c5f70c0618046984a8987aa068c0d293a092a755341ae4931879a0e948e74807929a020c4ce4317855e0c5a319c7130fc516e60ea925084772c14b538ec882b3021c0428a92810302041d0837f02b24e42050c5b90b7e15ac30e8960810302841e791af293218cc1e780a10742473c0ac823b05f2198404086c9059102061e783a102b218cc11d82f9040e2e3c33080a1100e184c04089312a5e0c0404a84da926308ec17c86610f96473ca9786a50e765234372831d012e063a040c27d010209da403c63302b2201c498823b2b2524c61e780a1293246ba403c3cf014246bc40394989153243469c48078c660f3c10383a10142201c0478095082d201e0ac863304760be43308807079e0284103952f0dca1a9418095e32971201e3fb81c08c67081c8e1445d8dc61fe2163c4e509aa2cd20acc20701420e841e781592a925b041c44159840e05640d9918a82b300ec05083cf2a5e081c18083a10d661a945048b8f02b212ac331930d157106b622e8c252d5105661638207079e0e840ac86e1261a18b432580a10d6628248d782df10fa2e3c11d803b02c254bc10a82bf29720194082844b0c66062430d87ef23521e9c0908027035a201c42388e11152254c49880c71fbd24c6735893122c1254e0638ff2926304d47359076915341748798135220918ce1e78159014254bc01d82070dc20c0439d84db03810b1e10383cf02b21b8436f80a10d66282401d952f06021cec0b0861d020a52e4a44818f00e61fe4307806c82b30f3c05086b31412081c1d08b8f007654bc180823b0d4a2d52050c3a107021ee43de801705ea028475f86610ef20e841c0801705e60f3c1c280a1047a058456282f51d7e1984072875b000a1efc3de87b90f7614ac29880f906022a140d787f903120564163952b12f252cc53e42c7926252cc4a941598c8211f2050c3a10702005c17980e505ea1d6c3df83850b821ef43dc87bb079e0b1c0c581890fee18cc0508779020214c407c95e916a6013c547952b17822bfc5ca896d105a0562050c7bf07020e8400b82f50f720f3c16387f70c6618740c4818b05e603943ad8005070a17042db85af0f7616f43338777090a12bc03180a103ea0754051804f04b215bc5df8afd12da22a4544952b17792a265448a9128562a2a163c3a10702005c17982f50f7e0e142e087bd0b5e0f3c5ac81610056027c13e8277035e0b1c33384ae96b31ee43dd87f907420e0400b82f316b200d40fe4b59879e0e841c0801705e60bd43de85b70f722d6407a80f901ae063c3bc81830cc207d4139874296b30f3c1d08381002e0bd41c287bd0f722da43bc94ed031e2d645c1c27d26220c725b4c3a10702005c17982f5070a170431a8777020a061400d807b03ea09cc1c0801705e60bd43de87b9031e03fc3bc86610e852d6600b87bf0f7a2d560d781f496a700ac1808ab9835e09da542c017070a3afc11e873b060102860508ac52d79286673c8172942f176c20c91f90b1e16ec29a4a0d8bae0214b444a0b8dc6535a4f4c7b30ba220924c6c3bd05165544ab0498b877a0e444918929125620bc420881b02ba34bc05f83ea922f083cb6348ef8d7e212246cd1950eb1235e0308144916715f430a48af8be215ca455c4f7023615ba453c013093d225e3ce8797029522462be8dbe90af04940068064909f17dcab0480d81062034a23484987264c7c1f548138722020cabf96ba8fab0ecc2f680fd28791ec62fa85c910264ea228ac8ab0a291e061df836a8ebf081c13b91cd21a208f239ec3911bde23ea38dc0e52db51c1e29b884f0a651bce1df86a1871a17646b3469d9aca05ca34dc82f233217bc8dc87c68d33581c52b40f18ba603c445740238046012c6e193ae845b08b411c83888d2b123405b44e788ae139c45393e88cbf01bc01d80108caf0a44a8e94348c9303a41a8951d02ad190635286870295164e943852d0f0115ce2e486148aab107404984b08a8f18149e545038d4e01cc24840118022467225cc01129e5127e008967089130044b5a445f80225432223c0112ce51106008957a886f00445aa4417802254a2209c0112c951046008951887f70044ad7438780224f4a1b2c01119d10c76008953486370044a65430f80224062185c0112a710c0e00885548603004496a42c98022528a040c01101010b1e0088364858b00449d942c380225272160c01128b90996008945a84a70044a36423180225142102c011241507ae0088572839b004495e41af80224ab20ccc01124f1052e00886488037004400d401f892214b200ec5292095))) (q (ReplayFast.packedGroup 6 0x117e1a48197129a18d400780190c8e117c3bd81032336309428e445f88be4e4a28ec9050d32293222fc94d032e0d240a7863d0c6a069432381a70b6229e43dd83df13821fac9b8845f05ca35944d0919b0a3916c61a483bf11f61a64441882f14ea0d242d894c707520b8c172919b132135e61dc83bf1722047c4f24cd399a62efa482c3bd077e0ee44bc8a7d120a278a368c75b0da1359e3bd8103233630926b2c349075229ac674899c98230f8c3fd4ab98ba61cf24e9c5d907220fac38d94209387174c40949b991020a0c1f54993875229420cbc94d032e29d44c989b913821fac2ec8a6b19a626741d489c9052e519a4dcc9c106a227241d4899d0fd6530c53549938fd6006409183e31326270c1a48ab91371270e2ec839112ea0ef474c8d671385264e0d281a113a617bca4b80e500fa30443ad91a7123a206c6b2899306ba0ea4141823c9acb006409181a3069259ac6f189de93a7006409183e3034620dc48e90b31aca0d24b358a510752274a6b2c837123a42cc359882f110606940d0899306ba0a0c8c54c1183420be460883491327264c1de896f12ae33a614996491185264e2ec839107d2220c8cc89931d3225bcb658956984b309449b952a9823069c0d0938881e313ac07845b986aa16e25acc5d92cf658ec38dc75b11061c6c17c4a53903248dc4d74a51834e068450fc2f511b60bca4c9c9931186294216ec3bf0722176416e45b1877e16c2497c3b9143e531a2d8c391034e06842ec8a110b621cf216eca1105ba1cf20cbc94d072218f40cb86470f4a2d6453c83bf125e29d452985fb18221a6437988fb0d6a28444408655123e1f6c9d5869f0f161e1ca774c1183460d24608834299a7176432b4b59929a29e460988fb1102247c5ac4c13869e277a5acca532366277a4d6c8812326247c4d64ae386962a261c994e10f8d274e4e9834f19a529265ac836723c928d62fb927c942346841f449c1829e359234cc3910d3126b669792ab2821250e5628194920b0f5c0d181a7023e241247cc3bd0772256a403c71304f11df68c48a3a8dcf172c30a46d181ca466a10fc5f50fb501a605d83491512304c674821f05c601a20b7c08302ad01a6072806907ee26744ef838f052248841dc8881110622144449193105e20ac43f86e702c205bc6b281870da229e20b7c9df003204844ba81111e7a4f1c0b746e7900e055c4a646d1838255142fa8a490ae716042b9421f99d202ec6098a8900d20d241fb81a70342087c37383ad05f61dd44ce89df14920a449108881110622144449193105e20ac43f9109129a1b440c38d6503822b8c53c46d193be00640c9812112ea044436890612d22294c2c68a108ef359b44cc83db0fe2064a373ca7501760d245448c1319d2069c0d0899d13be48844408883232620bc8cc94c7129a0eac17d875b2b6e16642e5927d14b6061c4ba451d85225474373421f99d202ec60983490c6a191c0d381a10a3a26b44ce821f05220d74441882f0fe21de417d83ab0dcf250ca53894c843f02ec609851d133a0fdc1a48069151233a44d686430c7a068c0d381a1002a26641ae8883105e087c3dc83ad05f6473c3e587e70e321b9c0c380b504f60f82373c6430c7a1c641fb8999001e068400a8099031a05f41ed8a350efa030447c421f87ee26643218635001e191c0d381a1002a1de437382fb075602644e0821f0a1a250e4a194c7149935d61d596ce935b33c40e0451d8aee33a4609806907ee003c0d381a1002a14740ca819303820eac2f394ed05f602743ad8775135a598c002860d09de12a429a49ad8aee10644d69457239e591453a83b70522332e2e594208a3b15dc6748c13001e069c0d080150a3a0bec29c83ab075a267453a80990522237420c96692a8e288a46ec1a3001e06845c5451d8346003c0d08b8b182602ec17285db0aee2a24034863d1996267446e851d29fd237667482911512006460981250c7a191c3d5844b0eea068c00781a1002a14d41899473013a59a46bd8a23010e3d7479e88dd1ee135963dd83df239d332e2ed863d0346069400c8647034e068430284ef1996515a674c3f713f9332ea3985470ada1e9c19c92c898272a2405d83f706b5260e5db94a713052a261fb8a8913f927066659128843f4034797821f205524de49b8c13138133960ca8ac50ff92a2605d835500d20d241fb899d071e0a446728a890f0a33a44ba83bd295222044ba83bd232653e451d4ce9834606940d383d7030e2b141a38a5b14ea05dc08f85cb1dce294c74589b0951306940d38a8914f21eec1ec8389158a058c6748cf3830e296c678c4d5147533a631a86470ef60a440c98975077a52a444091932d5a294c3d0919b185e44c2544c3bf2952220448f969f14b6061c5444ce59392003c00c80150132201c4a6810301d23cba544d19312ea544c54489b098bb15742ca49bb8bda38524ccc99913f20a544c349b9937626e24e9c987069e26124dcc9b906a2274a1fbc3f518ba0fdc4ce800f002a339404c804f0d660b5c4a64ce587ee1eec0c28a7912ea563c51d90bd136131761fb87b914e90fde1fb8c5c99a7278c35d89dc9997332c10f821d2135332e7ac821b1edd31760d281a700d20e22617ca75184b30944e4469388c61a4a614d0a721f608647bd4c258eca2922034c00f002a053404c8068952b) (q (ReplayFast.packedGroup 6 0xcbc1c44a298d1209cc9a549dd8f9637724ecc2b72825275614e91cc93a70eccb4c4293873a0a4cb2487c893930ef4b668a932d950b7616e9460938b40cc0958f00862b0e3418a4943850a250a116c017045915562f58554937f0e348db428986ee4692057c289015d26be1a691ac935b0294b5345478b12151a455c60d115518ce1ee8632914f003445349a7879a421a4ccc5db235108a601d8228898b115c26249938bd25b12185c3790615140e252850293230dd475f49858d9e538a4b1c0171c550b8e1718163020d256e1e0940a929b0f0472e42c993b60b2216ac68d05a925260a69428862b0d2c18a49438776509a49ac37f2bf924ce1c68ca292630e34a3448fb873a52fa170c01705c10c2e1c2830a87a70ae43584191877a42ba0c0c2072c1102ce72b861480ff06040d281a70506064447d83a32d1a1acc504807f07ea224203fc3a305065a340d281a1047a24cc04b8935016624c400a818b26b2296c31a86470ef613744df835700fd02ce14186b314120f4c00c818b030a048405989431292275426e89d8929325344a4896309ba25aa4a6ca2909ba29824a4c6b302220f044a685cb0bee05cc41d919909ba25244df494d834629940549583049e3ea24a4c3990f91250e4d384dd135524d64998283034a06841d1823d012e00549ac83fd08bd0f4e0d281a70f760f4c1c44933926626d441c828f14dd24ce14181a503420e8c11e807d2d1a1acc523893510720a3c4a448fb832227f414589b091231ee4ae343f3810a291a0c8c3f3030222440aa89fd034641440c888390f76542a448c0870302190c31e81a3034a0684141889120a206441d18d770f7608f438c92bf030a20e2448c3f30302190c31a81a3034a068400a828312720ebcb46823d012e1b9439d827b04f20f6c05a43f383020fcc4488087129a0ebc1a48351034e06844e4960b01fe0bca448c3f306920f8c00781a5034200541418155112223ec1d4918b132608f4a47893291f70d444e44891834223ea1f9c3e303420fcc0aa889111f70ec457f88fa91230fcc0aa83e3032e06521f9c6430c6a068c0d281a10506021c4a683af2d1a08f404b86e507e61cec13c43f38506190c31a8087129a0ebcb4681a5034208f404b86e507e61acc1ea83db128622441c98a74928725e44b1895b1bc61754aad8882927f0f741c44933852e29ba482c3bf0d6922460d194750efa220c5158a7d2332201e2ea96148efb26b4a3a47798bae5a22297ca9507ed0b3e1a582af059d1476403898513490fce0d181a50a390f461d88afe874f26ac0568a3286130c2405680ab12b10c264d480a912c906461e7829b1529021e3be87b9010e0ec418491cf03220ffc54a430987ea0e9c184877d10010e9e04383b10db20a9cb464309810e0ec44e0877d06120f4c2974309810e0ec44e08308810f01a40078015010e026456283a703021df41e882ab0fca0fcc1eb877918260d74440891f112233c45199237135522464488a6487e7003c00a808701322b141d3830887a3003c00a808701322b141d3877d27850e9e1f983f683030a0c0344087810e0f443be9433074e1df44a140878efa296c1d387e50efa33941d383d10fca021c36b818106da0edc1ed8acd126626ec29884b28ef31df44c84181874e27f404386d70bd20e9c3f289052d461df40e081a50f7206440d383ad07120edc1e883db126626ec17580e5030205e4323863d29a21e9c3bc8c1306ba221425a84b32cde20ac2dd929d00b615bcb1a8144926722444c18999126624fc99c89349333173440984d5131d24163be86350c8e1dfc3e8838b076624144c8c9f5130713544f64905920a296c44883bf07d6220c417894d288e260c4c8489189aa290a1e8c309074f1df41e883a707e614be562818e810f01a41ff808706131df40c94087810e01a40d181a106122b144dd83db07ae0aac0fc899908d70ecc2f68e2086131df40ca408780d21df40d1800f003207c42978a2309ba07044ca89c50206021c56283b707e627d40c9835107ae05e41ed8f3f1ebe36d46d994a913b226ac184846a8a5f01a44dd852f0efb1fc44e9877d158a26bc53583db07aa0f7460983b7052e0d744409193123e2d544488a3a935f1df456289dd07ae1f9c1db89af14f229aca5b8974935f25644db89af111626a24eec77d0fce274c1f18ac5030e0f824e9c7f513f92666175835a930b0f1c4ae496f875a5342482c291133923ee0078015050623ec4cc8c1d01351df63f387f50fe21ee400781a5034e00540c6814f0efa026404d83b1183a0e2414183b707b6253451d890507220fac440891f14a6135c538490589ae27e23bec7f513fa1fc447d894d072224143be8a6a920b1f9c53c46498722192247dc1a503420a0c1d38999076208f21d3c1a503420e9c11e83f6912353e440c896e87a3053c3dc83d0900f26944fc895d296e281238dc5cb109116c60cb8a608a3b0f74403445f834e06841d482f285bb20bc4648890832f065c4a6845f14ea14742d881a3034e068447d82dd14a21c6c1b6833f0f42334a38dc1a105ba1c6c4c289e519d21fac4ee471b87220ee4533871b142123ee60981a3034e0684528836d2aee0cfc3d08d7913a60a0c05d45b194ea065c4a68635001e00643238d668a3b29d40cb894d0c6a003c00c86471ace29d422f89931299) (ReplayFast.packedGroup 6 0x37ac4f34995825e04ac09683fd131f1004201913d226611dc7804987930e180451e49878fd61fbc4c389fb09ae27ba4c3c7eb130e02ac51e4987ac6629b24c1c28b136526064c084cf09ae28824c0ca1b09be28da4bec6010c06291235cc6b92165255649d87ef12a925e63ad830c92eb101c20181130a9525ae30692c692cb0e84958495d92ba02b40548b3492bb2fc40558b0692b30584b0d810892af0a9c0db81fc92731d6cb5f493784ca0c3a48dc25d030523e6a0b82fa91eb135469c48dda9da03fc15883ab06aa52ec179801729a201c446e82c327b5237615883552976006a0e8c3bf0f6a08041c781d091b3081c1b782b7047e275401e801a8efb0f540ea82790efa0df41a49578912f179c0cc853a90730ca4195943a8d770a9c0d9956a862f48c4af883168cbf101420388248c8f0e340748645ac0e055a321c5e32a56469c072891b24be5012022c5812752011448d85a110fe15ca320c34d069e309a31ec5df0fa118d66258d450eca35a22d8c2991dcd14be13993528a3b11d42ba44b9aaaa0572180c2b7060112262a2854120d5117e0e08c2a888f0c442a490e8886f083403d441182763b821fdc91f10310fe683590730a8241b21fbc74520290fc633086a7010d003e007865e870f003c3204365801e225a19fc00f22b50c76007917c8023003c008430f801e12e2184c00f09110c0e007844685ab003c21b42c9801e1042119c00f04650b1600783fa8587003c1c342c1801e0b52132c00f06c90976007831c84a7003c1814231801e0b22102c00f058907ae00782c2834f003c16041a5801e09920d1c00f04a5068600782308333003c1024197801e07aa0a5c00f11e902ee0078198810f003c0a5401b801e006a03fc055267901a6a7e85bb06250066097813b20b5005609781391dd1003e12e81a30342003c1fe81f4801f00540078194802b097403483af001e021c05d83fd032627043fe400f810e0974034800f002a062c41c401593fa0054007825d00d2065c4be83af06125a3435987eb00fe006453e407f80fe06948d5833e834b58542ea8a22803325e432289cc802b003c03f825d00d206940d381a123160ea435986db00320d2400a82fb0eb60fc41ae888323324a5453a401584ba01a400781a1034a462c36d91c3002a4d6200cc1a504ba01a48e1801526b2117a007c25d00d20c3c00c819707ee003c1f8c35913f9006612e86430c6a0ebc04b8be6801f18d4323877b04ba0c3c46e844b07ee01a410a800f0032005404d81970206124c2ee89fd07460fc4b46852f095616f429d83f8861f097403481a503420c3a1fbc25d01750c3e1fb823d075e0c3a204c3c9233d0fe631a86470ef6003c00c8103034224dc61790171b4640e21fbc25d034a06849be83f6874f23649264293a4fa46548c0408981122f3ca37425d84ba0a84149433f86ba58ec1a889ce85270ffc149808710050a4e1ff80870ff609743dd83dd05260ffc04385b1061f065c4fe4293810e29d404383ff067e1eec0d3863d04ba0f7431a8647029a0c3c1c581a5002a003c2098187133a29ac1ff825d074e0d6c4ba89fd06921aec1ee81a3034a069c14989c90b3204348cb8347014a1f74a0e43a793fa25d40d181a7077a272479696cb021a22042cc92e72326147219fc1971272261c4fc94c3140109761ff8087074e1fec141808704ba0e9c19f83f908120ffc4fc84d713d910264be88f9081226d44bc89e301521ffe8c081112aad10264be88f907260fac44091930812166428ec97524fa277a204c39307d6220c8cc819710921acc533809714d64fec51143f984ba0ffc9a889c1075e065219fc3ff07f20cfc0ca43f987fe09741d3814d075e147419f80870ffd0cfe1d3825d010e0cfc1fc8409031a05341d7851d0ff5253633b80228a3b1eec1ec91ce867f021c19f8189081325f44fe433f834600640d3840907b20cfa204c3a7010e10241d38087032e0ffc28e45b1829a0ebc8e743a7854e0972184c0970db6299a12ec3ff074e260c043964d050609741d38309129a1f4c4ae85f709aa26344d443a78556097404383a70b6125365c883eb1102464c48f8b551a5e2e544ac45b18c8618f431a8647130e26844ab89970fd6268a1d3c2ab04ba021c1d38a6113ea0e744b543a78fd626c41d38a0112f229f4b268a90874f16c45c894e91102464c5aa9339231e259212ec25d074e0ffc1558987134a27d44f693390fd628122d8ca05267227b21d3c25d07fe260a12eccf1010e16c4141897d135649344408861132a08041dd81c107c60aac00a80b714660e9c99c8a6507be2704a00825d076a1bc44a6962729e125f60c381968b6316c40c38a6092bb25741f182ab010e59344be896509aa1fac4b549579302463c4ab494d8f66021cb268283034e33cc4c789b712fa493410080a911022d244a689e4931f068c00c81a7131e0cfe19f833d0f42048a4c7c8f9131d25ae4d5896b146618044c6498fac9a0fac4408309152629044d489d712ca263c3d9820112992a4eb2683eb1102464ca7c84d50fd625aa53cc601015658ca52dc91f2326180c52d817294e30ea44794a6f8d7217541df884894cf06940d083af0489296e99394ae94a713bc2c4856e920f18144834a5187b62242526c1b72bd9290e1c980a6947717a43e84a2b83f600dc0fa4335866a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x270634594fe937b1b6c04b955283030a740c049b7856e09723d5c207053a0f6c0a787bb0c1e18cc3899597071247843aa83310f550ace00b82fa837f0a7410383af07b6053c4ed8b8f037e07ac13e8b8301ea54bc15985bd2cad26d604b95a093670a2c1dd8201297a52a24d8c3bb16a526b614e8c3b075208c40d986c92bd9268e4d18aca93572ebca618d5a934b10642ca96a493473494a618b9a933f0d3ca83440388061f1a4cec2b124f5256e1ce895a932f355c26a8d2692b708044ad4995879605243da95130152080493187852af9102638284088d7f081446c40898d7e02224c7d5d324f926261d481b30562287a146c3bf051a461c9c149879106378a4c1c0dd024926061df838f246e0a148c3497d8ea207ac13e497b85620d54abc4977840e0f5443e94b3171e26440ed820492eb176441689111d7642ca4b8c2070532282a4b4c0f70625259e103824492bf0d944134955872256f24a8c94f010d1af635e82c2929f13d4a9847c5a9e213bc30787c50add252e3d08632928f0eeca6c494580e6006a4a0c351149124ee2fd93569267487c26449078c1a069c0c148ad8416082482b4899960a5852167d1bf059d18a6b668629110121e61d98899287e21e44dd415b8bce069c0cc815a88130804204473d8bce13bc39e48a58fe6064a44cc043218a4cdc4e9479389de179c3c987751db203fca7688990a7521e6a8189d2904f182c27781a729e258843e2c5750b1649223c9c5ed09de1dd407f873d8b1614da387c3df0f423522368c6331005197e27b811b01ea5032321c8a5099118a60ea8a5a8007000c26a8a3c8c4f1c4ca9f40038006297228bc48b010d144e8cc882f0bde1b448d344218c0a294a203c775239110062e888488007000c50984d1147903ce14b94ce80d304544994003800601a407984070802259c26b87f112e11006001806901e6101c0c387f10801101e4bd818712a110064a584d71281056e210945681e701a40798a770fce29ea079c06914ee03cc1c887f114da0a5c8c48a3c80d301a432f858f0aee056c52540698006189c28980f30bb218a4302806900061004203897714f6292c0759109106220bc45688830a2e1d944e583df29d2378c4d989e10f424c0c15892ff023e09cc1a346298006189c52a8513149615ec0ad451380d2101451284cf13021fac52244058832190c3ad93f12dae1acc45c927e80d3144c2fd84050c52197c525814702aa01a2202c51301e6000c31385fb0f66101c20281470bb221e4416958b0bde525c51280e500fa3bea289ca550a2618a432f814702aa292c03485ff1479197e00186268c53000c2ec85d1128a061c4b445138006144c2ec86268a271f4c07983e30f821fec00185130c4f25dc0c3894e8a270efc40986f30a260d241a7899f139627840d995c113062d62289c3bf07261cf43688a1081e703cc3f789fe88071d6c3e486b327e1056e2ec8401080e03ac28994ac81e703cc0c4800312ed03ce20180031406281c4af89ef01e617fc0ad84cf13d5056e2ec8407080a1ecc0a38879105a124c1cf85d9292e056c03e80e501d6268a201c7f513fd03ce0c3893a8007000c3f88a3d09ae29b2034c7b3080e101443c882d295a253a001ca77130e25f4001400781fe466a001c9870006062c4ca894e8007261c0018be102921ecc4ff80690cbe1754202840713d20ef41c98007132e28648c9835111020fac1488a251496272ca64899e800f044c0a487b300d2197c2ea8405080e27a48cc8393144a292c0038a5480d30ef41c9861d1076220c0ba817307d6268409a8161080203cc03480c11f0503ce20180c11f0901a614184771359001e20c89990eb605843e286b325f1000e4c389950f66052420384050006281c1e58007104a20ec48689ee800f24ec2f0861d0baa17444f589f113121c3c488961f13e5000e4c380030c3a05b40348007031901a61de87b30292101c2028879104a220441d89a100d205ca003c5d1149617542f083bd130e000c30e8007108205cca4d810d00d22684440891f120e1c3ca7c8a3080d310042018135026240ec81b84771dc9001e1de8393130e24a444483eb1bc629eca088a7b050618743788a2513c201a450b80970efa1acc03e899f128626ca001c9950f6618740a48629000e000c2038627080a03944a38955132e20ec41e9193108246644f4865f102a220449485d513120e4c1de8de314320dac09d80f312ea209c4818793275629ea4c4c93b13e2268c4f584190626025c29c85bb13121d6ca7e839d2a9525564a3899507c61fdc0c589551296560c37a8940928f265430e812f025604b44c783fd025a044c08680e5133a27fc3d9861d0292101c202839328ea2204441891f10f227a42e385d5134a241c3878313128e13cc4d4c08d0126006a4d2d193135126760968113021a03943d9861d0292101c202899d13d2197c2ea89a3072651d444091930c3a247c4d289a9949e243451749a5942e241e5168a1d120e4eaa4d1c9f1142e27aa4cec12d0226043407289231106268450389f3133a52bc30280ef0f0a4c4c4f849a1872651d24cec93b1aea26f24cac7b30c3a052420384050bb20e7c43c8825105a2204488883b0bde295c91887c724fa03943ad8995132e044c096947513e2466c4f949979dee05cc1de8a06932b03944ca8ef713a2) (q (ReplayFast.packedGroup 6 0x28763098a170ff9286e15b833c942f184c0c98a0793f6154c2f687b90c1a05345038a138026282e27b9056940f27ec40085ed0c1a1b641538a070412006c04881b50481281e1d7814d047e090c0db808b0efe18fc2489286940b0ebcaeb49ab811626aa501c6d913a928062c08d1e93ff0adc44849fd892218fc31b87a693f7274c36c880093f3081c14e823c93eb135426e8ca093e7135426e8cfe93e3135461f49ef890e01f403d49ed8eca2c424f4c1cd0711278e1a68b8693a306cc8aa92e305f1273eb1a8d568eb303544cb87f10eb127361a880e9276926b6a8e910889730e4425c4751a3920f443348207029e0f6c44894710ea207ac4c280869357024400d496989e625a24ced401097a0b0a4bbc6df0d9a021a47ec3d527dd22562ec898b295d1b0e44a880511e223a4384959b0d85088e1c9822328e922fe198875514c51de632a87789177579449247ff8c624f623efc93507110fee1fd8c468ef322ec9b643fb8eca34fa004c009117d0e9e417918c85670a9cada428d877a1ffa06acd5f051a03544d189970fbe0acc4f483a7052225dc57d43a787262ec41d387791102464c1fd42b3872623f414882b312ef22048c98b41077a2d04a7c8d2691fb1fac1c98af9175a0ef414b83eb1102464ca7c8b9a8fbf265c14689a30fbe2ebc0c388fd052258ec6b0496d8ba258523efc7eb030e1f7a47ec883105e531c56f47df93562b7a3bcc3bf2c760dac1488b6312f62be21fdc9cd15f10e9e5b780a715f10ace3ef83ea851b265c4d180d5051a25b41fd83e311fa06341ea83fb0726053ca9f86f115be0acc1418297074e1b6c4c88d610de626b42ff877926ad0e9e1c98d251aba0efc2ff86f30fb64d5c622892306920ea44ce42b38bb2053ca3382b313ae30ec62483bf0bfe3e32159c3a70bb2519c1c983eb2842220c3ad882f221217bc0728977188a0ea443e82b1056525de1c989cf13a2001443e8c3b2312312247ec99713460354146896d07f60f8c0c689e30de2268c4cb80d5051a25b44bb83fb072623f414b89ef13ae27c42ec8b53187631244f68c1493e32b8456589ed155923f64cb80d5051a278c37889a312da25dc1fd839307d6220448f88fd13ae27c42ec8b531876234c62449f195c2234c56549ef9a4a320c6ae89ed869e279e2ff935693c7035414688fd053a3eda4bbc3bf0772321a47ec997134625b460848bd8caa1da63b488fd11790fee1c98181030e27a44f683eb1102464c48f89e30de20fec4bb94f9282234a24f2c7bd24a9278ea9f818713d206041c989ed07d6220448f919313d20fec4f289779686206459842db829a0ebc04b952d07120b6c122496d8fd61d6669384d71ab50a364d1828d132e03544f183e30eb2063414e89e313d2081c0a683af168225b444089a106d6279c6b08977188d25b68c994f913ca34a41ea896c8eb327a41c9875913db0a5c6ae8b3f014e27aeaac8c9093d30efc1de8b4293c71fac4f487590fbf0ef45a0475987260fac4408883232646641fd93fb19f653e459543fb9a4a53e459f428d81aa268c4cb828d0fd6061c1ed814f15be0e9c2ec8b53135a133c68343a7877e3582146c99701aa061c1ed89a30eb2081c1468283052e0e9c6828d5d15ba02143798a47188a1acc3ef428d851a278c1df963b299e220468283fb19f51d660c3875913d30a5c6ad47598f76053c1038adf0bb2519c3ac83b90ef20d74441882f2b1630cc5388c6c8ef3279c43e8c468eb3533c68343a785060a5c13b8d051aba2b740ea8085077e320c1a78778851b2b0c56e8a6f15c1080e2cc828c81ab03544d189970eb22ffc4f487eb13d60a2ca7483a71102080c5a149e993d22ffa476c6c3117723b445d49e98fd6061ca7488811106247c41789e9221227b44e88d27246e134467349ed9a8248dc68c49e995c248dc565475981aa268c1c989970eb227a45fe8bed23622c0a4f5cd29231e2cc24f4c7590516349c1d38b408eb31d645ff49cf9a3246246a04759830e2b7ca748883105e17bc07285d92d1e01f4884828b077650843ad88490d66177425a8d3f0c3a5a9206ac9a3132e1d644e7400380060352407c003101d22ee00188ba917f000c45f48958006225245ec0031179201600188048013000c00447598eb20e4c4f48be919f60eec14583eb1102247c91b87eb1a1127a64a38bfe8eb327a45ff94e91102464c5a080a90fd61d624f4c9e9030e133c56549e7869e32124e7c9a3132e273c4f38d5b13d60e4c14b83eb110646649fd8d0693d70ef41dd8b02939f273c3e68d0693cf279c0c38adc93cf279c1c9829707d6220c8cc93fb13d3061c56149e78776061c54d49cf9a0a251c5fe49a3932e273c65b87f71345277ea55925d1dcd27365d8890d1735268e4cb89df139a356c3f781892986279c4d18af893cf2d048018d609347530c4d1888b176127364ef8997031202e43f7871f238a2d044e6875910760ff430e882f1fce3ff409d85ee8eb334bc60087591a5127964f295c5121a31d24f2cc8723ce34a24f1cd5d0f9a34224f0c201050e08924efc9970fee2b744cb89e115022b2c44589de93c306244cb49df8fde2b824edc3db030523ee143820111f5275e1ed814f0db60ea4103829d13b6283c5c78991012a07aca978b8293a3163c20249cf932e062c65b49cd815202ac5f649cb88fa) (ReplayFast.packedGroup 6 0xdf4556833c97ef0a9436d946313221fb41fa83a32b52090c9ad837d04123edc4838b4314d654b45278685242215ba5f8c095179d2fb626a84e51a652fa6acc8b050ad52f9e97f818f17c326ac5ebc16113b304744ec4bcf811e025c5a14b498476025c5a443d38f360f4a5e4c1cd063906ae0d58536975f4bf45d74b398ae213d49654b01967202a45804b39967202b45854bb180260034ad18906975f53ac0904bad8f7a1b3c4c84b9b80725aca4c2c8c5040e07ec0fe827303ae06d45c189852a2a021a208d56d2c5604f42084b958c5a403a5c8c5bf16092e1e77c81351dd12dbe0bb818e96c70ff407d475f840e27ec3af93ff036a545400d4b59831e0fd4ab34b5582a248ba5a4c23b012a023c5a1c18f07ea241a5a0c1b32a6e470a59fc18f02ee588259ad1ff25a615c2598c60d03062cc40fd8e0f03e92cc630692d1242e15aa595d02721ee04b48304b218416006c2478b02960f04dc7cf4b058b7a557c1c44b03803626ac03d4b0181562fda57fd573010d2be605680a9166d2b8615780e92bb92b2ea208204958b13542708c9894a32b145288b20958b02ac0568b00958711f401c8482955b047434a4a8d835e4f42189c0f9062529d63ee8a7494831ddc52043038bd20c0a53dd18529d129d64c2836494db0a2c7634a67861a236c6b6494b8c16252a528c0a917ad292e213809509650b6e2ac82da9493081c5284a3786fa558a518c1512a1128be1a58a8c81f703ecb2746958d2a023c00d493f8f76081c49f4a258fba0a9c3a14a178e7e53c22aec243048201040e644cba89e1c72180c4e509c24a8216dd24929e103ee309819301f60b6c1808a3709950c063098193152a03ec16d83010fca157426d46cd8d9a209e2a989d28abb1f9404b952d12e24724524944f0aa6500497f871d145e19041ad94f1144a1574afa43018c26064c07d82db0602132e27287e509951d4635595b08603197c1ef85ed0c160ebc04b952d0dc647242ce8751048a1dcc105830106ca29b216dc61305b6064a320ca4b0c810b6e1d780fb0c160b6c1ef8a67029a1eec27785e70b8a52c43098803155a285c03b882709221e84317957325da4fcc39e9334942f29d41ef83af2802241c5188a17041229eca784aad81f629d416d8a67029a1eec30584ef0bce1714a588097148a1234aa9882700ca1e841b2835b12ad19063208c6094cf184c5338192953716045fc42db85b62a5626a8a0093db27b459d4a93852e0a2c6054a4b8c82292a53bc11d003527d60d982a723150b6e309819313ea29dc16d80fb0c820d2430583af0c26200c53a82a714964c0c3d092ff023e2a4a525c35118350b6e53b80fb0c26200c16d87a114950b6e30980fb14ee200c16d8a4b949627ca16dc0fb14ee0d6c309880305b627ca549ce5b06860df429782429523090412181e127f9292ea78873f0c1618cc2f580972a5a292c524811b28010b6e3ce879707be1eec04b952d03020b6c52482092802241c2ae80352be92a061a78c7a94fb0d3c64a4a7781f63b0c53a95cd13e50b6e36782da93eb27d453b4a7b8e7e090a53bcc27198a01146594a6f984e33143b28cb293eb29bc4fa4a758d921b541b28a718e7653c2537c613012e200c36d95a894db4c6c2ba4a6b875e05341c49573040e1c8a533c65f135653b2532d45725d61cf2531c957010d1b3e37086cf010d1a5634a801a94c3060405c4a5b829a165c519806c93f7081c14c823c89630a9c4da4301aa5a03d42ce83af029a0c02122c6e32392468c1224301860207345c743018b3a54b404b85eb075e053416481cd091a297412286e10d9e021c21f80050962525425a40fb8c26064c180865f135603ea28ec7a30d2103ee07d89bb215503ee30981930602197c28e817d2156184c07d451da156184c0c9860d14b6060c1bc83010cbe14741d789fb2346565252ec0172be5296e30981930602197c0bc8a31215603ee0a680fb137529561df83c9179103ee07d89fb039a0b7c4484a31811628c228ec61306021e4c3fe43018c2614741804a5389c2135466e4a4f8b5613dc7dd43018c260c043fe491b87b6246a525c3af02d60424020803513f2292411d404581de011250ec4d51a6d285e1d7814d023605e40bb81a706660734045960086030c0450b4a0789aa34ea180c3011407162cb4243018bda184c0c983af140605ac4fd8801140e022c04881a70bda1ee430683af029a13bcb10896b0ee21dac52589490d16021c3d383db040e0a741809572940717b43098193075e05340b08a1d13f620045018a0714971ee430684ef2c4225ac3b585c50d161e9c05d92ff091e02da50ec613143a064a524d5a3143d147628e87fc948b51944c24a41884a5b4a3a8c177034e1a560e693fe8a3b54b404b85eb0326183437191c9146e290440087510d2a29142cb84b50b7614742594695a89e154c967814b25fe1a548f84a458c1a22ac2b7924f2b012906a968193146e1b8c04b811b147b493c2594a378f7254b42f5860d029a13bc2e28a33891a066250ec11b023e053450e94b1039a05e41d78177034e022c03d85c1071243c44fd4a2f823607345174a318122069a517c11b075e069c084808b02d616b403d4a05840e0a645024a2da42e49248f04a0b8c1a02c4505825c944b0244511c03513752886084801b011626ea50fc90f0211))) (q (ReplayFast.packedGroup 6 0xf6c5c1480d8736203219fc3a9067d133623384cc868b11341a24b3187621b643e84b0b87760efc1de8b0a9643172c1c980b2960b1cec4e94aff9e321c72105c2090416124257cc1b31cdd0e9e1d483a694eb0d3c5b94a4f8776293a52dc9811591293e1428afa949703ac6104a45ad422f7a51bd51b16d528ce81f94f0945327a40324a23859226ea501c9e903ed00f60e28041007a26ea4f4c033144506f60de866d007207da4e8c1f5215207ea26dc20709b526162c5931292ef047c3d087c4874f46641d34957836652e4ae7849f01162d02485c03908610e9e97b83a68ef758944f4475fa5be15d239ec9ab02c2504a38bcfd5018a3be237cc6f91ae11b9679080c91db51b866998c0b0e0a35c235fd2eb28ad1aee2c28be48b531e6c3d185a88abb15742b845b795f22fcc0558b08887b1a0c21e45afa3a61a1499044db8b5e431c1c440fb840e55c410388c504ca545434a401f81f6007c14d82070c26136c4f9845d08163ae4a6b85b7012a0f3c10383a312c22fc40c789b7071116de4f980fb003e184c26d845d08160a6c10394d7074608fc1e783fd17e2063c2db81e3130916de4f980fb003e0a6c103861309b61174a6b83cf074608fc205809507fa25845f88081031e18345828eb904ba2d54a8a85b720a223140f545b78ff247242f486690efe29146b6808700ca4f1226dc0fb003e184c30584db0d764c0c3d08717079e0a6c10383a307fa25842db89e5031e1b3ca6b46bb89b603ec3dd801f079e0a6c10383a30c260ff44b08081160a1aec0c785eb2a5a0fd45aa8a3312b11aee07d83a30c26258400f8207079e0a6c1fe8081160a136c35d81770d7e3b3c4628a748d7f182c3ee85750ade28b423c89848d770f3c14d83a324e22fc43af45b7a5fe047c139834289b703ec3f684da88bb1b6c22e45af8572076c35f45a986462bfa1fac7bb18a90d062778e048663182c98142b389ea21ea121c077285908ae31891dc803f007c05c861312c2007c11580fb07ea2d8c15283a302ee0acc12190bb00c6568c05b81cd179201bc4f282050f4628da159c01f02ee03ec309896104560fd45b182a50746090c19895a3016e07345e482b300de08f44f287f903c625dc3d18342866306d4019823d04820df472d833d0ff2076436f83408487007c0bb860d0c26258411580fb07ea2d8c15283a32176018cad180b7039a2f24037823d23862c1411696250ade2fdc2ba422b803e02e430980fb16c6007c1158961054a0e8c0c281771802162c59f900903f6568c48781cd002e0cc459a422b803e03ec5b1861304560a9412186db28c60e8cad18bc88abb13d43d34537820e1252121c0b904860a941d195a3121e0acc3fc86e317910ace08f860d26061e8472d834306fa28a418e424381720a94609896107ea0e8c0c295a3020a242c3fc91c913a243c40e688908457007c07d83f516c60a941d1861312c2136c4ab900903f6005c121822b03b20d044f28389040a0adc18e424381f65a145b182a503f647fc5e7422b82ee4a0419a81fa803f03ec3098243149e007c115858b00c61a540098969168508ae07d82a5003e08ac36d946300ca293a115ca4f0486184c115801f149e090c5b180fb0c2600142f184ef054a0e8c4b08bf105661714246853716864dfc0da8a4b2ae2109c29d86e30dc245543bd863915cd14de2f182b30a6a001452d952c8a6b13bc29a80648567182c22e935a803f293c12180fb07ea0a941d18613003e4bfc159822b00c625840c78be70bce05ac0cc80f70aba0824590873b0daa2794ab1808703c6147621f851c84574bfc11542b3803e4bfc527824309de03ec1fa82a50746184c667858b00c625840c78be70bce05ac0cc80f70aba0824590946b13ca08f4372808703c61fa421f87a32bcd08ae0c794b100c9007e121861301f62d8c52784db1406007a050c68b2729007e3f983f5054a0e8c4b08b31003e16a42da85b70c1a063c0508b35056607d40d9822b02c23092115c16b0e7a26acac494128143018c090921124264e6c0b594570712107c11580a103e9007e59887ed09de007c5ac856f258e179c5a4401f854a13bc59886bb00c625841fa83a3003e063c5a1811b04121e0c2d785368d7706cc35d81f523fe15aa2d7c1c9225514de27785370a7216bc23b8be90d7615aa00fc3a30bce061409092112426004c9cd873d28ae55cc0e4801e96630fd4152806509de52c4598818e984b066460ac20900f52d263458477272a14ca29ac039006a14d2527c0fb0c26293c1528b48949f03ec3098a4f054a305260ec1d90d2130565f3823a949f090c07d8b63182a5a12050d1ff09de4b44050856b242a293c2d4863924221dec29b4c15854a162cb498482982706d4804434186fa082c1a0879b010d0f4e27a83d2949f18345274c11a5a215b2527c11b039a2fa2121c0fb16c6184c1218a4f13e530062708bff89aa3362485c60b07ea0a9448581fa949f0a941d1859717e208ec23d8063096611e434a86db0dc6004c5ff87f916862ab45274bff854a2fdc1fa823b08f6018c25986952c0a1b8c00984f717621fe45a1860b14ea54b4908857497fb485c0fd4a3786860d040f18a3697ef11e4b494bcfad2e4022527c60b0f4215d48278a4e848703ec5b1861317da27cc15286db28c60fd41d18bcf047609041218bf703c6) (q (ReplayFast.packedGroup 6 0x2d8c3f68c6d181d1aee3f98c0d0b9617dc1ce86bb17a20ac41a98779118e24442b996bf2a9e2fe23bcc3cd1dda1fb460746bb8b9628d4b68883b0aee1aec5e08a9a8eaf3d3c048c09109b91b1631c86c48e932fa461b42bd8eae0af2048c09113e11c0e0fa8a2b2c5d1bf6902862529e11b062dd86c0833b06ecb324091833a1a2404846c18bc6269429d46898fda2fb228bc6890d5a2592048c091043d06760ce80910a2e160626a8ad08a2f061410fc4d51959067e2e08a9c833b13544f98091128606743f98cac833b34ec2498613033a15f45b189970b0208041cd83c90bea1ed439285cd288e020c1438835105a20cc417880d033e247c42f88c90fb2087c11086790e921bf432c880511d21b0428b8bfa8b032e842c0858515ba2e620cec3c90e4a173498796c30dfa1c0c3bc8b630bea173430a88c9233220bc0aa94450b4a0e7c3e3874503391de62e683c9261e1c0c37e96c30f0e17d439294451a7206762fa85cd0c2a23248cc930f0f6a051c1cf81290f8e06743bc49439a76257c4a185810afa161464487750eb20c3466c495f9a76184c4af8b830b0215f42c28997174a32262728d1c974b139469a8a6719ad2e0e2fa944492bf34ec30989430b0215f42c28b63132e257c5d08add94ce2e124a1c3c90b9a4c3c37b894292bf13945d248ed8caa23b2212c427084a257a387c3550e1d2b3e1c782851911293e8418c9123662b7237cc6f91a75250e3828d328e37139460540918122137626a8bf2812302444f8424589ca135456740918e361374b6489f301220eb404b952d299203d40e682448f3f00cc977471b89ba5b2438d86e7149e222443f879f0b9223e626a8d1e8f3f135450084e5294a34cc3f28d3a8e373b64a7686b300fa250c373c4d5173d16965d0944715a51376b6485a516c617c400f828b077623d42e5839309ca49d426a84dd1e9258d4b3189bd19fd169614583bb0c2616944cb85f111ea172c1c9871b199649d426a84dd0d661d6c2bb96352cc64fc467f45a58f3e0a2c1dd83e3029e184c4f9860d11ea1ecc1c994e90e36332c440888311121acc3ad885d10fe13545c18a010dce16942f583ab029e34ec5cf87bb07be080443a82ad07124e7425a807d02c223e25c1c4ef2a8a53b46b680052b391e7e26a828b0c261e7c4cb89f317060a2c46e88b50b960e4ca748eaf110615dcb318bc1a332100a45ac8b519291e7e26a828b13e61e7c5c1ca011d5e34e23cfc60d09aa0a2c1dd83e3029e184c277954529da35b4002959d0eb6332c69c479995e2511c5e0474781ea2e0a28bc747033e17d43ed85730e061da2059c34f0be20ee41c985cb01650b363cf87990346145a10bc2af072a220c10b886905990b2e15783c10595085e3d98881110621d48cc82169aaf1accab445178966494c21285169a9334fc7844d4186de50621dac3b5071134fe230846d08de3c2a365c6cb1aad34be06b92ae802b58dc00a900502663b824e7d55d139d1b7e36f877113a50b4e1c682d307d134a635581ae9a4f02ec5664c87990e1112683c20f23c51b2e2bf8cea896f14b425b430f8c1e1b2c36e8d07061e09943e5900a9a4b12cc25a8427091a006a68cc17323262204b664d098fba245c1294d078d961b741294d0586a247041f2403d876617b49ea803c8973175c25c434b86960b324a7c365129d33ee100828528952d0683d94728d370e7c34d48db8366470c5a088db22a923be2ea88ee99e70a141a582af03a10b4e8df82d299e3094c3f14ce987621b7c52649ff840e0f544ff4c878d0e485c13d49a186922682477c285077623ba618c14d075e24fa1d4c3a9190d2a8e6188aa301de2b02618c0e901d630c245ac57d0bea0f143c788b50b3649aa673c3ff243522d68d9811511693396106801a87cb0d441c683e499a70b240b54b13822a044c589408b853a0f5c1d7814f040e022a18bc115062d333e161891a916717c44594ca3829a24fc15b8ca2996f0d54abb4a23852a2df2344ce510e3a1a244d3409180160244511414181ca03f407b8141021a246a040c359010132be1068c20816715f40594ca3940a09742d84ca1869e325a64cc5b916b50bde1be837105ed321e0d989fa93ab0ac41aa94bb058652aa045c08b13ca1b5410281eb2bbd022e14e820707ae0ebc0a689d51322022c46c8388990b1e142dc48b58f1e22d2641c3fd20e531d69668c6098db0f2c72c4c55878e396257dcb090e0a2cda4bac88112ea2bea624c3bf077a2cba4a5c94b1005267e1de899e988f222c67f4c45a73e1bb261dc35118b12fde3a88bf709211ba635386e898670d3c5584c2f85421c44a504c2583aa07e2610c3d52561304e1a78b1a98230efc5a74bf7841e09e226dc01709b52fc6657804519512fa662b88cf16cd2f9e1b28632906b051c41a943496072c0c24841c38eee04040e14bcf982215aa5e6c1a12a612c0e357838895c30734581464786a2191a223c545088d16b62dd85ac94bb0e5c57042ed85da29725c1c3a9273522be2bc88ae92cb0f344b24b6b871e500a52fc57b14bd2d0e1e28b42865f0cbc9094b63803e1d625acc477271516c610385b08b730f542dc4081853602025a4c3590ddd164e3338592950b0dec54240038caa000a349c6510d2528461c88a1094330ef450c45ad8b5a4642118c2a104612d0e08a8bcc967f) (ReplayFast.packedGroup 6 0x2bc30989610166064c1fe83a10fd2063c2ce8011152a083a008c3dd056223cc0ea85b9196e0834008874c841f184c05981a103261fa416384d509ca1de4b688c90834302cc309819307fe184c28881a105e202cc15f80af031e25842ce842524b21c5a0d0c3ff0c261fe428882bf015e0f3c0598359031e25842ce841703ae18dc25e8427093e083c0d0441781660bc430982bf015e063c2ce89610ff217a42888611079e0e8420b9259003648a410687de882f02cc17887590c260afc05787a9024e58d42c883cf082e215415f80af04f602cc35e8113022a1692178c3ff057e02bc05982f10c261fe437f814d0e5618de1e783a124c209cc0eb8b8f122e18da395c2f10dfe0afc05786130ff217a42ce8359016649640a683cf0742006c95f820d02d60bb40fa47178742339461046ff8166224a178c2bf015e184c059818f097a16741ac849f0c261fe415f80af0ee61db417891eb04f6075c18542f18c2602cc15f80af031e0d6428883cf0e2e1bfc178471784d6104a178c27706fa07d4178941300351bfe08686bd81661bc416384d509ca560c69b45a599220a5457a45178562308400b82f48463081c4fa86c904610b561be837102e9098622c916683873c5c77785491e190676b55871682f716ac98d4175806e5962080cde705f102ce05989f281f3083c13e40b397da0afc05782a10166040446e82b101f214fc15f80af0c2606541fe94ab02ee05d2080c0b317da0afc05780f90a7e184c08081950b3a53b40bd825d26c24f6a080c3db0fda0ff43d492b9033a05dc9ed825d0202070c0dc81eb22aa09e40eb81a3134906761d08c2f0346067413b827d0e1a06bc3bb81bb1afd06761be819d061502ce5f682bf015e0f6c30986bd016202cc15182610f5a109c0ca40b3857e02bc35e80b10a2e275415f80af0d7a0f6c05885170b3a184c0c28bed029e0eac22087950b4a09740bb82c901c613e416a817f01f214fc2c886ff0e561ff431986fd2a1e47ec17d81ef0e86120c25581ad158a135466d80b318c91cae36b87428dff167422082c90756127c9db87cb0e851b760d187428d7b145c15f80af17da0a8415f80af01f214fc3098bed02f70eac1ed818502f650043fe8acd0ee61db42e3c1eb04fa30bc185417b830a1eb425e859d0bd60eac1ed814f02f60b0c4c187950b4a0b2400d816b01be171428187428b4b1c4c388873b06061ff228bc0f90be214fcb1a8bed0c2606543f98ad90c2a0afc05789d709aa171a213c59d082510962dc81d5260209ea20bd2010a2e09ea180c14f2a4d0bf689782fd0e561cbc8b742fda2e61cd48b84175853e0d641d082b1240e0754773827b041a4f7435e40f9882e2fb42d2830113e6183420b82bf015e2fb415183db029e05d405880f9000a23fc245835902ee4f6c12e810103720bf48aa87770ede07acad5808682eb27cc18085e3082e2fb415f80af074218341ed814f02ea001447f848d0916241c080842723fa1ddc3b78c2f010d0c0620b8bed003e06143f684d5152a1fcc56c85c70c2a17d469d42db8c1a0b6c222868b2c310b06277814f0bc60fd4245842481f3162c6b6830101f105d627783db2ace046c306814f0b1605d4186830114821e543b7808705821bfa32fd21713a103e607c801a8c6f0c0c36e80868c3f28ac12e455d8aba15b22e3c8c9105e347c56894a7173d145e13b91db23b21a1c18544d3841a4ffa20bc2bf015e184c3ac89f302460652180c4ef1999092e2728a1c82470f6c32f859d04ba12f4483410b9d663bba057c0af0eae1aec04889f30afa0e8429f861312be0f1c0898c550b36172c2e6810b0f0a20d41e682b106a6187c827937305e6430c00b81230026054420b85c70eea092c3fc8aed299218da125c7ed079a145c3f185b504962bac2698ad2849753b412594fd0601171e1a982b10742171c3f487f30f11171e2e38ad92a5a1e6241ac95f18aa172c29f8127106a1fcc3f688b51ae520d662a85cb13e624e49ed89430fd220d41e3949b108224a462a85cd0a7e293c577494389ca35ba49cc3c7293621044948c550b92172c6a887e91a9651246a946378fda0d4c1d0814d29da03fc31b9043002e25947e1824b0e8518de1a982b107420534a7680ff25ba0234821801703be25944d382130c6e4e1a41ac9a929d91e660b593b70c7e3eca12bd3e104ad1a76b3e96ac8c3f03941e385f10a7e3154089859b0d3a042c1a4878525ca3e9a2d2c7f301a902be3ac80af132d0b7e5338cd8815f1d5c35d8091015e024435d87ed05be27cc3f9801f0bee558441d882f0c3e172c27085a5217a33e441a87988b4b169466d883581fe35b230fc5f72ac220ec8cc89f30fe6007c309963f09aa13842bb894309de35b49cb8cdb12722e1216fc6bb0fe61fb441a82de815f2574057861e92bb184c0c78793015e1e2616f85c90f12134cafc8d2285bf2a54b1f41759ada0b7c18640af93e6184c0c780af01fe35b418040af8fd202bc2e583c709ca257454a9438815f007c1e385f7015205d48c988c70ae6353469080af175126968268086932f02444afc4d5166d250e07f818e91d347fc5e7480d901a348241ac5cb0b921de4406d0bd1aa9201685e8cc68f13347485e8d4e8ef3172c2e48d208ed31e243b446bb978e02443ab89f30c26063c38d87f3161230342e586bb16b6)))) (q (q (ReplayFast.packedGroup 6 0xfd40edc3db0586076c8e889b7068d0bc610f83c70bea1e04444887f0ae623e216fc0b109790b66731821e8583087c1f182c0853f0ecc693421f853e087c0c2895e853f0a7c1cc83c7008a087c0088bed05461fcc1e782df09aa347c2e584d513e6004463d96d105b213842bb891108050b7e10f83c724da004214fcbed05e2087a0cfcd6d19020c320a0c29f06ae4992048c20707aa27940f5829d040e0f544f2877703b6136c102823e8023137426a814117da1fcc0cf80110afa03542c289f3152a2b4416f8d388023067c00883c709aa02440e8c5f515a20b74a228b63173d067e00881850283135400880910282067c656414185820f1c26a89f3002202440e881410aee15f42c28759084a32b41c6878111064664201cd3919b2172c2014425834a33620a0c3c7002202440a084d50bea087c3a68d388283074416083c709aa27cc1e485f5002202440a787b907661b5c3ea8acd02821d645b1860d034a23fc24681a7043e0e343c0828b24ea22042cf891f0fb213843c28b852c4233cca21852b18ca08064ec89a8828327cc16083b30dae07441e384d5079217d43da8011012226bc10084e10c2a167c6568cd918f61e044de94fd07ae220c0a08b9e8403234440d87811959074626a8a01078e13542fa8011012207443bc84e50c29074616083c709aa27cc2fa801101220afc0a787b907662b343ad855304021d645b184250ae618545cf8ca90b3e33cc1a88c7303a20f5c97f82ad25d110960088091078e13541008b6311a2206c3c084248403080468f451590b24eba272c8c711a2247c40d92370f022fc2160c01f2149080607782c08023257c44984dd04022d8c3ac884f107646644f9801109ca0f1c85e84e10a2a172c37396bf12f2336228ac3c7217a34e21e3c01f140d095e00f8d7284031454008884f04ae045c85e84e1107a205441f886301520f1c2fb857d18aa044c2cd85cb0a9608045de4257803e31542e58d7284030a1c10082568a2b139428a84e10a9a42f44f989bd19b115362728515003e27cc4de8a5289cb004427284d517d61aec0228bf489cb004426a84e50a9a172c500963e8a9b007c40644e5909e464c46384e48023004428ac95f0e36145426a95f91a651456125801f8006007c4f844eb875e26ac8e644e58bee15ca160c5c9115e13ac2bc8514833f2b445f985cd1361007e00f87e517d90506b0682ad033d007e3ef88f5008a20140a086890c26007c4a588f913e622d430785cb029a1eec47f848d114a1d6c57183f4803f011445a89f30bd6053447c801f06a2183c1cc85cb13e60afc3dd897711fe209c24683e911320b0444186b323321f1c3ad84b3236a47f20a0c8050c1e23d402283990b961f7c4f986890f76184c3ac85f10afa22cc46388c91196234445891991056206c3e487c70d661d6c45a83510e9a0d7445d80af0f0a050427282911a9606045d341418bd605340a086c10b8a13a4279854d021a246c04984b491772fe4549829116b626f4a968be501ca235a45ac689043d229627782c1112d20d64d49552904f0eecb1e48058d123d3a3efc6892c9d1e6615b8cce8f2b068c25a4789a3ce561c631477d86262b7a3bbc29d23c11dce3da87b31ae51dbe1b796b88edb1d5c52547018e02331a3b4c1a9159d1d5e07480ef15650c4e1898aee8e9b0d441dd8b208d531aa441343c194aa2f7c1e08c628e6b2014656472fa17a3162395d2872a790d4e3c783528e2f178c6924709875e328a380c53f18e916965ae8a4481a7034c2d24517853a145a1a5c38d06951bfeb1a89ce8da318c44a746398c722f322c1d6510b051af60a889fe8d6f053c52446558d762f1215ec0e1057918de1d7952d02d6179c83d823c81f709cc07d4611829e282a2f4c959020d16a62f38a64864f0c9c2d445a586fa22fa2cec15114250a1614e88d883a30a140e8451786ea2a12234c4692c8208747a94469a19611a488c42cf859e0ee4acf4511987e4ea468f44fb8de21df2163c2c72b0d127e1ec8346884b32b45ee933916f9105e26a8d2287430c2c27d4353917646ca189c78f1561067e2e1819e85df0a1c4ca42c7a32a0642123c2b1295504a60a98cae81670a8470e40af8c1e1b42040c2ef048d000e05986130326000c15f8081015d000e00189f28023184c4524003858e1bfc001857d0b0a1d6454a80ff1ada2ffa001c6ff0b3a0c4c2e58011057e02bc15180030bee185446388c92332105c1a9917f06a61fb40a683a102522efa20bc3130006172cb6883f589aa31ea001c0110fda02cc5a782bf015e000c1a986ff0b3a053418985cb074202cc2fa86151192466457e8129ad7e1d6c28b88a719c9000e00880b307ea000c27e83130b960afc05985f50c2a23248cc8afd12e62c6c1ce96bf078a04a459b930f24d6195435b87010ed1000e00880b300060fd63f68b4e80070c4c2e58011057e02bc2498725016609242fa86151192466459d8afd12e62c6c1ce96bf078a04a4987926b0d6e19e400188f109aa1c22189c01105e31fcc47a42c78c2602cc0c94011802227ca107c4f30625004615f80af0022184c059819312c2063ca7680ff0a220ff41ff820f0ff20b1c046859d00364afc9ed8c53024d0b1e2f184ef0c160fd4ace848b0eee1dbc1b282651d9d083ea76808d0b3a1dd424f41a188361202008c1a1057e) (q (ReplayFast.packedGroup 6 0x115c788445584c211b422a8f0e84c311c4237826093ab11e42214489891245121ecc3d919e122b645684631e0d1cde83d82fb0cc61cda4e8d079089a41da24dd13709363dea31ec6670c791bd65f986f5181d22b64568465089a3c3a456cf0b08b24572022c045010d0e0e1c188ac939b0e444e649cf877e537a4cec4ef09ee042243bc2c32846006a380cc750e0232e20afc923105e24a40a385d310ee27bc0af45638ac627f42e2424786aa091a45fc2dd030a20123efc5850b89042e3ef810b027a04ec76f47df9dd641b409c90068d8705640418ac8822b044c08a8b188c2b0e0400b82f2811f1854267808e8c43133c3144289a5c21f7c26786c284c7200ca7889a7029e0f643dd83b3038200f41339401021a0a24141826307121884612805b13d2050c4ce882b110a0d7497088be8513500440183b329e2053c1ec87bb05120e24106826b14060b0a133c03d076653c4307814f07b21eec72f80b104ce09cc1c48a030f3126de1eb92ff1762287a4d8c3a3055256324d3c4db06a225460e088a48e7306ec4a84737808610c2398c7370e621ce48bb49a58c0205ca3f0d0a30fc1265e2ff8cfa8007000c56a46cb80061b2a4cac003180518d6001863488bf000c22f44e78006139a4c1c003167925e6001960e92e7000c9de4865800621924b2c003180d25860018d6892bf000c67e495d800634322c3c0030b0d25660018aae929f000c60b4943800631ba49cc00318cd245e0018c5e9223000c64648ff8006323a47cc00319bd23d60018d0091e3000c63e48dd800632c246cc0031a89235e0018d4691a3000c59348cb80062c5a464c003197d231e0018c9a917f000c65d48bb80062d9245ac003186922ce0018c40915f000c61148a58006312a44cc0031899224e0018c4e9113000c5b8487f80062e72427c00316f520fe0018ba2904f000c5da481580062aea406c003154920160018ae48fbf000c69547b18006346a3c0c00318ed1de60018caa8e9b000c5f7471b80062f6a373c00318091b0e0018d0a8d77000c6b14689800630f2314c0031a59189e0018b468c2b000c688461380062ee22fbc00319d917d60018cd48be7000c675449f800630aa1b7c39b02dd0d7e34f86c28473180c1de834f0222029c93e835f166502462c7853880db0754a9f829901220ae4036849f0b920ebc1d183752d82081c8e185b10ea208e4058825d058635041b781f7036e17c408380db046f05fc11b819486df54fc0488299057217240ea806d093e16c411c80b1058635041b794ab03de239c12045cb8906172c23f449f836a018c0fb4239812254fc14c82b90b920ebc1d1818c80db024415c953f0532172424f81d500da08e45c5406d85320244120923d036e0ae4a9f85c9093e0ebc1d196c1040e470c2d883750ea207540c6819502fe02c412e82c31a824bb42f8810701b601b4b6c449f8b6254fc0488299057217241b781b5048207545ca921d0be6239c24f45f380164d9a2f8c685092a276413287a4857354fc39d82b88b97163c83d42b98532024412081b507aa5b04103953f0b9607ac4f283a328e2161431382b914d616c43a887fd031a097430484f90b9b186c2e245cb8daa56fa048c2990b6201bc2e5814d075e17c42e68a4d012117c62e585f10b621c2495f45f18b961fec0c587f88b9b1acc36a8a090121172e14c85b103aa01bc962948929cd172610395b32399167e3ce95a68b3724cc0b8430b83d60c2c13e45858f7a1efc043458186da41fa2bec2a70db6518a2bcc0031ad515ce87c90f308a243d22a6c2831852086c10e8f4c8a9757ec77b4511877a0fac440888323264664ac385111a7109161228a231985139629680730139138600189f689bb352469f847108ca458226dc0031979135677a80cb1ec110960628fce882f000ca43440b8006585a201c4c121e90fd606380cf1db50f3e1d781cd135608f21e3c0032a810bc64f68b4c85bb000c5a242cf871a0b3a16cc00319150b0651b8c38853f2c3c2678b0c84af1744b65424b977e546c68b4245852e0a445dd421f877e18a20e0c003038107ce1438b7683a3000c0f940bb8f1e2c6a047c0031a61022e00187f10fca3302008c5ed1662022c06c86b68007000c00889f0803f3ae404740118176007c00889f30afa035454a88f514ce3002008c0110b0102ee10f87f317d90256090855c808b02ec805401f803e004426a81d0803f0114122809504ae007c16e80d513e6299c5294095803e004457740458022091456c80450bea1854464882f28c2004456b8245002201143d88aec811f053c1ea82070746102c1c48095011e0adc00d4045848a011400f829f0be60b0469e40458022007c56d804515e1091612585f5048a0a7e2e68e4b0c29091610f87f300220912125c01f043e1fcc125421fac9e0046008800313e100464f98011043e0d4417882d905be0f1c2fa83bf0f02220c444919910fe0a7c2e58b212b6e22cc2bb875b0eb213bc0cc9396853f0a7c47a42c1808a105a14fc01113e60b040c0821f071a0d441f180030c2600f41e385f50f024d5c44086f1123e245c9d5878505e21f5414f83cf0eb2069416c82df0c1a069c0ed945906b6019490b81f8879f27cc1608011043e0f1c2fa8351071a4d5c378891705e20a7c3ea87811102247c9d5878507c6184c4d7819305be) (ReplayFast.packedGroup 6 0x22048c9835e801329bc1568351077a0e340a486350eca1d843b380ef14e61fac3b98d730c060ae464a82af2b8a39340888fd9131e20ec41e84ff0a0a1edc02e805f0f1a2074412806b0d46002215cc2ad0eca29bc1e58c0d06a20ef41a5883b232620bc4408bb729522bb45de818105710f2e1de828b07ca22048c9834ba9f234e2183cd51055a18d42ec9231105a464c1a58a6f060e354c0c482f107960d7ea7c8d1e86971bcc3f58d52860f1fac31a42ad86be0c1c31a834b055a061c553430786960bc41838aa718ae29bc1c98c3f0a221804148828b133e2d9c5e38c1b0b622984036435f86961fdc31a434b8c6a31441a5835f05e230fc44587ef18b10d2e537834b05e2315c1c983d118a10d2e31a8187154e041c1a5435f831218d2156c63514de0d7c62b8c430ba2204c5b382ad0c821a621afc3bf0fd63162183cc57188629bc1de830701d655ba183ca6f077a1c9462b8c430ec61d742e88393138e18d4409828b16ce0ab43f58c1b18b20c1c4c58895282242cc33c835e87a30a5c28842ad94de05546218c570c6a041c205910906962f1c416882f106e0a748c9891f1106247485986b3057216c41e89463055a0fea205ca6f18ae310c2e88a0a87a31fac62c83bf0bf642bc5b395cb0fb50d2e6218a6f221220dc48e882f110620b48c980eb0722315c62889210d72230c47595bd178e30dc5b386b318360a641ea85b103aa518c15683fb2d5a2c440588b6114350ab64ec825d187e561c17841cb8c060a4a0dfc393073a213a068c34b237e3a6a023c6e7050e209a008c96114a61aec0238011037e17b415687e5166221943ad819309b60d740e0888706b620844a881cb01ca26ec03e80d102560a9c168cfcf02ee416a156c4db12a2070420586bb0fca0b641568530859f4d8408542ad855e25cc1f288871042220c434888110da0d441d98acd0eb60b3c07280ef137601f40688061025623340e888d9033e17ca0dfca53032900464b08a530d76065400884db0522209a008c19300220ab40df88a4855b070432a4011802211aa045c5ff139d00462f68b310eb6269c36c828301ca00440b08241035227dc48b808b0e360abc1688867123e48dc3bc404792c2294c35d8047032a0ab40c982830db2274c05283d113ee29921e8c3d1040e0f6c35b866912f90ab64a8819503260ab4072846baa5a14c2230c3db120d0ab615f835b0db2274c3ad87e5134e072c532829d0022408a0e5c97307ca0b3c1c6888111fe341448f82ad0d6e11bc3c0404792c2294c0ca87e103261aec39f81c1007a1f944d3835b008e07443d490ad22a6194c0628f0503ce439c8ab81cb089628a2023c6bb03820d6c4d380a50a561184023808d8be613443144047937618340e0846b076617b40a68047007e1392023c1c10b16154c4dd85ed029a1ee4046800b13d2024c23f8491008d0236298808d120e069c1bb9413135111864dd860d0d761f9423583b30bda0534230888f09ca0d0496788ab135214c6310895c89cb1ee427296b3220613d425444e58f7206942724461876605343dc846110f216b4296446188c217ca295c1c106b61f944d3846b076617b43dc91b501b219ec2bb85310b0643143b5852b23a64e545d9868b018227fa298c0d90c1a1f941d985ed0f721d7c4f4899d0a6251049ca852b25be15ba298c99d0a622d6496f856c8ebf168c24293950a6222ac927467b88d603640e091b50c1a0d6c3f289a7007a0ecc2f680a50f7219ec3c2852b0aa6513c542853d0ebe2a540218a9b2ace156c23f4a9b83ba07e254ac7b9133a4b7c08485750b3a11d436b84b28ebf27a423c899d0ebd2a16afa88ab13d20422295c60d029a13bc29585c50ade06640bc8a6b80f20e2233dc0a514d61dac295914f2bea474c9ca8bb30d164dfc8a590e3227a112c33d4a6ba59e03047c04a658ef202b438d47e183261aec3f287e1018e07040e889a70f520d6c88047e1832a1aec0528a65038200f420b853f14d6269c1ad81f5211a07f48ff921500ca43d4337844b21f2014c3f04a6b807a27a41ad81fc94cb053c1ed9567023606540e0803d06b6299448389e903f929961d987b9041a514c1c490f1160929568f68a5c8e9b02a4055874c94a71aec527c7f312c1292e0618f9a94370b0c50d801a8c3f0ffc1ab81d514960adc30f818e94972dbc524c3572955291614e920888df48dc3734455841a514c03d827723b2476c694426188aa09842378f0c948335c49198c90946f489c22249d193a2118c22b90748c6318c4b7b4a35a08e4252511cd71295e2d2a50fc2771a0e09ea394d11f0e5244822a6c54d1c851bae39d86ea8d8708543614a1d9eee3cfc0998ed09427284c09c812f1d99284e79581331d9500665958019200a04d4811476d9ece3cbc0978f3c8eaf1db43ab8aa0941703ac4f74a0786b20bca501c1f703fa0cac9694a01a22e31e4886444d9402115c22691629403457c231916a93ff3dd47af8f731efa59547bc49e38b12151c19992c6929f0d3c1a8894e91bb22bc46488dd13c6245a4fec3af2ba927de14586e692b3527c4f1895893e748ec11d46558caa0a2c45749f181d622ca042c085248911b62ea8a8888c31184899846d226911862308463228d27be1c88def14d9264e1ad8ae6926f264c3b5893693db0d5460c473596461cd45ee446f88aa))) (q (ReplayFast.packedGroup 6 0x1f04392801107ae01140c185b529fa05a4365859500c2110c03281c2808b0ecc56687710faa1dac36b85ed029e1ee40bf804503b601dc03784b683b702dc0f581da835b53f428c852d02d2110c03281ac808b1dc43b5804509160ab20d2c3b3159a1f043928011034a0c6c29e820113750ed62a885a10a9d0d9603b801a86bf0eac669435388e2116489f434b8bc617641cf882f23321a6c0ae90b30b76355a18dc11f12d645e4b104319a9ee56120dfc355131106be1df836b1102247c1a88603137e52bc0d78a1880bb0d3c1df83930d421a6435a8a11139e01749ab41af821a1e14210875882d30d4c67b8319193a0d2c55e839102d233bca8f8cd882d30c6464e834b157a0e441a98cf70be606fc594860302d226345f281af17121fc436d8cf50bb233641af890d00fa20ec8c98a0f1102088c61641af863206bc64e41bf86962af41a98cf7063232741df85f306362e2440985d9037d0c6e18d8319193a0d2c55e835319ee17cc3f88cf506ca2f9407c8cd886cb17cc3f88cf5063232741a98cf713ae1bcc616431b829e0d2c55e835319ee0c6464e83bf19a20c6c4a394cf17ca0a441ed823117110d2e66c835319ee17cc1b28cef11160d2a1b2c5f306960d4c67b8319193a05a485e82c717ca06045c443198be60c643fb8cee86bf0d4c67b8b2902ba4d0448643198be60c643fa8cf4863317cc18c818916510c661a98cf70be657e45f2835f20060c621afc5f31712530c18c435387960f421a5c18716510c6e1c89493105e220c1df80f3215e29b42eb895518d22d4c24f8c5117862d7c3f8806c8633062c55e4085810a2b040418b8c860f284c79941e59e463c6c2a18f248007000c4f8880c83bb0c1c6878a0082e71ab4546416982d233440b984df19dd05ce2f981730fd633da0b9ccd10be605cc0dfc7f119e906be1638cd882e7546c8c78b892ab22f920b4c5f318d205a414b8cef0fd61fc467b8a4319e905a6149860119b1043e15e83b481f329ec91b408f83d206bc1a5832906920fec90a81e503c2043c24280f907021ee41ba85c1070a1efc2c286630836107c21186671322023c09092592d3a08ea047c11b034e2cfc12e807b0de21c6404f93310e4a061c0c282fb002206fc46e808f13ce1a245b487b081f30ca40ee9211063207a4087848302e60d2c2b08567090a03e425483fd031a35d41ad40f983d2043c241834b03ba0ca4090925924220c642b383fb03c2079490a81691bea004c2f096cf14620db407c4169975e05a4b4e81671462140caf641dd86320ca40f4810f090605cc1a585610ace12140c3831b03ba223c04d80730b9907761a5810f03d2121424185670ac20ca40b9831906360fec90a81dd03ca0d4c005817701f217321a9c32907f607941a581e9242a046c12e823a863710742ee84a910f64aa40d34319865207a4087848302e60d2c2b08567090a0fec90a8531083a12a418c811b034e09742694319865207940909259047505ce0a792fd291503e624886ab01f1043e0f483e7242e17cc1a58173065206bc1a4810f0a8e06241b2410f86520fec90a817303ba0d4c0d781c7021a0d243c2835f063221bc438882f124a22143c2814f0312043c4aa835b0f4e08ac64f863f06360f145ba87d90b3250d21afc32918d105ce1a98329035e0d2c0e3810d06be1e140b98b150a9631aa0b9c349063221cc4388841110a0f941e18ef702e6180466e43e587fa255458f435386520fec0f081af0696071c086834906a64bf4090835f00261e14205844f14fe2afc1f28aaa889f062c1ad93950611102e46885f712720f96301951724f90d4e19481c7021a0f9420581c106a5102e0c38abc87cb06141f243fb83d206bc1a583290692168c347868d04c20d7c306856b09de0ff41b243e5831220521b2c365030e327455e83e50d3233821f2c3b9077e31aa1b2c5f5118e23e42fb845f16d20e34a8f801086bf048406f856b0c0a17ca0d7c34b06520d7c0f481ae86bf182cadc88e905cb037c09041af86960d7c30583dd03ca07841f2814f02ee0d941fd8483090a15a43f1826b0e2a462c17281af083608ec0e08187013d0fee1fd835f057e117c3f583d087f7112c1f3d21704c10b9636882e5171d0d961a583e5023605dc0a7835f03ca0f743dd836526e2083400d803b04750d961ee884b06ca198c24284dd0cc21acc29c819d0b061f9c0c3823b00fa33d45238abc86cb053c1ee860b0b3e1eec1b28087063629c4368874f0c721ffa1f2c35f06520d2c1ac92fd2422048406f87bb07ba54bc0a880130326182c3dd87eb031a495c6ba85c5013a128c26e848507a333bc26b8cd886bf0ff4194835a86a724e44638931093d0d2e900834b03d2120c1a9835f03d2120c1a58329021a17cc09387e703ca071cadc8187031231a41a48cf5157a32741c98297125e0ee41f389311712220caba8c2c86bf07a4241834b19de0d7c0f4848306960f2e3f585f286bf07a4241834b06a70ca40e3810d0692338c634835319ed0d2e0f48260860f10cc500844f08b6441a15cc3db0b8d0ab62f18585010e068c296918281431ecc4ad406b8c1a162c4c2830d014225aa02fc61f25fd01763a2869f0f1a22f2004c2ad0c6a002402e876503162bb41cb8a57105a464c3f588a91ae501760048635060e062c56b400994de0ef4156800906d6) (q (ReplayFast.packedGroup 6 0x454c89d80271f7e4512035c2a32402189410c827a8043008403581230546065a091c02100d64804020816907b6048c30481db04c2060c312877725de18743cf945e84c30f6c0ee884d0c4a29120edc187024700840358125043901ae1ed94dd05421d0c130806b030217ac16f80930246241c1ad816704e6061c8ea87d10ff901ae010804102d25374130843f032a17742c6888f03b62d64257848d003602640d388ab13ae01ac29b87a683b701040b4858d0bba053c0ed84850c76128c2b24261808205a4392816d03121fcc008825f838222fc16c88a514ce176431a8a54843b1c9415641db887e18340a785dd0b1a22ac44784851236106c25185610fbd065e3128742824b183c9028632804301040b482a129ba1d0c3888021032e04940ed83fd07c9076e306858d02ee15720cbc60d008205a4150872507b6053c0c1811b1352065c2ee858d08fa106c25182b903871614b0841978022070411488a51ada256446c41258c1a02c41398a2b034e0974035855d09ee16342ba81c10456065c20a849480430a8402081690e86070c0ed80210c121c4415083db029e060c0c3861d043a53fca9d8bad09520ae427c8124804301040e181db0312182439282a129ba1d0c3ac87a9049202c4139826d145607d400b825f0c82008413085410a9218740bb906c84c305dc30e8a14804300848a990e70c9a5b9c8a2425f85420f6c4eb84130439076e39282a129ba1d0c3d4824907960744880914522a60084063864d1fd65b9c13990e68387070c15087430e221c34a6e81db06b6275c18196810c12061c10ec3db03ba060c13982198f3e54940fb41ddaa02578404c41db8f5206240c287f306b22d240e881070c6a000c82041c3808205a4a6e8725083211f42c780110f8259d20dccd7b03723d4410d8f868373086410e90c082eb0acc0d140418082187402081db03120f6c1ad87f10c121fac15081c3089605dc0ee825f242e111451b868b06fa0dc421088ab2c8609740dc817503ed097e1ed855d258e15b438881d72c8613dc13c826105aa09720eec1c3008205dc0c381db03120f6c1ad87f1029e08c43f582a10896110c3d480d50692112c130805b0f3e01949bf81e90072501c0ee844d13a21df438084470a8a5a54730829116d901060ed80410fda0f92020c72500221f04150844b07b60f4412f9217145a110c222831b030a070431686c5060207dc2f184ef038a4b04020853a86370f940ed425f83b60f94392801103b607041a481850f82112c18085e306361ea412f431b88961f040c2830102da0c6c2bb88bf114a1764030923101d220a21e8c72500221f040ed82a108960fbc1e887a9045601949bf83e5007206141ac830125da0f9a1f7c3db0886111451b837d06e207bc9bf8b5907ca061450386c506020f9e2778e2287a31c9400883d103850f960e0835a87a3112c12f860d109a516212fc7c101aa074412f41db83b6070c05283db029e0f2c0c4864104621fc40c383d118662ad21e8c06107a2134465643d1869e29f45b9829107dd0f2e0e0835385b20d34452431b89de18344b5856b2c261c1a180c5830b2e1bbc0838635000640f20edc1db0542112c03293750072197c2b980cd1ef2115c7ba42d1819a3e020edc2a108962ff40ed42ad8ffa1f0400841db86a63bfa0e1c1db0896070c0c487f30fda035422181d10f52097e314844b0b2a10d436591688387076c22583db029e0a840e189a70c8208c412f41c383b6112c15083db029e070c1ad82310382097e304818703065404af0809900ca08ea0e1c1db08960a8422183db04be18240c188570385097e0ed82a10896110c39280110f821ff4a00810d0559076e15081da840303140608ed083b70f6cab3810d0896321c0ed8201030e06144d382ac84030f6cab3810d04be112c643820107b6559c086825f0312112c64381db055a19049bf806526ea06e401c915509661cec13e42ad8896070c9ba82ad0587031c0668f20855b3d8406082d083870fd40e1425f8e4a05b400881c1032a22fc16c88a500c20d3412f41db87b6559c086872502da0d240ed835b0312004445f88a500c2097a0edc44b190e07040ed82018c3a09820edc44b00ca4dd40f4803904f61cec25941c39dea116487a41ad890609840b441a5893612647b9417f829e171403b818281c3011429840db88fe22b40b4404583820ecc5668045289e1f04392801107ae1f943dc80db0b7616d4246817f270e06944dd80e116aa035c15b8183068e09a405b41a5812626a416181a482ff011406d848d0f821c9400883d703824bfc08f80b702fe2f5c4d4417f87662b342a9944f0dae1f0439280110f7226ec07082b716aa09a41a3814b096503864dd86d71479036e36b83b3159a17b40a781c10f72036c3068a31250e26a448c877e81b707041d98acd0aa6513c3e0872500221f949c383b3159a0f5c2f6814f0f720c040bf81830b8a4a1c20780db01c226eca968389068e09a47d9417f8b6605fc4d481a582c250220bfc6d726b5011636b87c10e4a00442f687d5008a046416189a9255101160d287d507662b3436b87c10e4a00443dc80450386053c0bf81ad0b7601dc05b819900361e6407141c38fca0ecc566876b034a1e9434587d50dae1f04392801107ae060c2da94fd02d216540328260808b06943ac87d50dae) (ReplayFast.packedGroup 6 0xebc1178335071205f40934415adca4252026c01d0866036c8478409212a14fc2c58063009a114444d91f7265a3d2c037801b10121052228c6750876119c00084cf09ae1a4a20ac4f70812425433a84330ca2226c44f91f711ca112c222873309be425c944802f201a035c4738574809b425433a865108123ed426293f50382226c44f841523ee2394806844b005e137c944401d881211ec778804d211a04c409b9045201a070400e404d881211ec7788475009a162c228845703ee09cc7ca8a0306520d54822812b201a010c927899d101215d222bcef1018a3ed2228c40908f63bc484a858b208e1aec3a1950301963d2a026c40908f63bc423a9091212a16442948527201a426c095864f208a3bc4026909503ee031485a83291f6a3e5484c4409881242542268ef088131024846909508b6115c8479091253a07a47b6909b20fa42743a289d5212a19dc29f855b208a01fe03f831111a9102684a938b211e1144848840927724112204c12d26fe403212ad30d02564032128c513151d093e2ff8408849b09541278251049a4162127cfa9049e3ec212ad05520ca09547d543f987f2122489e8549229d12262a18488874f20ec8c983a711022682242c3910c890e761cf839d151d052e342814a88ff15147a044739ece3cf42a18f648897112c34b447188964ec2237c44b252511ae22585868877112c21d446788964a420b4c46702d1119626c816888c7138c0b4445f88ca05a222dc46302d111662bf816888af115c0b4445188a205a2227c47302d11136238816887a324343c440fb853203ea151c14d054505660ac83d0888f489c901421988b60862222d3e31469110e1eb8a1a87070e141c1443587ae21da16dc2db088510b630289e281a70dfc06942b98bca0ae21e0cbd3078110a61ba8614884b1f9c0e043ad8b022a4207dc3dd01f50bee03b8bf685273f54b168faa8473330c11c8d6f0726267c3008d328473330c1a7811102da10941d684291ae2180cae2919310822204494842d17764a5c51182932b0608e4574923305062a4c37881c70f2625c4a59820704f606cc8e18377261a0bec4ee918a885b57148c98881069e0f0ca5444298fce1aea212ccc318a20e3435d87e7014e35c2209c1ad01b616342c48428843b0874400440b90aa150c2a0906687f7417c42a854522290fd658185c480c301840b443ef89a205a2176d4f506b50b461e9879b250e50ec2468a7684531cc41148728859f15842b3887a8217042c16842a387560bb40b542298e5a1ccc89341df87ea109477a402ba42e11d40f0868f26be077c15182cf00564d841fa8229082100ae16782a300fa485c23a81e10d1e4d7c0ef83ef00563bd21f7c0cf21ee04cc82d42cf8546485c23a81e10d1e4d7c0ef82cf033a04ec09a813d063608a4159833b818e3b5a114c161266208a420c94b9013d0b3e16782a3a42e11d40f0868f26be077c11d83e724060fbc15980cd019e1a3c9af921703c2077c1f3847506760394151823a87df4f3c42643e787ce135219dc41106760f9e06796768677033c19d813b2d050cee0668eca85473b4c09a833a82170a8c08542cfa42e11d40f0868f26be0fbc15182ce8057485c23a81e10cd61a3c9af83f51da20fec20c936105a20f9c01543fba61a4d84168433ba42e1a3c9af83fb1d960cec76643fb87de4d8476f43ef80de19ac9ac802b08320f9e0d9882287cb2e4c1488ca487a31b0c5cb42018402146c79043cb85222a1a18dcee1018e3b5218bcf9b025e3eb2181c5bf0b7615942b08346860303ac65942d58dea1bdc37c42d18216271409781331dc50ae63b594e485672e1c09e813120c10ab626e848502d10aa66a580eb15d10a8e096813502623b9214ecc5106a2330a142d35d0c7a10b2140c5bb09ee305400d42618c2642f443f425f886a05a210cce6b263a18aa0f3c7f312a2079c37389611ab220b448f8629246e1fb42bc41e78552055410381dd8c3e3b9a0edd20703aa187c50f41c3a46e224a0cbc5b309e6550a092c3db053a0754a9f85b100da02c40bb86db28c60a141a3891b282618c42f8406b9aa61d9462c404185a24402019c06b032a01040b4806b043a183c319950f0e4a00443e081c125da0d6c09289a701aa0b7c0cb841d0aaa57842dd88970065065e020816900d6087439280110f82269c092860f03820d6c319950f25da008416f8197280217ac38983db0036037c06b91f302d61b041b885911c3a0a040f381ac832f0b7c06a817704ba00cc20c84f3112d00ce2c8803280d71c9400887c101aa05b43f681d1038222fc16c8579114a17641e28316806718d48a1914d0a8641c2010c72500d60084304860f055900860cb802109561b6c020816907b600cc0e1818703ba12143cf8182838701040b480210956065c01981c300d608720e1c9cb0c6500ce0cb806b004212ac25284ad0db61b4c36b804102d2053c01981a30b0a1714278859107b6061c0ee920303061e7c23f40338c3a1c440a787410ffa1eb431981250b8a1a3406d827b006609742798590832f01ac01084ab094a12b436986d70d8e01040b4814f0c1a2f9c09194410b1a1ff2091c6d30386068a035c02109561b6c36b804102d21c94249816d0312004412f81850fda0a8c0b4872507b607443d4806b08fe00cc3cf8099041a09dc0f481e30796))))) (q (q (q (ReplayFast.packedGroup 6 0xdb40fb82e103f511362ee92a888932c6c64a8c6118f629e46484445869e31fa03fc68100fd10f602c843c84a346644678250882b105422f845b1e05105677e844d226910263c886810a2a24221e3c39312250ed62028ca6874f29ac2e243658eae041c5379034834b126c24e81a4869b0e441c78a8e86030c0455a4345a9a624da19ac0e912a1097e12f84590769076e3f983cd03b50cb645c88da86531bbc00181070c6a40d2175c2cd14e10b8e2c7841912d20ab403189a9003649fc03b84d2859f469c85994c711d909561b69376849312fc2608fe6845f079c40241d38f02133c4a141cf87b629120cdc94f122e0d34457416989de0e0a0a5c5db0d7e466a06cc06f01b202da076c1610215039e23283ef12bd036601080b4817b12ac1564067874e314202bc9f906da2912029ccad01562c8a026c04d05220a2c5ab404d96f20a1c5ec404b8bb613bc1b285c4804b0f1c35d828f0e3500760998f3c801f003c7788025208a00740999092804f4f7c21d4025a12a013401288df0e42012a012c025009a003c778801d2126113c013841912c638a4aec94790c9e193484d909709060b3c25084a72432435c222404d801e007433b907d011e07f2025c025004e012c83e800f1de20074849813d011e4232025c00f1de20074849844f0832012c09c93e7275e403412482ff1a5e05844f94025804e124c0078ef1003a424c227908f00a60094328928323d211ba013c00f1de20074849844f004e423c240802500a64a0c266843911c2237c84d900d23ee1c8422984fd009a41f402593af05fe484499881771e9602f47da404d801e3bc400e9093009a258c714832909760bac92191ff01b218341ed9085020e1584171816507e9014e007801d1de2424c22784810ce6112484e4027801e3bc400e9093004e404409c900c804f003c778801d2126426c3278027009b04f48464027801e3bc400e9093089e023c83e804b0cee576446f88e30e4222dc9d7813905fe403492192110a7e11ac27e8177266208ea007c01d212605a4007802708ee4254848867500a6015c17f804d00ce4114047832d20fa427402c843b113a22dc460846b0cfe13f43a28b9b2135019e0268169004e11dc84890950cea003c00e9093214204bc44e889f201a22dc472901108d6426c27e864f1216112c3318733212d0136249804d02d2009c02b82ff00a611dc84890950cea007484990452142228442c81e925e641f2026c05705fe014c0b4802708ee424484a8675001e0074047832d20fa427402c843b009a2274450889f11822164472879103a651e43e982492ddd015e0298169004e11dc84890950cea00e4007801d2126258c714814b201a04bc822808f00ae41f444e88a1113e066c02c88b711ca11ac27e850d01ce03b484d880f2d66019c00d80df28f21c94399909710f60ff43e586191005052e02980270072052c0e792110f0606141ad41cf80a605a401384772122425433a800f003a424c82290a1113e23943ac857111ee4d5484d414b80a605a401384772122425433a801d21260bac84d81cf208a052c85041cf80a60bac84d8169004e11dc84890950cea003c00e9093011e41f402c843b0297227c47288f680a705a401384772122425433a8039001e0074849908d026a04ec822900d00ae035c44e88b708d613f495792df00a648440c381c080a74234029801d212604ec8068135208a035c0138169212a003c23b90910cea015c44e88b708d613f4957816502c600e496f9331113e2394460801b05fe0ac417a901109264aa402686a50296427433f86232bb1014e00e90930276403409a904501ae009c0b49095001e11dc848867500ae227445b846b09fa4abc0b180390036258c714805900a641f47da817700ea0cd49084057801e05a4233843b098212fc02c8fb5213241f41399234804f00740b4908f004e3d2c23e801d2126425402b86770ce641f484e81e908923d5a02bc169212a003c00e909308724a0c80688e302c222dc23584fd0a124cc4083909b208a0bac7aa4027a11e05a400e9093212a4cb48fb88e128f24a0c22287330ce6425c473909c801f009c00e81cf211a0954822808f20fa14fc1a2800f212219f43129098804f09548228169039e423429f802708ee424402b9314801f14fc847800f1e960d148488625045e42521a2c169003a10cc23e400f84aa411429f8027003a424c007900d0872425212ac169003a424c2a1909108ee214c29f89c0839f14fc0138169003a424c0e7909108ee189484a908f2132111409d86710a4a40347a5800f208a272c42941cf8a7e009c00e81cf2125015e00e90930a82150c02b909c82d30074849909502d24e2c847422f888a14920e7c54324ba411202bc32d2089007630e801c809b411c84c84bf09cd007602b801d211e1024026909108f23bc401290950ca2073c47091f7265a4a242388f4b092613f420484791de20954822855b0b21073e0269091212a007484786510812073c84e85590c4a411c84c86710895073e84a801d211e194420486732bb1015e204804d212211e422b404d803a423c21980db009a009c84a86750ca21024031841511c2237c8fb8721265a3d2c037801b00ae42d484c95a30a5e09240e7907c80af4cb47a589631c52000402b8059068a4a24822907d212e124c06e9629260a) (q (ReplayFast.packedGroup 6 0xf9a059c1c100060d6c4d38200815f065401280d10bce13bc0e0800306b6269c0328535001603f401c89fd0046225c1b88037280202cc62e8417142e102a01bc065006e0f7c0128725000600443e081c106b6269c85d82a10e2602bc13c87850f5e071c2a6884f11760c5444440c38c4e000c488401d87fe00740c280c3024e0ff4062805b0216058406480ec8187031402d8357026604f409b80c902c208bc20880c326c23e7a064c137027a033c062805b0272059409882b301923d0a09cc05b08220324799413386ae016c1f3835701da031400e805b030a058420880c324b63f8c09c8f9a826300741d2818525ca05aa076c0cf018a016c67380ed01922872067c0c50316007402d8185021a04c44c1813306ae0ffc076968721ed03160c5801d042a03540c280c502260b72062c185003a03141ff80cf25ca062c00e83a502d6179c2c840cf819e0d5c00e805b030a058492d81df026e0a22062c3ff0189033e0678185031600740e0812713060d4c67340cb83be4afc1f340c5819e031409b8ce6818b033c80280cb02c23cf200ec18b0382007415282670316085431a86ef07fe033c0628fdc84cf007413382a58b160182133c18b038208543778635030a099c84280b484cf0ff41ff80cf21fe04dc817401d87fe099c00e805b030a0d5c9e681fa852b01b405c401d87fe0072117c05b07fa042a00ec22f109a0a540b080cb019e00747b3429580b6033c00a4289818a033c7cc426787fe016c1fe82671dba058420880c3160e58e2133c3fd07fe04f4144816104cd0a2602d875301861b92133c05b027204f45258410845f016c11d819d02c208ba131c05b033a08be06280cf02723e62114c33b1dd1085e502801a842b1fd43f986bb0fd2055445f8629111615e20f3c07700de47e20eec6631215076e27b8d828387491ca4b8ac683433d142d2419b8b4a498c579416f85aa1b82004c00905e105161de8d1882830f0ca6a412b82563d0a078c781217a23fa070c1c30d11007e00181870006007c62b8bbd15da1fac04189cd077e35ca00fccc50312000e00f800300931fb40124003800614c201ec0b12909000e0248803007a007c0ca860f00060ecc18783451475012601e801f032a0b7c00185e70e260a84a1b88fd03320df41b8816b02ee4c1c4d4403d8006007c0ca8025007a500408c853113520bac38b403d89b6007c0ca8025134e1b9c052803d13661bc4a788531003e000c16695a3135100f6001801f032a0094373828b12ee14c437e8827003e000c4bb8759054e26f404b8595059a05dc1b940258d76135c314401f804a06141ab83ff003e187c0ea81dd0282083408c8a2b0035007e0708025003e0614117401f8a62009402482a5007a1aec00f871f0451012601287f9030a01240ed80e18af218a441393390dcd01261ff8024807b00f44138025030a20140f3845d051100f60128185100a020c1cd86b3007a20cc42f89e107fe1b9c903861f03aa239c13d4045810608546e8403d900a0cd40b740258af2065440080250dce18a426d80f9099e2584022895c804b136c0e088a5071a269c40086290bfe075415083d713ce273c378878504f250dc1be8177068d008e9ba80488007066c07880230e1203840e08003100600943ee826725fe1bfc131402583822294070819b00061aec40189a70046136c14b835d110a53c419886ff09be23642c8882b01de05144ae805b00c2342490281a08047066c30780e10d7607040788003007a085410b89a70d9a009437894f106620f6416286ff0b22192c0db82fd004607c48a48727228d008e17f8295228e4324788832b21d619f4011429585fe1c9c338914921963c4c195802321d9009601e821701c21aec0e080f103361b3400189a7042a009430782ff052a0aaca78833107b21bfc2c8864b036e452c88d9171219a0cac0f890ef129a3c52155c0e1007a085c0e080f10d9a132a14ad1c925c1085e0708003100500f607080031006066c3dd81c101e20f5c0a783b3007a26ec14a838900e2085a14ac0f1007a26ec001819b134e03840e082ab004a0adc191829529e21c74a2789d31352202a01ec003033603c44d380e1004a070401e83b305561eec1eb814f210a085c5aa8389021227a414a832315fe53c2191c7a106461bfcae142958bda053c2a989d30d4a1a9ca78833127ee0fea10bc6a90425066e00180e1100103c6001819480bf17ec1df91872755000e1ff8185100a07044a88003042e066c02f87590dfe03c446c405f81c20614083800300be25820cdc0e10d76070431a8185020e000c02f86ff0b22409c1478295104e1b9c30f85b080bf1aec3f4818500be265438f902d051e1b9a070c0e1033620140e08003042f1f0431a952a8337061406840e1949e03460ca819301a203843fe40d18fda064c3f681c101a21f9431a86ef0336252c3d089b7142e085c26d845311b1085e464889911ae2594077828b205d066e3f28961038222943ac8a5f11b1034639280110f8207043f6819b06b618d437783291d1203440e0872500221f043f688dc81a31c9400887c10c6a114c47887b111660ee46f180d1099e085c0d488f5096220fa229c94111491146b30890a889f14842ab43f5874e0fd2205ca591ec10fee3dd860f0b890dce20583fa866b0cd440241f3879607ca170c37306e2) (ReplayFast.packedGroup 6 0x61cb67952d13560aec3d380350c0a15bc210858d008a019420a403580d21d62012c003004607541d78187029a1eec1ee893f057a0094b67803501a6023403c920e811b000c30387bb129100d600186070f7625249344025800600940a683af127e0f7430387e70f76008c14c81d5040e2d549f989ab0b9249a2012c003029a0ebc49f86070046075407d952d27e649a2011c023003a0d6c01a802480f3000c30285e1029a48a42e24047933a15ba01ac03700690116a81907b2bd900d614c8023003a548400181ef002e0114502801d006a1d640118047075e081c0c3814d0c4a01e413b83dd011901e613a92590ef6024a022c003140a007401a8023008e01141d78207030e09ec13c92bf06f65b3c11e91cd03de186403c40938c820fe203cd2bf016a4214032922924fe053428f807908f90236320804880f31d64901866f172a1c94320934520de41a42928f3e806b000c0118047075e081c0c385e1029a181403c8035133a15bc9f9873d053208f48e6801711ce1714914827a80f30a6400183af2d9e061c95f8023008e081c13b83770e79011e00183af040e061c09382e502420a6430280d724b25b3c13d827706f62522022c00300460ebc0c385e1029a1ee44b8804700f2181414c803700720b9409085c501ae5b3c95f903f04f500e64b8807913d2019400189e9008a5b5423b843f0071011600186050f7217840224079800600741ad86410fce1fc40c38759053201a63d4812700d241cc8808b13052e0452034c1270e0229049a2829720b501263ac81270f520fe2023c023003a0d6c012403980061ee42f0860500720116366859d144100e600186050f7217840a686df09de0ae4a2b85c5010e123c0cc4025853207ea011c0250d7a0f540a6820711220ebc4f2953f140a16c414c8ce90072288400186bd140a16c4a9f897105321f9c3f887b9029a081c1ea8023088e4c041a183af079e07bc00180db0b960a1201cc003075e4e3418e8a21070e10b201bc61d000500ce3128278806319dc01884cc804b053410383d5075e279400e806d2a7e060446282650ff5008e0018605009500760c58002802307dc8ff81ac8007008c0228003002200dc16e926d0af1004600182dd004a1c940088629006601144bc94f9107620bc00e8805298e209a00ec629008a25e4a7c883b10d2011c01287250022000c01181c107c600741a988a50072268c1cc82d9055e3f6426780ef12ba23640cf83ee808f15e4022c0490045000e0118185100a25440b680690bb248c4418886b105a21b43e08003004a1fb4019839d03820d4c31482d90af2133c1578a5d1686257431a8759033e023201bc0330382008c1ff8047006e000c0c2880506a62544074882707fa011201bc03705b901a6012872500220bfc00180690185011e0198046806f00943928093002205b405c874d0292008c1ff87ed07fa1b9c545803700f2558414380a11f9d024e0e0802500460f343f683fd0dce2a2cab088411252038403c839505de15e203cc03304c101a60118215031d00ce01180330006063c01283cd07fe01a41ab8531012e08ec2be952d136a58240f1837d067a2ab49724069804600cc001818f042a0094530829480c30b0c2054033804600943f68032807307041a980230a7e260c09381d10f52320a019c531004a1c940088023038200cc4528399031e0d4c3d983ff2a5a26d40c0960901ca06a437381ff006e0b2c0a482dc806f03c44654033804607041a980250e4a00443d9818512a220141cb8d59028e17642bc82d9105a089c1e282af035221d40ff89b10a61008e0c989a7004a1c9400180110f8207041ad80790ffa03440ca85e700661b2c2ca80611e0201949bf9375004600e4af089fd06e214e401b94008067065401280d10bce1c9400180110f8207041ad80790ffa0f7c30787ad029e01a4a8081770066285c31994f12b721c2c92181970b8a12444de91d50d8100ce00183332472543c0498c310065024e19983df029e024c1538a25045a55aa049c1772bc254042f383df0c1e0714109956b2b32490c3a08167032e47ccaa9849080d3009406881950bce269c392800300221f040e080790ffa0f7c30787590f5a053ca0080a5012602c4037817f00ee01d437382bd24fe0e2427083af0516209c1ae89b311061bc442e94f111f6074c3c280691169024e01280030e4a00443e087fd0c1e024c31980b6812700940ca80d10bce1c9400180110f8207041ad80790ffa066404983af054e28940b587ab27f255aa049c0250e4a000c00887c100f21ff405b80338006543c91c872500221f04a6e80330dd901e64d381c100060d6c3d680250e4a00443e080d109de183404980af07be06542f380790f8a05fc0cc85a880f3053c277860d0bce17141ef817702b601cc03c82c30816285c2d481632b3102be001821c8127000c10e814f004a0344277860d00061eb40ca85e70b8a02bc0b381610b5a024c06c80e6812701cc1ef9401120e31740498a32815f269c0e0800306b602bc10081950166058c01280d101fa03dc05783df029e13bc30681c100060d6c3d685e70b8a213416d825d28b258943ce879707120fd43578a63273902ce057802501a213bc30681c100060d6c0ca85e702d60ebc059884d05b6516406292d303f24b0406d40c5804a07041ad89a70542))) (q (ReplayFast.packedGroup 6 0x2bdc251928686533a6457e8323969a546c596432181260d7a18eccc9076a32d218dc6010b6e254a01fc5c10b8616ec254969d007e251218bcf9902763f5218ac06300350c3e5c08bab135a2a3a183c0cb169d054623b802a8093054410286d50d920122182c1130289052e0fe814a804f1a0c01340d789de036c069801301ae04746b681ab0852158a17eca8f15de265c54f42a59412048a124c0a704920a948a042f186420e9a116c65304590bbe7fc850b1f4100c67b18f671eba00c47b741dda0f6077412041ed83da324201dc03b2d7a0262067c663019e053c2e2887b0dd10bae156802b03590b8e18b813b026a3e4a16fd2f3265210f216ed475077a555a165c09705950b6e88784c11fad0b6600180b485ab0d748d5896c859b01a4043848b0f290b2e03480870d9e5b72002c58508360012161c0cb01a60b0c624836b1102464c1658b2f2b0e029a165c2c301a6032c624836b11022cb4162d193121a029a161c0c919490af600a80cd02550a26144831a85770fbc05341e78a8a079a15ccab5198a29bca954139911635ca053c0c9195a036c69c80a715a217640698d3b077e204c5cf86a1187e06fc1538c7b15f2261a053c0db1a720324656839301a634ec0658b37014e31ec8c78bf30576347c09c82b88577032465680d31a76032c59b80db1a72463c5f98393014e31ec4a082b992f630fa0d7c4f5035d0ace04991f284fb291413e945306e20abe04e80fa81e30d240f4941b13cd02560788094855707f401c42a589863f82044cad7196635445d38d0301122fe2042c09f010a01343b64299854e2bf20caca7516f904060dd810103290a56320836485270d4455342859f463f9c09d8ffc84cf2d443008d3c83cb17642ea8ac8818308ec0608477019a031c0f240c1847611dc23980c105250996132826719263e12133c54108fd09967a38f8f0a863e2a095ca1302550986130947911c247dc132812f111a41a2132cf77265a44ca130d147025e41ba095c30702563b4a128c3bd182102ee2fd80bb139d08ce03484b4845f2cdc5848b4f05160f1a116c1b1247e112a0c1c0cf0305089e35386ec843b106c2594217998e41245914201a4ca5bcc1004215869a4d5a109ca811959080693284c7068507f6277969a83f32f445b98c7b1302325a0f3c74500fd077ea9e83d30241076e1a481f483af2a7c606890117f1074e59c814a83a3330c68994cf15d1071e1638bba83830c1463f41af810e07ac1d04199a3ee11c2017cfc91f3e3fec7fc802f093219dc349419798e232945638d031a2a28bc61b4195837607e20c9c2a70055063e67f8d391a661f34568418b869a55920c4cd1f173e2b444e18cac82a701a40a991ca830f13bc0a3402b83f600ac0fe400383ce000a0c2c1db000505fe226800282d709440014165adaa000a0adc2e30005052e6c18002828f143c001404b8096000a09ec14b000504e60d78002826f3d6c00141338826000a003c0070005024604880028263144c00141278842000a08acd750005042e2a380028213266400140fda336000a07dd6cf000503de8fc800281e3181400140ef8b12000a076c58f0005039e2c6800281c3176c00140db8fe2000a069c7eb000503463f38002819f182400140cb830e000a064c7f7000503163fa800281871fbc00140b38312000a057c61b0005028630c800281271784001408d8bbe000a034c5dd000501960018a7703b50126119872a808f12fc89040399b9e000a01acd730f1e3252012c7bf0f722452011c0030046178450281d5004a1fac0c080350c0a00e45d9863f0f7a011c02485890b3a0422024c003004607540c38025006a00e43f58bb3008e484427a81d7272a0a645028d8300920f3c084802b13310126001802303aa009401a80390fd62ecc3de863f0c0a06042f0859c808f000c3de863f0c0a06041d785e12d9e16744d54039800600d430280250302008c0ea8a05075e061c01c80452d9e26ac27b804703ae0a6410289911292536a023c003075e5b3c4d586050bc218fc3de859c808b000c3029211008d00e60018035004a1fc40118a05075e162402486ef2a7a26ac08496ce806b000c01280230532075400e83af030e00d44fc81e103c6190406540358006008c0128039030e0754093801d075e26ac022806506b600d2032c1d5024e075c0f195ed040a13e415d936901c5011600187f1008a01260eb8299040a29340f58742808b13e415d86b11de6038a01cc0030fd60cda01ad36902150096001802305320754502801d075e081c0c3814d0c820d6c0128045007216ec2de838904de2b8427b80348073000c0c3801d0532009401181d5140a01243d4822b007248942c4858d085e019406d40398006008c01281d5030e0074502829900922ecc3de87a90c0a18fc2f080390ada4844090952d0b3900e6012802303aa1ea400e829906b615a404987fb00720ab2024c00306b619041d78049024e484409086052d9e54b4034856b012602343fd409380562d640fe408d80061ee4a9686050bc20d04366859c80d3000c2c4858d00ca156c21580da8093000c01a86050ade15d42c6806517f9011600180250046075400e835b0c82075c14c83af040e061c2f0814d06ee0e0415e832f008a2d549f98217135617a422a842100ee480430b8048808b000c14c8a05075e) (q (ReplayFast.packedGroup 6 0x5724024c5bb006e0d7c024809706c9012605080af04160124009859d285a1aac3a14049875e26ac2f480fa807302845188ae0802b02841d782bb00c600dc05784b1079e004c27b8185070610fc11f942d009100460508021006e02bc15d839b035a0ab40158015075e00e403584b103ee0044195831f10722f8498983ad00920e8407d406b814200841d78039006e06b4156802b0192399c0da81e10cd60bb45f08327050215ba01cc0a1006e06b4156802b0192399c0578561011e07dca7382ed002e0c941788a76802b028401b81ad055a00ac01080cb0192399c05780150ac2023c0fb8017258205642e284a303f5005601b81ad055a00ac1a480db002a00e44f394912cfd00e606480710071005601b80c900d60054038d369047501ae06480d315e616940b68f44804302840648e67006e0aec069818d25fe020444780a7004206b4156802b06b6052c00883c1002e0ba417381b302b212a41868099017a13a42b080710e861bc40af8014807300dc06480d30b4a0052010c0a1057603240c680370102223c05392ff1cce02bc06d80d301c2008404f809b29ee0824039803907b6073c28b82310de217143208593172213bc1c581ab13ce065c6b9806b08da325a01cc0a1010200dc15d888f0042026c03980e108ee03240c680a725fe399c05780d3005a13bc08585c50b5e173c276402d81a610c4604845080430aec07084770192063401b8081111e029c97f80db01a6008420c84ab07821d0c37881d30b5e3cec0bc811b034e4cc401c869500e213a408782bf005a057c0ee81fd015a2d6c5fc8a9f13862f720fec037062d07762018fce805b1d0c37881ef02be003c0ee802d05b60aec392822d0cea19dc86d41dd806e40ac80d9031204e40a481286590431057e0eb80c901a616940268a830f6a17fc3ed80eb02bd038615d80c9031a020497f80af01a60e5c0708021026e129424587230e85038605082bb006e020444780c91cce02bc04f809b041201cc05185c509ea039c4fa80810192063405392ff01b60c6407784cf032d028e15d87bd01ce2642040c0a10192063497f80af0576028c0318081050203841b28383238619041ad806081c3028415d80c9031a028c0318081050200dc06d84770ad615b408d8695039a07748e1810301c1028e97f8037019206b4156802b06b6028c0ac81f7011e0b84008415985d20b9c07e907a829700dc1ed82e1120e023c9c740a381420aec01b82ad0736032473380d328be0a54002841b02ea021c3a1817f08c257da040c0a10192063497f8e67006e02bc06d82bb00c602040ac821b08ee1064119873b0942048cb21824d25a607f4124835b03de0a1c051814a850f5974b29807b120d07f605082bb00c603240c692ff1cce02bc1a4864103b6005c2e28a3103fa0c5417b93fe849b0aec03180c9031a4bfc01b88ab05561a4418a81e903c64ffc12491550c8108ce01b80d30e8608cc2d793788437056414a82bb01a603240c692ff01020f0403180a7006e0e5c25980f70e46485435985bb091a241c0d3801b06ee038c072818321ba093413b8135043509de06480d3156a02b417e421b81b623ac0dc84850423020c5de41b981b603240698b7f267233220c1c0db153e23ac606415981020aec064818d014e4bfc01b80db01a606e43a1947f125a48543d388ab062a060c03d85bb044e123c1f8830b0cc619940ac41d781b60324b4a839d069a2ada0acc7430d66033c01b80d303ae0a1c99c81590061075e06d81d6830702840648e67006e02bc15d837d06f20dc41c2821103060fd404385610cc611f20dcc0a10576018c97f80c91cce00dc05780d30b5e22ac18a81b900f60df41b8821106f20e141fa872309de18b42188396837300dc15d80d3091e4de421f872281030aec03180c9031a4bfc01b80db07b60b84483820d28a6134c21b82770dd617040f481e300c2491c0ca83b308d204ec0dc80810c8106e678f821b1e39020615d80c900c6029c73380c709823cbc0dc80a3010211dc08443b39e4e031c7b543a78f7225ba1d2d4b92c0606cc1e743a1a0221cdc927435983b606cc32042e18142276a0fdc1fb05c20b9c1ac8e36859f111465942a587fe0a841538b2315fa2c244778b4c803f0a9c141801f006904de05081370d660a9214ac48b0d8e08ca0f8d533059d03c60f880f083570d6c14a410f8b7a043a070c0e103550c2e070852281cf039c565412987aa04a20b6c16d14a10c0e2de830285470a84185406980d21e52013c059004d019600980648127024c151439b81ce168a1cbc0e7288100f61ed803c841f03b41074395937a0aea1c4c0ed12d10e1e0538d32830f1d3c22740ef81de061a0b2c0ef02c90d9636d84b286bf0384299410f8b7e043a169c35105a50c0e2d5830286af1a1ca174353a672029a094c1d5075632dc1aa82b1025252ec53b432386462c8a1a3c35118ad0d164a089bf16750d066b98d53037e527c62c433d9aa61a6457742e39f623ff40978fa2825b0b8c19e8f9f025a3f8a19ec2e31f5d088e7988f2b026a3cca033d193110220ec1118066838f071c699433ba4ce045437740cf899e2e4a046c08d0f7213bc067810883e707cc1e58bd4833351e4328938111c200040cc40319ed200c400743378a66024427987ce866b1d0401541af8b7606ba197c093029a) (ReplayFast.packedGroup 6 0xfd40ad86ef07a607ac20d866d037a0ab40f78a770401009e05085c10b76001c0108037057611f49bc856d004e04a42d892c125e1009e05085c1000e00543868c2f0042032c01b80af01a600042ce809480030aec003802102b612f40c085bb090e005439d86f1014e032c01b80db0192034c013825500720ab423e84b300b6018c18a843326d2010c22080e3021a15a400081db2cb61d6c0178045009216642ff8267163a2a245924049808a2cec06480d30992228c40b882b027e050c283850106c62d3c4f38b22808b18042cd402f83ea00dc15680a701b6032406980ab00a62d3cb3f80f08003008406580070576056c02180c9002a1cec2599369006e0ab4249870d185e07bc39c875b008a000405380c90156304c0294001806e00047f78fcb20020bbc0e04001806e0aec392947911c2237c8fb872100023fb409d8f9c800300dc15d87250ca200bc09d846f1f2e3e9400092ba808b00dc39280451fbe3f8c7f28f9b10a23faa022c0a701b6032406980530156031c59d8b4f00a22d32021c0db01920d6c32086ef001243fc8728fe922a208d489c403981920aec9f6841d08360c840e29520804f0aec0ad84bd0b82036c064827104d6109c1ad86410dde009c9f68060804f09ac138873b006e0aec15684b303c60c540b3866d2a2a07aa00ac007004200dc0648743286e09ec01382ad03d200e42818015097a0c843208060802b028435385c1019602bc00a859d013500e6003827b057600dc0108743004e0ab40f181e900c611f4a1b8c2f0196032473380af01b61c9409b803926d2059c077827d06ee0dec17985650c821bbc004903522b245348a88851227100e605082bb006e009c1568063286e30bc06580db01a610dc02b8315064224b427b87a7008a0aca013c0a1185e032473380af0cc616140ba80150b8a13bc27a84312a060a8c021836d01f5005606d8503044e00461d48022800f029c01080cb006e03243928011000e00542db80711faa3f5c7e886710a4a10e478f93691f31005605082bb006e001c156806308fa004437887430042032c0648e67015e0ebc7db86c901ce0054051859d0ad204844d583cf039a077c4f280fb035206cc3ad83b701ca0324069873505a62c443978bc6800f0aec00886f10e8600840658037015e036c33180070b6e009c024843f158601640388fb700d600e2038c0d301921cd457985a5217a0b1c5ad40498142004437882bb0e86198c01080cb0b6e009c00380c91cce02bc06d8175009201ac23b85c509de540c11d406b8cc6140ca168227041218da024c0a100221bc43a186630042032c2db80270192399c0ba800701a604cc48580fd00920594085939500e24bc2013c2bb0b0a173c21f8de0800f028415d80110de21d0c3318021019603247338037015e4da40218163000e009c02484310942048c21f839b010215c43c285b70192034c0cd8059897e3f4a024c0a10cc6032473380af01b60aec20c84ef1889009e05087430cc602bc7db823d02d210c2003c0110de21d0c010800700e201aa003c0a1002e010c06580c91cce0aec069893d2c5e001c173907b02ea1cd421f839b0492078c34887a3069e07e2008c021019614fc06482bb01a60044024805903de078c03d8477258200fc19094ed011e41ec0bf87350e7609247fa8fcd069e009a01fc0a1002e032473380af007e28c42e289a909de41ea047c0cb0b6d01ee008805903de012415d80630042032c2db82bb072e008406580c900f64da4047407b81a602b4391862f0d561ab40e2807b0641023e05082bb006e11f41cb80c91cce02bc0698285025a1c8c2b0946480b3028402482bb0022018c01080cb006e02bc0648059087e11dc04780bd26d2027403980bf0b6e37a42b082e2817f028405e804900420aec02c843f0192032c9b48e67015e034c39194650ac216dc05f81a115e502fe01b8fab1faa04bc7cc40bd8142008400882bb00b210fc06580af01a602f439187bf0d561ab4518807b062902f62db80ad9e5203347ed409b806e034c090822b2875023e05082bb00c603247338037015e034c09b848d09161c8c3a181a30a060b44190899280b3028402482bb0022018c010853f006e1c9423e80810ada05942b881850b7613d401689a900d219bc342868d2656023c6ef80590876227c47284c11ffe194c225408f9fea444c05f8f888103028415d803708fa018c0648e67015e020420c841b011e047453b92f105a226a40bf82cd0e763072047c0a10576018c065803701b60324069812105ca23a4009856b03ea0964184835a81030aec01b847d00c6032c064802d02164bc4ab5812124220d6cb4e81148093028415d801100c6008406580c91cce02bc06983af002a012425883cf01be037408e838307c208fc1fa873b0146173c23b8ea480930284008801500420ebc15d8063019603247338037015e036c0698725002e06cc0f181b70072121c2dd807108fa012421986ef2c62562427e8395028e57dc1fa9211076e0bfc0408b011fe23f347ff81991ff902062ff88d3124e205c2db84c880e3028405780210576018c00b80390b7606cc0f78015075e0324733803708ee4de4199807120f60fd406b833880e3028401080c91cce025c556887b0465005605082bb00c6008401b80af01b6005400b81b3036e00e42dd943b25da)))) (q (q (ReplayFast.packedGroup 6 0x331a010c0a70192498c0108c131645006601b80c901a6032c058810507820094ad68027124620bc00c81951506529c0264025806e032406985a50031003e15d87430d66018c42680a7014a00dc06480d306920d6c0f782bf004a02e40658105004e1694007876c804f075c06485ff139e0c040c181b911d609da012c1ef01920d6c1a4805b014e00f479a83b72cba039400ac0150043036c06480d3169e2c8c2ff967f139d005606990fd24c6044464b400f85761c940078029045a011c88740058142004c00080070012036442680c91cce00dc15d80d3073606b4156802b28be001420d835b02ea0b343a1817f02f657dc15a82751cbe006c9b880e280270024000800701b20a5442680370192034c7db83650e96074c6eb82ed032500260038001109a029c064803701b60aec0098009016e568c05c890f166a01bc03a80cb005a0124082843f004200548e1835906b606940cb4021819200dc923876d099e07ca004c0a10002004c003884d014e14fc01b80af01920aec06980090e761c44386827303a600e4024822b055a15bc03184e90b7a13dc308818d257e13ac01781bb04fe07bc0104009800e000442680c91cce00dc15d8743008a10fc00482ad066a0124331950306b609a4137858526e20af2004c0a10576011421f87430002004c003884d014e14fc01b80db0192034c0318477002a4b6449693190f4e15bc27484f704ba06340048f3506da03ec4ce82bf004207bc0138025006e4384896803122165154891402781b61d0c98c80c9004a00dc15d87250062003c014865d03622114423890311c251e48909063224a445c86f867d06220fda010c04f00820084013874520b601fc86c400981420aec0318001006e001c426856f09ee097427492d9014e07a40f18009133a0afc02780430043008487f404f81b6034c3b980c9032a0b3c19181490c020f4416388430b4e3292021c0370082009c3a2800f21e6196c87b40278192009626783e4804303347bf40098192063401b80db05761c9408a86410012098481a40158142032473380af040a028cb0840138ea2090c3a14007804a0004003800d016e002c037801503b2010c0099235017200b4065802709ea157c0109247040a2f2412081e10edd00860038001016e002c012800d00de00540ec8043005a009c2af80130172032c0829235006e04ac0f484970042088a013c0a10002001c05b8013004a002c05c80cb020a48d4006806f002a076402180c91cce00dc05785c50ade0e041ba8017147e0cac1798021248e088a012c0a10002001c00680b7001601bc00a81d90086032473380af09de009c2e280a3021220440128742808702840648e67006e02bc1688068802b000400380b90002001c05b807500de004c005800d0192399c01b80af01b6032c0bb817d196e040c00a85bd09de13d43778043004200b42b283431a82012415681ef047a02149238be31e723cac79981e71e6d01265a082ba805b00dc15d847d005a06b2022c037057611f422881ac80870aec0bf80690e761472010c0a7099e2a8a00ac0a10196000400380b70026002c0be8177196e040c037800d0192399c01b80af01b60aec2e2856d0ade1ef40e48a3f087e04f40349247010a36f46d3850d1b91003603b80b6800f00040ea801500ee0034003801a801b028400a85c10b76121c0ea83d50002029401b80db01920aec069800d00ca276408e82b7086610fc072856f196e52ac053922905f61e143cd83490196124c0d1848b010e041c3a1821d09fa1bc4136807d16aa0e2c0108045080a055c18e8c5b106212144358042808b034c577404386ce067a010c5ff0c861f5a00ac0a103aa0f540008037015e0aec00a8013001a0194518843f070a005c05380b504f251cc0fb80cb0e7604dc05196290041005605081d507aa00040648e67006e02bc15d800700360974037820d014e063413c86f10e761c4401c84eb02fe0054156847d005e005c0f785c50aca1584a12402f8142032473380af01b619b40fa833b09de1714010c04f019d0056000806f02fe029c052802720f607d41aa84cf019206340538b930586014414f4007806e0aec0058063144e0ab2000c0a10192399c01b80af0576001c000801507aa0754773837d070a08342e28a3106062b0c00d4015800e30bc00a80010de200840658037015e032415d8043055a04dc031804502422b8400d843726d200dc15680a7009207bc0f4802f099e2e4c59680518192034c7a282c7194d012601b812d018e0062022c0a1057600dc02182ad00c602bc0008007185e04dc06980150e7600e411580210196004c27b8a310ade0dd44c89211055d010e0038c2f002a1cec00080390576106c0508007185e005439d80010072199c15d8423004e034c1158021006e032483d8043002613dc184856b06b60542021c007185e000400a873b00720aec2118021019600dc06480d3012a048400d8477086e4da4131819d045204bc14440398142032473380af035e1f7a013c0a10192399c05782bb083e13bc3ef4001814200e401080cb000e005438685c1015e00042ce873b09d6009c2198487014e1bc406480d300861804055893307a1010e06d80c906462bf201cc0a10b8216ec00380150e1a1cec01080c91cce00dc05780db0576034c09483d503aa3b9c12a837d041a) (q (ReplayFast.packedGroup 6 0x1d0c54f82a7000e2a3c4778ac6802b000c0058393077e0fa44419199105e00043ac85fb139e1e1c3c5893b0e4a2a9c4e389050d3e07c2006c0c90026000c005800f077e0d4414986410bb2029c40980f916ce00345e340138006002c1c980010eb2003c06480cb00260d443208b11231e044c5e39583054213ea009c0cb0006002c1c980010eb2003c1df82bb1d3224ec1f48b110de2220c1a2919900262cb40ad8afa8027002c00180db054a503c403400f8006002c1c980010eb2034c0098e99060e003a009c00301a630ea007c00f001600dc15d80d315de3164a4f84051aa5003e005800301b6034c0f28019002a003c68b8aef2a362d4c5df83b90025006600580d300060eec00c86a115dd006600180d31872251c554401581a6303a009c06d192d003e005800301b6034c61c8aa9141a0b041dc806d183d002e06d80d31ae6003c00180010eb2036c06985fb077e315c1a389bf06d60e345a68883139e4d5c065882f003e1bc4576800b1f6e0844323400f81b6034c6b9800300260e44000875901b6034c2fd800f14fa00d44e7400f80060efc00980010eb217ec0648155031a003c1c880db06aa0f5c00a8bbd215e0a44409888100be174c48f87851aa21f6c928800725721bc40ec86dc802b0284158835500020a9c8b289ed1f6e1b6c2be818727ba26440a984348027004c00180010eb2036c57680cb169a0b1408b8881192a06441aa8bbd054e27b407a83a48027036c0698d72801f000c06d80d30722002c416882f123e220cade8a6d1ae6000c000875901b617ec1df87d9181a321464a400b8006036cac58d148007002c153800300021d6406d80c901a6331c66283c9001e32942ea8013156a032c10b8b23107602a408b91991e8a318437887430d661f243e183990eb6309c1aa8956802700043ac85fb073e524c1f9882d0d66247c9e08742801f000c06482bb01a6331c1e480010eb217ec06d8cc500160a9c01b8fb70de21f6c4918929105e210410b80cb156a17bc20283008017000c06480d316fa0d4c663400381922f74001800a801b028410382a1000200dc06d80c90576034c1ea81d500da5704019818108fa063420c81070249002e1508001006e036c06482bb16fa081c0058c6107aa075403695c100660604613847d156a03a420c82b8801703240698cc700021d647338117135e2c8c613800587b608c2001c0a70192000c5ee80cb00021d642fc803701b6032415d80d305422ad46638cc505ae531c5e58bfb0d6620b46528743123e101437891b314de1f5c6428c60800703240058b2305420324000875901a602ac66381171e8a318437883d503aa3cd2000c0030192034c0008005198d000600180010542002e0648bdc800b000c00082a701920d4c5be4003814e000400182a1054e036c0698c0d177a26046b9400380020a8414180d30726000c58583eb1102464c05380d305422c2c2db94f905420a0c0698299169e093c5844003800a000c1a4839300020a8415382830192034c065800b014e002400692ff078219041f594211102220c3ad891f105e2174007807d0076525c17c8a8f0ed22a7a007c2bb01a6032400082a1001a4bfc1e080a701961d0401b84b302fe1074220801b120e22ac1b6878524f656b4577400d80021d0415080128017032c00280030692000415082a7006e036c06480d3013e0d3c0449247001a4bfc08f83d7014a02dc5d8800b014e041417e80eb04450036153924705420a0c06480d3001d0016001800105420a9c14180c901a600140658007069e491c006800f878231c425c8ab0801b028400082a70196001c04f84ef054203247338037015e4bfc08f800d046e36f409a8da8800b000c1a4839300020a84153828301b60324069818d1616003c1f58883069e0d448cc81f90e9203fca7682b1075603bc01f82f2800700040028002801f00043a082bb071220d2001c0a705060a8418d8002800b000405387410542032c0028007001e4bfc009d35302fe02da002c0cb00020014053828306ba221c41082a1054e027c009800f25fe0294ad1890f020a491c01b928b0255004e00080a705060d7444182a1054e034c098816b151e296c54b400580020a0c1ae8883105e0a9c0868005019605dc97f80a7001e05ac00381c2801f034c06482a107820cf4141835d110646641c980090f8e20bc440891f05420a9c39285ff042a022c91b86790df61d1454f81f10cae25fa004c2a1054e034c2ec85d1151e2a644c08ada800f1d041538037057653f4aa9848d111e0262002c00105060d7444091930542034c58580a7134a000e069822e80030004003884d01420014065800309de001c00082bb02ca261431d8078800b028400184ef000e00040648e670576034c0c6817702ca261421f863b272a1e9c11b830d0c7e56c2001c007000200dc05782bb109a002406c8013000a003c21f8477026e000c25982d928760c5435981a301961d54a0980e501b6006400a8a7d11d630ca00ac0150033036c0648ab511d6331200ac0db01a600545768d51157235ca00ac8eb151e2b5c14882d4801f028415d800500c6016c0098001000e002406c884d014e029401b80db0192034c0e981850aba15c43a1801b0cde590c34687850d6601d4007870303ea00640c68093022a0edc072802101a6032400a8c97069e) (ReplayFast.packedGroup 6 0x1e14937400b80260054301888b028a2e7a002c01507c6005c009801b002a0f8c027875900260ef40288d39000a2e7c4e48257021a044468f80430f42049a002c01500260a5c0288d3907260f8c0278759009a0ebc029800b00860a3400285b68017005400982972cce220443087590f761f4c02682ff0f420cc400586f1006a16dc5f9803d0172096c16582dd00aa102416f86871fed014e3dd814d07c60d241a88213187e1e84198812911e600d401e817280a3135c009404f809e17f400a83bd009a004c14b96ad060a464c44083eb06c20e4c69c8bbd000a46ec606404f8036004a026c04f009a005400980511a2a29e467f4051802603446238d16809f2cb4026c4df0025012e0688b4e800300040464049800207b2023c00103a10116000818e8087000422440418002290201fc001053900f6000937a807700040b740398002091201ac00122e900ce0008d7080630004648402f8002302a016c0011add00ae0008a68805300046a540278002330a012c00118a1008e0008bba80430004574401d8002344a00bc0010ff5004e000801507c62d2c1c381c7002635c485e8c0b047227aa009c001002a2d2c1c39587232622040e3801715d20e4400980d11add005e00087bb07c608e464880d1001635bca748c0a802b000400a8021169600745748387004635c400b80c51add008e0618021831a00760008015003a330a00ac015003a007e26b8cac802b063400a801b89ae2cda00ac0c30036005444580ab0c022bbc01080c5003d008600080b902de303c38f828f2115007e0508d730f9a345c1d182070536103441d92d702e2050406a810d192e55c452485b106820adc1bf83810095005600d80c315a234ecafc8bf3018a400c00a401b8036031400c401b8186222c5778bbf2986031400a40199a722b44a618b9e8017053400540178002243485e883b181620bc80194c71775005669c81391699004e0008ae91696561c0e383bd232626e40334011800225540368c90801f0e4410189ee801b00046a582a915d2330cad28c0a801721f4011400980022a4a003c95500ba220c2fd81310eb1001604b8010800703b42024001800600043ac80d3001a001400380cb0016004c004829104a21a745a7400b800e032c002800300160e4c000875901a60d2474c8b4e800f001c00780030522002600280d3177d001e15d80d3000200543d48019001e002400380050016000c3ac80370192447418985d9080a005c1a48657061d005e06980150032001c0028003006e328487b4015801e03240c68007000a003400580d306aa0ac400b8aef0bb2005200cc00f0012001400580010eb200dc15d80d30af6354c2028aee802f0aec00d806300020754221820d13bd003e00681b3000e0014005800301a62bbc0df8e6f130e325a004c0050016000c069824a800f001400580d3054e0a84007800703ca0052003c00f05420a9c002800b0006001c0538009002b000c0699678801f0a8414180050006002c1c980010eb2034c0658b0b07d622048c9949b169d0016001800b072600043ac85fb077e0014065800f05060a84ab288812326247ca4d8afb0fb5003e0068005001e004c000803701b60aec00d80190592007c23e8015091a0d5c90140158142005400f8001000a032c007801b00324b9400680ff02c203d400983ab0006002c1c987590192399c05780db01ee24d419482f5069e005c0f185c527ee0d0c0104015803e003415d800f0036001400c80ff000200dc06d8014803f028400080050196003c00d801925ca003415d82c901fe058407a83ab0192399c05780db08ee009442d801e804b00043ac8037057601dc060401f814200043ac80c91cce00dc057893505ea005c2e293f706e60334132401b806e0baa00cc00d000a003c00c8429075603ec00980cb0006002c1c980010eb2036c15d8315135201cc194834f0036007c9b9802196e6546c638401f814203247338001006e036c15d852d08fa0d5ca7f401b814210a40648e67015e171400089352cbe103a00cc0a1075603ec0098001006e036c15d969d041e229c1978015ac8653fa009c2bb054e06cca3e80630e8e0f3a007c00501960034001800b072600043ac834906aa3a6405d400580060efc006800b000a003c378801500260a9c3a186b30d6a0d241964015801600142ec8003077e204a009c00b0bb2000c1c980010eb217ec00680370576266c02e8b73002652b40ae8ba7080a0fb2009c003077e00043ac85fb001620b4417891f11061f64a7487851931003e00580050bb2000c1c980010eb20efc2fd800d006e0aec3ed8923123e20bc8cc8975295a17bc0ae91a7216603943ad86b3299a491c2028ba6800b03240c6800300160e4c0008759077e17ec0068e67000a1f6c49d892b069e206c55894e9215e0f5c54f8231151d001637880050d66536c54f8705014d0016064818d00060efc0058e670026003c563951b0baa2a3c424828b000a2a7a009c00b00061d0c00c828308022b5a007c0c9031a000c1df800b072600043ac80370576034c36d8a8f0522017c4248785062617441aa83d715ae494420c92b92c8e11f2006c00300160e4c0008759006e02bc15d800f077e004c006893b07d21bc44419199002a1bcc52f8ad700321acc94a88070eb62b1c20c833705590066005800329b6))) (q (ReplayFast.packedGroup 4 0x32c059800b09ae000c01983bf002200b43dc8001001a00740238a0d050600241a48049067e00fa000c033002200b41df80050722032c05980390046062c04188131102220c32485d3123e217401280292b5a3b643ba86b30002089402081ff074d003626b800b000600cc008802d0bfe0efc002839101661b8c8e483b10eb6003401f802526ae03a432382d3007601f40d48966801b1ee400280cb0166053c2038029001a1a6443e8048802317fc1df802b0bb21bcc02e8813004a00c40df80228007135c005839101a200b4009801b110629b400a802f004a00444a0802900060fba00dc4d700160344016882f2b1652b400e8029002f00dc1a5401592aa06fc018401381a200b42ec80050722032c05980390046519ca8d8083298e0b5c5fd86571026207c012801d105a20cc359875b069201241b4802f1162217ca69870f044216e412381d50eb206a43c28253021a046412f95110201002e00280cb09ae0082002c01507c606340268013002a00140058b3700960a5c8c4881916d60d844938afd10c625c46a18b08801700140688005009a004c00b801b2bf2222c005897117e5006e00d8012802f004c00b801b89ae34ea00bc10d000a013400a8013052e57e4301888b17e625c40e58b9f18f60e3c10f9197069202949ab89cf0de2) (q (ReplayFast.packedGroup 3 0xa5c1c88003000e00645cf80830c9230fc2128d3b077e55940c488830eea20bc1b7846301ca1064048400780060014065800115a20e441c3829700120fac441882f2212347c0058d3b000e34e41d891c9080e1d6c61f80e90c8e0b4c007807d035227ec5f940078002002c69d800501962b441c38297072200241f58883105e442468f8a390de6001c61f81bf18f5002e000800501962b441c38297072200241f58883105e442468f800301a2005c69c400980020e1c14b800501962b440a783bf07760ee469d8bf318f61eec068887d1a72588c61f4003800a00040658ad1070e33fc02280f3077e034469d4001800a) (ReplayFast.packedGroup 0 0x140598001003e009a000c005019602cc000838715a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40546 : (runProg 6 (evenMask 217) (s40546,get4 s40546 0) p40546).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h40 h60 h64 h67 h72 h76 h80 h84 h103 h116 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s40546 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 (R Z3315 u124 124) 128),(R Z7161 u116 116),(R u1 Z3 1)⟩,⟨(R u29 Z1044 29),Z4546,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5576,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2397 45),(R Z6212 u116 116),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z255,Z3614,Z7491,Z255⟩,⟨Z1200,Z5067,Z1200,Z1200⟩,⟨(R Z1868 u116 116),Z5693,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u49 Z2590 49),Z6508,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z505,Z3849,Z7641,Z505⟩,⟨Z1362,Z5224,Z1362,Z1362⟩,⟨Z2140,Z5797,Z2140,Z2140⟩,⟨Z2804,Z6832,Z2804,Z2804⟩⟩,⟨⟨(R u80 Z760 80),Z4314,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u93 Z1495 93),Z5463,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u12 Z2255 12),Z5960,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2997,Z6990,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3395,Z7224,(R u1 Z37 1)⟩,⟨Z1116,Z4607,Z1116,Z1116⟩,⟨Z1753,Z5601,Z1753,Z1753⟩,⟨(R u49 Z2491 49),Z6284,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z298,Z3651,Z7513,Z298⟩,⟨(R u84 Z1234 84),Z5116,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1956,(R Z5717 u103 103),Z1956,Z1956⟩,⟨(R u49 Z2694 49),Z6582,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z559 u67 67) u76 76),Z3881,(R Z7674 u116 116),(R (R Z559 u67 67) u76 76)⟩,⟨Z1389,(R Z5260 u103 103),Z1389,Z1389⟩,⟨Z2172,(R Z5821 u103 103),Z2172,Z2172⟩,⟨(R Z2838 u103 103),Z6890,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4362,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1527 93),(R Z5486 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2302 45),Z6024,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3044,(R Z7047 u116 116),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3465,Z7290,(R u65 Z69 65)⟩,⟨Z1144,(R Z4642 u103 103),Z1144,Z1144⟩,⟨(R Z1812 u103 103),Z5633,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2516 113),Z6396,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u40 (R u8 Z357 8) 40),Z3739,Z7534,(R u40 (R u8 Z357 8) 40)⟩,⟨Z1316,Z5158,Z1316,Z1316⟩,⟨(R u40 Z1984 40),Z5746,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2755,Z6680,Z2755,Z2755⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4159 u103 103),Z7701,(R (R u12 Z588 12) u16 16)⟩,⟨Z1409,(R (R Z5300 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2197,Z5842,Z2197,Z2197⟩,⟨(R u128 Z2881 128),Z6923,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨Z927,Z4442,Z927,Z927⟩,⟨(R u29 Z1564 29),Z5508,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2325 109),(R Z6080 u116 116),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3158,Z7090,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3536,Z7336,(R u12 (R u8 Z159 8) 12)⟩,⟨Z1177,Z4702,Z1177,Z1177⟩,⟨(R u40 Z1829 40),(R (R Z5660 u60 60) u124 124),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2553 113),Z6452,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3794,Z7575,(R u65 Z452 65)⟩,⟨Z1344,Z5182,Z1344,Z1344⟩,⟨(R u40 (R u8 Z2048 8) 40),(R (R Z5771 u60 60) u124 124),(R u40 (R u8 Z2048 8) 40),(R u40 (R u8 Z2048 8) 40)⟩,⟨Z2779,Z6752,Z2779,Z2779⟩⟩,⟨⟨(R u80 Z708 80),Z4214,(R Z7748 u116 116),(R u80 Z708 80)⟩,⟨(R u29 Z1470 29),Z5434,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2230,(R (R Z5861 u60 60) u124 124),Z2230,Z2230⟩,⟨Z2956,Z6971,Z2956,Z2956⟩⟩,⟨⟨(R u84 Z1017 84),(R (R Z4503 u60 60) u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1604,(R Z5543 u103 103),Z1604,Z1604⟩,⟨(R u109 Z2359 109),Z6136,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3254,Z7119,Z3254,Z3254⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3320,Z7181,(R u1 Z18 1)⟩,⟨(R u93 Z1076 93),(R Z4558 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5580,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2412 109),Z6228,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z267,Z3618,Z7496,Z267⟩,⟨Z1205,Z5095,Z1205,Z1205⟩,⟨(R u45 Z1873 45),Z5698,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2614 113),Z6521,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z509 u76 76),Z3857,Z7648,(R Z509 u76 76)⟩,⟨Z1374,(R (R Z5232 u60 60) u124 124),Z1374,Z1374⟩,⟨Z2150,Z5806,Z2150,Z2150⟩,⟨Z2810,Z6841,Z2810,Z2810⟩⟩,⟨⟨(R u80 Z813 80),Z4327,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1499 93),(R (R Z5470 u60 60) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2269,Z5980,Z2269,Z2269⟩,⟨Z3012,Z7005,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3433,(R Z7232 u116 116),(R u1 Z41 1)⟩,⟨Z1124,Z4614,Z1124,Z1124⟩,⟨Z1759,Z5611,Z1759,Z1759⟩,⟨(R u49 Z2502 49),Z6354,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3707,Z7518,(R u8 Z308 8)⟩,⟨Z1242,Z5126,Z1242,Z1242⟩,⟨Z1968,(R Z5725 u103 103),Z1968,Z1968⟩,⟨(R u113 Z2714 113),Z6596,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z564 u67 67),Z3885,Z7679,(R Z564 u67 67)⟩,⟨Z1394,(R (R Z5274 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2177,(R Z5827 u103 103),Z2177,Z2177⟩,⟨(R u40 Z2843 40),Z6897,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨Z883,(R Z4390 u103 103),Z883,Z883⟩,⟨(R u93 Z1531 93),Z5492,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2313 109),Z6040,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3048 u124 124),Z7055,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3493,Z7310,(R u1 Z90 1)⟩,⟨Z1148,(R (R Z4662 u60 60) u124 124),Z1148,Z1148⟩,⟨(R (R Z1817 u67 67) u103 103),Z5642,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u113 Z2521 113),Z6412,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u8 Z365 8),Z3759,(R Z7546 u116 116),(R u8 Z365 8)⟩,⟨Z1327,Z5164,Z1327,Z1327⟩,⟨Z2003,Z5752,Z2003,Z2003⟩,⟨Z2764,Z6713,Z2764,Z2764⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4174,Z7713,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1413,Z5306,Z1413,Z1413⟩,⟨Z2209,Z5846,Z2209,Z2209⟩,⟨(R u49 Z2908 49),Z6946,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z953,(R (R Z4458 u60 60) u124 124),Z953,Z953⟩,⟨(R u29 Z1568 29),Z5521,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2330 45),Z6092,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3182 u64 64),Z7100,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3564,Z7343,(R u1 Z195 1)⟩,⟨Z1186,(R (R Z4709 u60 60) u124 124),Z1186,Z1186⟩,⟨Z1833,(R (R Z5669 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u113 Z2557 113),Z6460,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u12 Z471 12),Z3810,Z7598,(R u12 Z471 12)⟩,⟨Z1348,(R (R Z5187 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2083,Z5779,Z2083,Z2083⟩,⟨Z2783,Z6767,Z2783,Z2783⟩⟩,⟨⟨(R u80 Z712 80),Z4227,Z7780,(R u80 Z712 80)⟩,⟨(R u29 Z1474 29),Z5441,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2235,(R (R Z5866 u60 60) u124 124),Z2235,Z2235⟩,⟨(R Z2970 u60 60),(R Z6976 u116 116),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u84 Z1023 84),Z4515,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5553,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2363 109),Z6154,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u128 Z3294 128),Z7125,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3328,Z7205,(R u65 Z23 65)⟩,⟨(R u93 Z1088 93),(R (R Z4578 u60 60) u124 124),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1712,Z5587,Z1712,Z1712⟩,⟨(R Z2433 u103 103),Z6248,(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨Z290,Z3633,Z7503,Z290⟩,⟨(R u8 Z1215 8),Z5100,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R Z1920 u103 103),(R (R Z5702 u60 60) u124 124),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2626 u116 116),Z6544,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨(R u12 Z518 12),Z3873,Z7655,(R u12 Z518 12)⟩,⟨Z1380,(R (R Z5244 u60 60) u124 124),Z1380,Z1380⟩,⟨Z2156,Z5810,Z2156,Z2156⟩,⟨Z2820,(R Z6863 u116 116),Z2820,Z2820⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4342,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1503 29),Z5477,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2291 u76 76) u124 124),Z5992,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R Z3022 u60 60),Z7029,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3454,Z7236,(R u1 Z45 1)⟩,⟨Z1133,(R Z4627 u103 103),Z1133,Z1133⟩,⟨Z1763,Z5618,Z1763,Z1763⟩,⟨(R u113 Z2508 113),Z6366,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z340,Z3716,Z7524,Z340⟩,⟨(R u93 Z1281 93),(R (R Z5135 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z1972 u104 104),Z5733,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2731,Z6644,Z2731,Z2731⟩⟩,⟨⟨(R u12 Z573 12),Z4122,Z7685,(R u12 Z573 12)⟩,⟨Z1401,(R Z5286 u103 103),Z1401,Z1401⟩,⟨Z2182,(R Z5831 u103 103),Z2182,Z2182⟩,⟨(R u40 Z2850 40),Z6906,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4410 u60 60) u124 124),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1535 93),Z5498,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2317 109),Z6056,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3105,Z7064,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3500,Z7316,(R u1 Z100 1)⟩,⟨Z1158,Z4678,Z1158,Z1158⟩,⟨Z1821,(R (R Z5647 u60 60) u124 124),Z1821,Z1821⟩,⟨(R u49 Z2525 49),Z6430,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3764,(R Z7553 u116 116),(R (R u8 Z374 8) u16 16)⟩,⟨Z1331,(R (R (R Z5169 u60 60) u103 103) u124 124),Z1331,Z1331⟩,⟨(R u40 (R u8 Z2037 8) 40),(R (R Z5758 u60 60) u124 124),(R u40 (R u8 Z2037 8) 40),(R u40 (R u8 Z2037 8) 40)⟩,⟨Z2771,Z6720,Z2771,Z2771⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4183,(R Z7720 u116 116),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u12 Z1425 12),Z5312,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2214,(R (R Z5850 u60 60) u124 124),Z2214,Z2214⟩,⟨(R u113 Z2928 113),Z6950,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z960 u20 20),Z4467,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1582 93),(R (R Z5529 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2335 45),Z6115,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3209,Z7108,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3575,Z7350,(R u65 Z226 65)⟩,⟨Z1192,Z4718,Z1192,Z1192⟩,⟨(R u40 Z1837 40),(R (R Z5677 u60 60) u124 124),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u49 Z2576 49),(R Z6472 u116 116),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z478,Z3820,Z7625,Z478⟩,⟨Z1353,Z5192,Z1353,Z1353⟩,⟨(R u109 Z2115 109),Z5784,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2787,Z6794,Z2787,Z2787⟩⟩,⟨⟨(R Z746 u16 16),Z4239,(R Z7819 u116 116),(R Z746 u16 16)⟩,⟨(R u93 Z1486 93),Z5449,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2239,(R (R Z5870 u60 60) u124 124),Z2239,Z2239⟩,⟨Z2989,Z6980,Z2989,Z2989⟩⟩,⟨⟨(R u84 Z1032 84),Z4527,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u80 Z1638 80),(R Z5562 u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 Z2383 45),Z6180,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u128 Z3304 128),Z7133,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3337,Z7213,(R u65 Z31 65)⟩,⟨Z1107,Z4587,Z1107,Z1107⟩,⟨Z1749,Z5594,Z1749,Z1749⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6268,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩⟩,⟨⟨(R Z294 u72 72),Z3642,Z7508,(R Z294 u72 72)⟩,⟨(R u84 Z1228 84),Z5108,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u40 Z1936 40),(R Z5709 u103 103),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6560,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z550,Z3877,Z7668,Z550⟩,⟨Z1384,Z5254,Z1384,Z1384⟩,⟨Z2165,(R Z5817 u103 103),Z2165,Z2165⟩,⟨(R Z2834 u103 103),Z6876,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4354,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1507 29),(R Z5481 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2297 45),Z6010,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3038,Z7041,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3460,Z7254,(R u65 Z65 65)⟩,⟨Z1139,(R (R (R Z4637 u60 60) u103 103) u124 124),Z1139,Z1139⟩,⟨Z1788,Z5624,Z1788,Z1788⟩,⟨(R u113 Z2512 113),(R Z6380 u116 116),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R (R Z351 u67 67) u72 72) u103 103),Z3733,Z7528,(R (R (R Z351 u67 67) u72 72) u103 103)⟩,⟨(R u93 Z1293 93),Z5148,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z1976 u104 104),Z5742,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2748,(R Z6660 u116 116),Z2748,Z2748⟩⟩,⟨⟨(R u12 Z580 12),Z4146,Z7694,(R u12 Z580 12)⟩,⟨Z1405,(R Z5291 u103 103),Z1405,Z1405⟩,⟨Z2186,(R (R (R Z5835 u60 60) u103 103) u124 124),Z2186,Z2186⟩,⟨(R u40 Z2859 40),Z6915,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R u84 Z923 84),Z4422,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1554 29),Z5502,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2321 109),Z6064,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7085,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3506,Z7328,(R u1 Z104 1)⟩,⟨Z1170,Z4696,Z1170,Z1170⟩,⟨(R u40 Z1825 40),(R (R Z5651 u60 60) u124 124),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2529 49),Z6444,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3771,Z7567,(R u65 Z440 65)⟩,⟨Z1337,Z5176,Z1337,Z1337⟩,⟨(R u40 (R u8 Z2043 8) 40),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u40 (R u8 Z2043 8) 40),(R u40 (R u8 Z2043 8) 40)⟩,⟨Z2775,Z6736,Z2775,Z2775⟩⟩,⟨⟨(R Z693 u16 16),Z4198,Z7730,(R Z693 u16 16)⟩,⟨(R u84 Z1450 84),Z5426,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2223,Z5855,Z2223,Z2223⟩,⟨Z2942,Z6956,Z2942,Z2942⟩⟩,⟨⟨(R u84 Z971 84),Z4494,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u93 Z1592 93),Z5535,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2339 45),Z6124,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3234 u64 64),Z7113,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3593,(R Z7364 u116 116),(R u65 Z239 65)⟩,⟨Z1196,(R (R Z4726 u60 60) u124 124),Z1196,Z1196⟩,⟨Z1853,(R Z5683 u103 103),Z1853,Z1853⟩,⟨(R u49 Z2586 49),Z6486,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z495,Z3837,(R Z7637 u116 116),Z495⟩,⟨Z1357,Z5216,Z1357,Z1357⟩,⟨(R u109 Z2128 109),Z5788,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2797,Z6822,Z2797,Z2797⟩⟩,⟨⟨(R u80 Z756 80),Z4246,(R Z7835 u116 116),(R u80 Z756 80)⟩,⟨(R u93 Z1490 93),Z5457,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2243,Z5938,Z2243,Z2243⟩,⟨(R Z2993 u124 124),(R Z6986 u116 116),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R (R u84 Z1039 84) u116 116),Z4538,(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨(R u80 Z1649 80),(R (R Z5569 u60 60) u124 124),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u45 Z2393 45),Z6192,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u128 (R Z3311 u124 124) 128),(R Z7152 u116 116),(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u128 (R Z3316 u124 124) 128),Z7165,(R u1 Z7 1)⟩,⟨(R u29 Z1051 29),Z4547,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5577,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2398 45),Z6216,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u8 Z261 8),Z3615,Z7492,(R u8 Z261 8)⟩,⟨Z1201,Z5088,Z1201,Z1201⟩,⟨(R (R Z1869 u104 104) u116 116),Z5694,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u49 Z2591 49),(R Z6512 u116 116),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z506 u76 76),Z3850,Z7643,(R Z506 u76 76)⟩,⟨Z1368,Z5229,Z1368,Z1368⟩,⟨Z2145,(R (R Z5799 u60 60) u124 124),Z2145,Z2145⟩,⟨Z2805,(R Z6833 u116 116),Z2805,Z2805⟩⟩,⟨⟨Z776,Z4318,Z776,Z776⟩,⟨(R u93 Z1496 93),Z5464,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u12 Z2257 12),Z5964,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z2998 u124 124),Z6994,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3405,Z7227,(R u1 Z38 1)⟩,⟨Z1117,(R (R Z4610 u60 60) u124 124),Z1117,Z1117⟩,⟨Z1754,Z5603,Z1754,Z1754⟩,⟨(R u49 Z2492 49),Z6288,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3683,Z7515,(R Z299 u72 72)⟩,⟨Z1236,Z5118,Z1236,Z1236⟩,⟨Z1957,Z5720,Z1957,Z1957⟩,⟨(R u49 Z2700 49),Z6584,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R (R Z560 u67 67) u76 76),Z3882,(R Z7675 u116 116),(R (R Z560 u67 67) u76 76)⟩,⟨Z1390,(R (R Z5265 u60 60) u124 124),Z1390,Z1390⟩,⟨Z2174,(R Z5822 u103 103),Z2174,Z2174⟩,⟨(R Z2839 u103 103),Z6892,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4366,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1528 93),Z5489,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2304 45),Z6030,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3045,Z7049,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3467,Z7307,(R u65 Z70 65)⟩,⟨Z1145,(R Z4646 u103 103),Z1145,Z1145⟩,⟨(R (R Z1813 u67 67) u103 103),(R (R Z5635 u60 60) u124 124),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u113 Z2517 113),Z6402,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3741,Z7535,(R u8 Z359 8)⟩,⟨Z1321,Z5159,Z1321,Z1321⟩,⟨(R u40 Z1987 40),(R (R Z5747 u60 60) u124 124),(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨Z2757,Z6692,Z2757,Z2757⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4162,Z7702,(R (R u12 Z590 12) u16 16)⟩,⟨Z1410,Z5302,Z1410,Z1410⟩,⟨Z2198,Z5843,Z2198,Z2198⟩,⟨(R (R Z2889 u104 104) u116 116),Z6925,(R (R Z2889 u104 104) u116 116),(R (R Z2889 u104 104) u116 116)⟩⟩,⟨⟨Z929,Z4446,Z929,Z929⟩,⟨(R u29 Z1565 29),Z5511,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2326 109),Z6082,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3179 u64 64),Z7091,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3540,(R Z7337 u116 116),(R u84 Z183 84)⟩,⟨Z1178,Z4704,Z1178,Z1178⟩,⟨(R u40 Z1830 40),Z5662,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2554 113),Z6454,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z455,Z3797,Z7581,Z455⟩,⟨Z1345,Z5183,Z1345,Z1345⟩,⟨(R u40 (R u8 Z2049 8) 40),(R (R Z5776 u60 60) u124 124),(R u40 (R u8 Z2049 8) 40),(R u40 (R u8 Z2049 8) 40)⟩,⟨Z2780,Z6753,Z2780,Z2780⟩⟩,⟨⟨(R u80 Z709 80),Z4218,(R Z7757 u116 116),(R u80 Z709 80)⟩,⟨(R u29 Z1471 29),Z5437,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2231,(R (R Z5863 u60 60) u124 124),Z2231,Z2231⟩,⟨Z2963,Z6972,Z2963,Z2963⟩⟩,⟨⟨(R u84 Z1018 84),Z4506,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1606,Z5545,Z1606,Z1606⟩,⟨(R u109 Z2360 109),Z6144,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3263,Z7121,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3325,Z7202,(R u65 Z20 65)⟩,⟨(R u93 Z1077 93),(R Z4559 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5581 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2420 109),Z6240,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z281,Z3619,Z7498,Z281⟩,⟨(R u8 Z1209 8),Z5096,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u109 Z1905 109),(R (R Z5699 u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2615 113),Z6524,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z511 u76 76),Z3861,Z7649,(R Z511 u76 76)⟩,⟨Z1375,Z5234,Z1375,Z1375⟩,⟨Z2151,Z5807,Z2151,Z2151⟩,⟨Z2815,(R Z6842 u116 116),Z2815,Z2815⟩⟩,⟨⟨(R u80 Z819 80),Z4330,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1500,Z5472,Z1500,Z1500⟩,⟨Z2270,Z5982,Z2270,Z2270⟩,⟨Z3016,Z7007,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3434,Z7233,(R u1 Z42 1)⟩,⟨Z1127,Z4618,Z1127,Z1127⟩,⟨Z1760,Z5612,Z1760,Z1760⟩,⟨(R u49 Z2505 49),Z6356,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u8 Z309 8),Z3708,Z7519,(R u8 Z309 8)⟩,⟨(R Z1251 u72 72),Z5128,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1969,(R Z5727 u103 103),Z1969,Z1969⟩,⟨(R u113 Z2719 113),(R Z6632 u116 116),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u12 Z567 12),Z3886,Z7680,(R u12 Z567 12)⟩,⟨Z1395,Z5279,Z1395,Z1395⟩,⟨Z2178,(R Z5828 u103 103),Z2178,Z2178⟩,⟨Z2844,Z6901,Z2844,Z2844⟩⟩,⟨⟨(R Z904 u20 20),Z4402,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1532 93),Z5493,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2314 109),Z6048,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3049 u124 124),Z7056,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3495,Z7311,(R u1 Z91 1)⟩,⟨Z1149,(R (R Z4663 u60 60) u124 124),Z1149,Z1149⟩,⟨Z1818,(R (R Z5644 u60 60) u124 124),Z1818,Z1818⟩,⟨Z2522,Z6416,Z2522,Z2522⟩⟩,⟨⟨(R u40 (R u8 Z366 8) 40),Z3760,Z7547,(R u40 (R u8 Z366 8) 40)⟩,⟨Z1328,(R Z5166 u103 103),Z1328,Z1328⟩,⟨(R u40 Z2032 40),(R Z5753 u103 103),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2768,Z6714,Z2768,Z2768⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4175,Z7714,(R u45 (R u29 Z637 29) 45)⟩,⟨Z1414,(R (R Z5307 u60 60) u124 124),Z1414,Z1414⟩,⟨Z2211,(R (R Z5847 u60 60) u124 124),Z2211,Z2211⟩,⟨Z2916,Z6947,Z2916,Z2916⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z4459 u60 60) u124 124),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 Z1569 29),Z5522,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2332 45),Z6104,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 Z3195 128),(R Z7101 u116 116),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3566,Z7344,(R u1 Z213 1)⟩,⟨Z1187,(R (R Z4710 u60 60) u124 124),Z1187,Z1187⟩,⟨Z1834,Z5671,Z1834,Z1834⟩,⟨(R u113 Z2558 113),Z6466,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u12 Z472 12),Z3811,(R Z7612 u116 116),(R u12 Z472 12)⟩,⟨Z1349,Z5188,Z1349,Z1349⟩,⟨(R u45 Z2084 45),(R (R Z5780 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2784,Z6768,Z2784,Z2784⟩⟩,⟨⟨Z722,Z4234,(R Z7785 u116 116),Z722⟩,⟨(R u29 Z1483 29),Z5442,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2236,(R (R Z5867 u60 60) u124 124),Z2236,Z2236⟩,⟨Z2978,Z6977,Z2978,Z2978⟩⟩,⟨⟨(R u84 Z1026 84),Z4519,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5559 u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2364 109),Z6156,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u128 Z3298 128),Z7126,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3331,Z7208,(R u65 Z28 65)⟩,⟨Z1091,(R (R Z4579 u60 60) u124 124),Z1091,Z1091⟩,⟨Z1733,Z5588,Z1733,Z1733⟩,⟨Z2435,Z6252,Z2435,Z2435⟩⟩,⟨⟨Z291,Z3637,Z7505,Z291⟩,⟨Z1216,Z5101,Z1216,Z1216⟩,⟨Z1924,Z5704,Z1924,Z1924⟩,⟨(R Z2649 u60 60),(R Z6548 u116 116),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u12 Z519 12),Z3874,Z7656,(R u12 Z519 12)⟩,⟨Z1381,Z5247,Z1381,Z1381⟩,⟨Z2158,(R (R Z5811 u60 60) u124 124),Z2158,Z2158⟩,⟨Z2822,Z6864,Z2822,Z2822⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4346,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1504 29),(R (R Z5478 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2292 u76 76) u124 124),Z5996,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R Z3023 u60 60),Z7037,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3455,Z7241,(R u65 Z62 65)⟩,⟨Z1134,(R Z4630 u103 103),Z1134,Z1134⟩,⟨Z1765,Z5619,Z1765,Z1765⟩,⟨(R u113 Z2509 113),Z6368,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z347 u67 67) u72 72),Z3719,(R Z7525 u116 116),(R (R Z347 u67 67) u72 72)⟩,⟨(R u93 Z1286 93),Z5141,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z1973 u104 104),(R (R Z5735 u60 60) u124 124),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2734,Z6648,Z2734,Z2734⟩⟩,⟨⟨(R u12 Z574 12),Z4130,Z7690,(R u12 Z574 12)⟩,⟨Z1402,(R Z5287 u103 103),Z1402,Z1402⟩,⟨Z2183,(R (R (R Z5832 u60 60) u103 103) u124 124),Z2183,Z2183⟩,⟨(R u40 Z2852 40),Z6910,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4411 u60 60) u124 124),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1536 93),Z5499,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2318 109),Z6057,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7082,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3501,Z7318,(R u1 Z101 1)⟩,⟨Z1161,(R (R Z4682 u60 60) u124 124),Z1161,Z1161⟩,⟨Z1822,Z5648,Z1822,Z1822⟩,⟨(R u49 Z2526 49),Z6432,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z406,Z3765,(R Z7555 u116 116),Z406⟩,⟨Z1333,(R Z5170 u103 103),Z1333,Z1333⟩,⟨(R u40 Z2038 40),Z5759,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2772,Z6724,Z2772,Z2772⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4186,(R Z7721 u116 116),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1440,Z5421,Z1440,Z1440⟩,⟨Z2217,(R (R Z5851 u60 60) u124 124),Z2217,Z2217⟩,⟨(R u113 Z2933 113),Z6952,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z962,Z4470,Z962,Z962⟩,⟨(R u93 Z1583 93),Z5531,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2336 45),Z6116,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3211,Z7109,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3578,Z7351,(R u65 Z227 65)⟩,⟨Z1193,(R (R Z4721 u60 60) u124 124),Z1193,Z1193⟩,⟨Z1838,(R Z5680 u103 103),Z1838,Z1838⟩,⟨(R u49 Z2577 49),Z6476,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z484,Z3821,Z7633,Z484⟩,⟨Z1354,Z5208,Z1354,Z1354⟩,⟨(R u109 Z2116 109),Z5785,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2791,Z6809,Z2791,Z2791⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4241 u60 60) u124 124),Z7823,(R Z747 u16 16)⟩,⟨(R u93 Z1487 93),(R (R Z5451 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2240,(R (R Z5872 u60 60) u124 124),Z2240,Z2240⟩,⟨Z2990,Z6982,Z2990,Z2990⟩⟩,⟨⟨(R u84 Z1036 84),Z4531,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u80 Z1640 80),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u45 Z2384 45),Z6184,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u128 Z3305 128),Z7135,(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3339,Z7215,(R (R u65 Z34 65) u67 67)⟩,⟨Z1108,(R Z4591 u103 103),Z1108,Z1108⟩,⟨Z1750,(R (R Z5595 u60 60) u124 124),Z1750,Z1750⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z6272 u116 116),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨(R Z295 u72 72),Z3644,Z7509,(R Z295 u72 72)⟩,⟨Z1229,Z5109,Z1229,Z1229⟩,⟨(R u40 Z1937 40),Z5712,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R (R Z2653 u20 20) u60 60),Z6564,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z551,Z3878,Z7669,Z551⟩,⟨Z1385,(R (R Z5255 u60 60) u124 124),Z1385,Z1385⟩,⟨Z2166,(R Z5818 u103 103),Z2166,Z2166⟩,⟨Z2835,Z6885,Z2835,Z2835⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4357 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1508 29),(R Z5482 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2298 45),Z6012,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3041,Z7042,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3462,Z7258,(R u65 Z66 65)⟩,⟨Z1140,(R (R (R Z4638 u60 60) u103 103) u124 124),Z1140,Z1140⟩,⟨Z1789,(R Z5626 u103 103),Z1789,Z1789⟩,⟨(R u113 Z2513 113),Z6384,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z352 u67 67) u103 103),Z3735,Z7529,(R (R Z352 u67 67) u103 103)⟩,⟨(R u93 Z1299 93),Z5152,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u40 Z1978 40),Z5743,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2749,(R Z6664 u116 116),Z2749,Z2749⟩⟩,⟨⟨(R u12 Z581 12),Z4147,Z7695,(R u12 Z581 12)⟩,⟨Z1406,(R (R Z5295 u60 60) u124 124),Z1406,Z1406⟩,⟨Z2187,(R (R (R Z5836 u60 60) u103 103) u124 124),Z2187,Z2187⟩,⟨(R u128 Z2868 128),Z6918,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u84 Z924 84),Z4426,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1555 29),(R (R Z5503 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2322 109),Z6068,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7086,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨Z141,Z3527,Z7332,Z141⟩,⟨Z1171,(R (R Z4698 u60 60) u124 124),Z1171,Z1171⟩,⟨Z1826,Z5652,Z1826,Z1826⟩,⟨(R u49 Z2530 49),Z6449,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3773,Z7569,(R u65 Z441 65)⟩,⟨Z1341,Z5177,Z1341,Z1341⟩,⟨(R u40 Z2044 40),(R Z5766 u103 103),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2776,Z6737,Z2776,Z2776⟩⟩,⟨⟨(R Z694 u16 16),Z4206,Z7734,(R Z694 u16 16)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5428 u60 60) u124 124),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2224,(R (R Z5857 u60 60) u124 124),Z2224,Z2224⟩,⟨Z2946,Z6957,Z2946,Z2946⟩⟩,⟨⟨Z980,Z4496,Z980,Z980⟩,⟨(R u93 Z1593 93),Z5537,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2356 109),Z6128,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3235 u64 64),Z7114,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z244,Z3594,Z7390,Z244⟩,⟨Z1197,(R (R Z4727 u60 60) u124 124),Z1197,Z1197⟩,⟨Z1859,(R (R (R Z5684 u60 60) u103 103) u124 124),Z1859,Z1859⟩,⟨(R u49 Z2587 49),Z6488,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z502,Z3843,Z7638,Z502⟩,⟨Z1358,Z5217,Z1358,Z1358⟩,⟨Z2133,(R Z5790 u103 103),Z2133,Z2133⟩,⟨Z2801,Z6825,Z2801,Z2801⟩⟩,⟨⟨(R u80 Z757 80),Z4247,Z7844,(R u80 Z757 80)⟩,⟨(R u93 Z1492 93),Z5459,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u12 Z2246 12),Z5942,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z2994 u124 124),Z6987,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R u84 Z1040 84) u116 116),Z4539,(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨(R u128 Z1650 128),Z5572,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u45 Z2394 45),Z6196,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u128 (R Z3312 u124 124) 128),Z7153,(R u128 (R Z3312 u124 124) 128),(R u128 (R Z3312 u124 124) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3318,Z7176,(R u1 Z11 1)⟩,⟨(R u29 Z1057 29),Z4550,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5578 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2409 109),Z6220,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u8 Z262 8),Z3616,Z7494,(R u8 Z262 8)⟩,⟨Z1203,Z5089,Z1203,Z1203⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z5695 u60 60) u124 124),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u113 Z2612 113),Z6516,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z507 u76 76),Z3854,Z7645,(R Z507 u76 76)⟩,⟨Z1369,Z5230,Z1369,Z1369⟩,⟨Z2148,Z5803,Z2148,Z2148⟩,⟨Z2807,Z6837,Z2807,Z2807⟩⟩,⟨⟨(R u80 Z806 80),Z4322,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1497 93),(R Z5465 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u12 Z2260 12),Z5968,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2999,Z7002,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3410,Z7229,(R u1 Z39 1)⟩,⟨Z1119,(R (R Z4611 u60 60) u124 124),Z1119,Z1119⟩,⟨Z1755,Z5604,Z1755,Z1755⟩,⟨(R u49 Z2496 49),Z6350,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z300,Z3684,(R Z7516 u116 116),Z300⟩,⟨(R u84 Z1238 84),Z5122,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1960,(R (R Z5722 u60 60) u124 124),Z1960,Z1960⟩,⟨(R u113 Z2708 113),Z6588,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z562 u67 67) u76 76),Z3883,(R Z7676 u116 116),(R (R Z562 u67 67) u76 76)⟩,⟨Z1392,Z5267,Z1392,Z1392⟩,⟨Z2175,(R Z5824 u103 103),Z2175,Z2175⟩,⟨Z2840,Z6894,Z2840,Z2840⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4378,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1529 93),Z5490,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2305 45),Z6032,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3046 u124 124),Z7051,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3488,Z7308,(R u65 Z71 65)⟩,⟨Z1146,(R Z4647 u103 103),Z1146,Z1146⟩,⟨(R (R Z1814 u67 67) u103 103),Z5639,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u113 Z2518 113),Z6404,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u40 (R u8 Z360 8) 40),Z3756,Z7536,(R u40 (R u8 Z360 8) 40)⟩,⟨Z1322,Z5160,Z1322,Z1322⟩,⟨Z1989,(R (R Z5750 u60 60) u124 124),Z1989,Z1989⟩,⟨Z2762,Z6696,Z2762,Z2762⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4163,Z7703,(R (R u12 Z591 12) u16 16)⟩,⟨Z1411,(R (R Z5304 u60 60) u124 124),Z1411,Z1411⟩,⟨Z2199,(R (R Z5844 u60 60) u124 124),Z2199,Z2199⟩,⟨(R u49 Z2895 49),Z6927,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z934,Z4450,Z934,Z934⟩,⟨(R u29 Z1566 29),Z5516,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2328 109),Z6084,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3180 u64 64),Z7092,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),Z3542,Z7339,(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨Z1181,Z4706,Z1181,Z1181⟩,⟨(R u40 Z1831 40),(R Z5664 u103 103),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2555 113),Z6456,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z459,Z3799,Z7585,Z459⟩,⟨Z1346,(R (R Z5184 u60 60) u124 124),Z1346,Z1346⟩,⟨(R u40 (R u8 Z2050 8) 40),Z5777,(R u40 (R u8 Z2050 8) 40),(R u40 (R u8 Z2050 8) 40)⟩,⟨Z2781,Z6757,Z2781,Z2781⟩⟩,⟨⟨(R u80 Z710 80),(R Z4222 u103 103),Z7761,(R u80 Z710 80)⟩,⟨(R u29 Z1472 29),Z5438,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2232,Z5864,Z2232,Z2232⟩,⟨Z2965,Z6973,Z2965,Z2965⟩⟩,⟨⟨(R u84 Z1020 84),Z4510,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1627 u16 16),(R (R Z5548 u60 60) u124 124),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2361 109),(R Z6148 u116 116),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u128 Z3292 128),(R Z7122 u116 116),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3326,Z7203,(R u65 Z21 65)⟩,⟨(R u93 Z1082 93),Z4575,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5584 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2421 109),Z6244,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z282,Z3620,Z7501,Z282⟩,⟨Z1210,Z5097,Z1210,Z1210⟩,⟨(R u109 Z1906 109),Z5700,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2616 113),Z6528,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z512,Z3866,Z7653,Z512⟩,⟨Z1376,Z5238,Z1376,Z1376⟩,⟨Z2152,(R (R Z5808 u60 60) u124 124),Z2152,Z2152⟩,⟨Z2817,Z6849,Z2817,Z2817⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4334,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1501 29),Z5474,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2273,Z5984,Z2273,Z2273⟩,⟨Z3017,Z7017,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3451,Z7234,(R u1 Z43 1)⟩,⟨Z1128,Z4619,Z1128,Z1128⟩,⟨Z1761,(R (R Z5614 u60 60) u124 124),Z1761,Z1761⟩,⟨(R u113 Z2506 113),Z6360,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3710,Z7520,(R u8 Z310 8)⟩,⟨Z1254,Z5132,Z1254,Z1254⟩,⟨Z1970,(R (R (R Z5729 u60 60) u103 103) u124 124),Z1970,Z1970⟩,⟨(R u113 Z2720 113),Z6636,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u12 Z568 12),Z3935,Z7682,(R u12 Z568 12)⟩,⟨Z1396,(R (R Z5282 u60 60) u124 124),Z1396,Z1396⟩,⟨Z2179,(R (R (R Z5829 u60 60) u103 103) u124 124),Z2179,Z2179⟩,⟨(R u40 Z2846 40),Z6903,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R Z905 u20 20),Z4404,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1533 93),Z5495,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2315 109),Z6052,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3050 u124 124),Z7057,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3496,(R Z7314 u116 116),(R u1 Z92 1)⟩,⟨Z1154,Z4666,Z1154,Z1154⟩,⟨(R u40 Z1819 40),Z5645,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2523 49),Z6424,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u40 (R u8 Z369 8) 40),Z3762,Z7548,(R u40 (R u8 Z369 8) 40)⟩,⟨Z1329,(R Z5167 u103 103),Z1329,Z1329⟩,⟨(R u40 Z2033 40),Z5756,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2769,Z6715,Z2769,Z2769⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4178 u60 60) u124 124),Z7715,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u12 Z1416 12),(R (R Z5310 u60 60) u124 124),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2212,Z5848,Z2212,Z2212⟩,⟨(R u113 Z2921 113),Z6948,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z958 u20 20),Z4462,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1580 93),Z5526,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2333 45),Z6113,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u128 Z3196 128),Z7103,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨Z218,Z3572,Z7346,Z218⟩,⟨Z1190,(R (R Z4711 u60 60) u124 124),Z1190,Z1190⟩,⟨(R u40 Z1835 40),Z5674,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R Z2574 u116 116),Z6468,(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨(R u12 Z474 12),Z3813,Z7613,(R u12 Z474 12)⟩,⟨Z1350,(R (R Z5190 u60 60) u124 124),Z1350,Z1350⟩,⟨(R u45 Z2095 45),Z5782,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2785,Z6770,Z2785,Z2785⟩⟩,⟨⟨Z724,Z4236,Z7789,Z724⟩,⟨(R u93 Z1484 93),Z5447,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2237,Z5868,Z2237,Z2237⟩,⟨Z2979,Z6978,Z2979,Z2979⟩⟩,⟨⟨(R u84 Z1027 84),(R Z4522 u103 103),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5560 u103 103),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u109 Z2365 109),Z6160,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u128 Z3299 128),Z7130,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3333,(R Z7209 u116 116),(R u65 Z29 65)⟩,⟨Z1095,(R (R Z4580 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1735,Z5592,Z1735,Z1735⟩,⟨(R (R Z2458 u16 16) u64 64),Z6256,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z292,Z3639,(R Z7506 u116 116),Z292⟩,⟨(R u8 Z1217 8),Z5104,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u40 Z1925 40),(R (R Z5705 u60 60) u124 124),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6552,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u12 Z522 12),Z3875,Z7658,(R u12 Z522 12)⟩,⟨Z1382,Z5248,Z1382,Z1382⟩,⟨Z2159,(R (R Z5814 u60 60) u124 124),Z2159,Z2159⟩,⟨Z2828,Z6865,Z2828,Z2828⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4350,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1505 29),Z5479,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6004,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z3024 u60 60),Z7039,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3456,Z7245,(R u65 Z63 65)⟩,⟨Z1135,(R Z4634 u103 103),Z1135,Z1135⟩,⟨Z1770,Z5620,Z1770,Z1770⟩,⟨(R u113 Z2510 113),Z6376,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R (R Z348 u67 67) u72 72) u103 103),Z3722,Z7526,(R (R (R Z348 u67 67) u72 72) u103 103)⟩,⟨(R u93 Z1287 93),(R (R Z5145 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z1974 u104 104),Z5737,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2742,(R Z6654 u116 116),Z2742,Z2742⟩⟩,⟨⟨(R u12 Z575 12),Z4134,(R Z7691 u116 116),(R u12 Z575 12)⟩,⟨Z1403,(R Z5288 u103 103),Z1403,Z1403⟩,⟨Z2184,(R Z5833 u103 103),Z2184,Z2184⟩,⟨Z2853,Z6912,Z2853,Z2853⟩⟩,⟨⟨(R u84 Z921 84),Z4414,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1552,(R (R Z5500 u60 60) u124 124),Z1552,Z1552⟩,⟨(R u109 Z2319 109),Z6059,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7083,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3503,Z7320,(R u1 Z102 1)⟩,⟨Z1167,(R (R Z4683 u60 60) u124 124),Z1167,Z1167⟩,⟨(R u40 Z1823 40),Z5649,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2527 49),Z6436,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z429,Z3767,Z7557,Z429⟩,⟨Z1335,Z5173,Z1335,Z1335⟩,⟨(R u40 (R u8 Z2039 8) 40),(R Z5763 u103 103),(R u40 (R u8 Z2039 8) 40),(R u40 (R u8 Z2039 8) 40)⟩,⟨Z2773,Z6731,Z2773,Z2773⟩⟩,⟨⟨Z671,Z4187,Z7725,Z671⟩,⟨(R u84 Z1441 84),Z5422,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2218,Z5852,Z2218,Z2218⟩,⟨(R u113 Z2934 113),(R Z6953 u116 116),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u84 Z967 84),Z4478,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u93 Z1590 93),Z5533,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2337 45),Z6120,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3229,Z7111,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3589,Z7353,(R u65 Z232 65)⟩,⟨Z1194,(R (R Z4722 u60 60) u124 124),Z1194,Z1194⟩,⟨Z1846,(R Z5681 u103 103),Z1846,Z1846⟩,⟨(R u49 Z2578 49),Z6480,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z491,Z3823,Z7634,Z491⟩,⟨Z1355,Z5210,Z1355,Z1355⟩,⟨(R u109 Z2121 109),(R (R Z5786 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2795,Z6818,Z2795,Z2795⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4242 u60 60) u124 124),Z7825,(R Z748 u16 16)⟩,⟨(R u93 Z1488 93),Z5454,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2241,Z5874,Z2241,Z2241⟩,⟨Z2991,Z6983,Z2991,Z2991⟩⟩,⟨⟨(R (R u84 Z1037 84) u116 116),Z4534,(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5564 u103 103),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u45 Z2385 45),Z6186,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u128 Z3306 128),Z7141,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3366,Z7217,Z35⟩,⟨Z1111,Z4599,Z1111,Z1111⟩,⟨Z1751,Z5596,Z1751,Z1751⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6276,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨(R Z296 u72 72),Z3647,Z7510,(R Z296 u72 72)⟩,⟨Z1231,Z5110,Z1231,Z1231⟩,⟨(R u40 Z1940 40),(R (R Z5714 u60 60) u124 124),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R (R Z2654 u20 20) u60 60),Z6576,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z554,Z3879,Z7671,Z554⟩,⟨Z1386,Z5257,Z1386,Z1386⟩,⟨Z2170,(R Z5819 u103 103),Z2170,Z2170⟩,⟨(R Z2836 u103 103),Z6887,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4358 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1509 29),(R Z5483 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2300 45),Z6016,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3042,Z7043,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3463,Z7275,(R u65 Z67 65)⟩,⟨Z1142,(R (R (R Z4639 u60 60) u103 103) u124 124),Z1142,Z1142⟩,⟨Z1791,(R Z5627 u103 103),Z1791,Z1791⟩,⟨(R u113 Z2514 113),Z6388,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3737,Z7532,(R u8 Z354 8)⟩,⟨Z1304,(R (R Z5154 u60 60) u124 124),Z1304,Z1304⟩,⟨(R u40 Z1982 40),(R (R Z5744 u60 60) u124 124),(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨Z2750,(R Z6668 u116 116),Z2750,Z2750⟩⟩,⟨⟨(R u12 Z585 12),Z4150,Z7698,(R u12 Z585 12)⟩,⟨Z1407,Z5298,Z1407,Z1407⟩,⟨Z2188,(R Z5837 u103 103),Z2188,Z2188⟩,⟨Z2870,Z6920,Z2870,Z2870⟩⟩,⟨⟨(R u84 Z925 84),Z4427,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u29 Z1556 29),(R (R Z5506 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2323 109),Z6074,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7088,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3528,Z7333,(R u12 (R u8 Z146 8) 12)⟩,⟨Z1172,(R (R Z4699 u60 60) u124 124),Z1172,Z1172⟩,⟨Z1827,Z5653,Z1827,Z1827⟩,⟨(R u49 Z2531 49),Z6450,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3774,Z7571,(R u65 Z446 65)⟩,⟨Z1342,Z5179,Z1342,Z1342⟩,⟨(R u40 (R u8 Z2045 8) 40),(R Z5767 u103 103),(R u40 (R u8 Z2045 8) 40),(R u40 (R u8 Z2045 8) 40)⟩,⟨Z2777,Z6741,Z2777,Z2777⟩⟩,⟨⟨(R Z695 u16 16),Z4210,(R Z7735 u116 116),(R Z695 u16 16)⟩,⟨(R u29 Z1468 29),Z5430,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2225,Z5859,Z2225,Z2225⟩,⟨Z2952,Z6959,Z2952,Z2952⟩⟩,⟨⟨(R Z988 u67 67),Z4498,(R Z988 u67 67),(R Z988 u67 67)⟩,⟨(R u93 Z1594 93),(R (R Z5539 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2357 109),Z6130,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u128 Z3242 128),Z7115,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨Z247,Z3595,Z7489,Z247⟩,⟨Z1198,Z4730,Z1198,Z1198⟩,⟨(R (R Z1865 u104 104) u116 116),Z5688,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u49 Z2588 49),Z6496,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z503,Z3847,Z7639,Z503⟩,⟨Z1359,(R (R Z5219 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2136,(R Z5791 u103 103),Z2136,Z2136⟩,⟨Z2802,Z6829,Z2802,Z2802⟩⟩,⟨⟨(R u80 Z758 80),Z4250,Z7846,(R u80 Z758 80)⟩,⟨(R u93 Z1493 93),(R (R Z5461 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u12 Z2249 12),Z5956,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z2995 u124 124),Z6988,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R (R u84 Z1041 84) u116 116),(R (R Z4542 u60 60) u124 124),(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5573,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u45 Z2395 45),Z6200,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u128 (R Z3313 u124 124) 128),Z7154,(R u128 (R Z3313 u124 124) 128),(R u128 (R Z3313 u124 124) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3319,Z7177,(R u1 Z16 1)⟩,⟨(R u93 Z1070 93),Z4551,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5579,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2411 109),Z6224,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u8 Z263 8),Z3617,(R Z7495 u116 116),(R u8 Z263 8)⟩,⟨(R u8 Z1204 8),Z5091,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1871,Z5697,Z1871,Z1871⟩,⟨(R u113 Z2613 113),Z6520,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z508 u76 76),Z3855,(R Z7646 u116 116),(R Z508 u76 76)⟩,⟨Z1370,Z5231,Z1370,Z1370⟩,⟨Z2149,(R (R Z5804 u60 60) u124 124),Z2149,Z2149⟩,⟨Z2809,Z6839,Z2809,Z2809⟩⟩,⟨⟨(R u80 Z807 80),Z4326,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1498 93),Z5469,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2263 u60 60),Z5976,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3011,Z7004,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3412,Z7231,(R u1 Z40 1)⟩,⟨Z1120,(R (R Z4612 u60 60) u124 124),Z1120,Z1120⟩,⟨Z1756,(R (R Z5605 u60 60) u124 124),Z1756,Z1756⟩,⟨(R u49 Z2497 49),Z6352,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u8 Z303 8),Z3689,Z7517,(R u8 Z303 8)⟩,⟨(R u84 Z1240 84),(R (R Z5124 u60 60) u124 124),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1967,Z5724,Z1967,Z1967⟩,⟨(R u113 Z2713 113),Z6592,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z563 u67 67) u76 76),Z3884,Z7678,(R (R Z563 u67 67) u76 76)⟩,⟨Z1393,Z5272,Z1393,Z1393⟩,⟨Z2176,(R (R (R Z5825 u60 60) u103 103) u124 124),Z2176,Z2176⟩,⟨Z2841,Z6896,Z2841,Z2841⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4386,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1530 93),(R (R Z5491 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2312 45),Z6036,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3047 u124 124),Z7054,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3489,Z7309,(R u1 Z89 1)⟩,⟨Z1147,Z4656,Z1147,Z1147⟩,⟨(R Z1815 u67 67),(R (R Z5640 u60 60) u124 124),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u113 Z2519 113),Z6408,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u40 (R u8 Z363 8) 40),Z3758,Z7537,(R u40 (R u8 Z363 8) 40)⟩,⟨Z1323,(R (R Z5162 u60 60) u124 124),Z1323,Z1323⟩,⟨Z1996,(R (R Z5751 u60 60) u124 124),Z1996,Z1996⟩,⟨Z2763,Z6704,Z2763,Z2763⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4167,(R Z7712 u116 116),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1412,Z5305,Z1412,Z1412⟩,⟨Z2206,Z5845,Z2206,Z2206⟩,⟨(R u49 Z2902 49),Z6930,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z936,(R (R Z4457 u60 60) u124 124),Z936,Z936⟩,⟨(R u29 Z1567 29),(R (R Z5518 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2329,Z6088,Z2329,Z2329⟩,⟨(R Z3181 u64 64),Z7093,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨Z194,Z3563,Z7341,Z194⟩,⟨Z1184,Z4708,Z1184,Z1184⟩,⟨Z1832,Z5667,Z1832,Z1832⟩,⟨(R u113 Z2556 113),Z6458,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u12 Z463 12),Z3800,Z7586,(R u12 Z463 12)⟩,⟨Z1347,Z5186,Z1347,Z1347⟩,⟨(R u40 Z2051 40),Z5778,(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨Z2782,Z6766,Z2782,Z2782⟩⟩,⟨⟨(R u80 Z711 80),(R Z4223 u103 103),(R Z7776 u116 116),(R u80 Z711 80)⟩,⟨(R u29 Z1473 29),(R (R Z5440 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2233,Z5865,Z2233,Z2233⟩,⟨Z2966,Z6975,Z2966,Z2966⟩⟩,⟨⟨(R u84 Z1021 84),Z4511,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1628 u64 64),Z5550,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 Z2362 109),Z6150,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u128 Z3293 128),Z7124,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3327,Z7204,(R u65 Z22 65)⟩,⟨(R u93 Z1083 93),Z4576,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5585 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2424 109),Z6246,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z283,Z3632,Z7502,Z283⟩,⟨(R u8 Z1211 8),(R (R Z5099 u60 60) u124 124),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u109 Z1917 109),Z5701,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2617 113),Z6536,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u12 Z513 12),Z3868,(R Z7654 u116 116),(R u12 Z513 12)⟩,⟨Z1378,(R Z5239 u103 103),Z1378,Z1378⟩,⟨Z2154,Z5809,Z2154,Z2154⟩,⟨Z2818,(R Z6850 u116 116),Z2818,Z2818⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R Z4338 u103 103),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1502 29),Z5476,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2279,Z5988,Z2279,Z2279⟩,⟨Z3018,Z7020,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3452,Z7235,(R u1 Z44 1)⟩,⟨Z1131,(R Z4623 u103 103),Z1131,Z1131⟩,⟨Z1762,Z5616,Z1762,Z1762⟩,⟨(R u113 Z2507 113),Z6364,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z320,Z3715,Z7522,Z320⟩,⟨(R u29 Z1255 29),Z5133,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z1971 u104 104),(R Z5730 u103 103),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2726 113),Z6640,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z3963 u60 60) u124 124),Z7683,(R u12 Z569 12)⟩,⟨Z1400,Z5284,Z1400,Z1400⟩,⟨Z2180,(R Z5830 u103 103),Z2180,Z2180⟩,⟨Z2847,Z6905,Z2847,Z2847⟩⟩,⟨⟨(R Z906 u20 20),Z4406,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1534 93),(R (R Z5496 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2316 109),Z6054,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3051,Z7061,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3498,Z7315,(R u1 Z99 1)⟩,⟨Z1155,Z4671,Z1155,Z1155⟩,⟨Z1820,Z5646,Z1820,Z1820⟩,⟨(R u49 Z2524 49),(R Z6428 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u40 (R u8 Z372 8) 40),Z3763,(R Z7552 u116 116),(R u40 (R u8 Z372 8) 40)⟩,⟨Z1330,(R Z5168 u103 103),Z1330,Z1330⟩,⟨(R u40 (R u8 Z2034 8) 40),Z5757,(R u40 (R u8 Z2034 8) 40),(R u40 (R u8 Z2034 8) 40)⟩,⟨Z2770,Z6719,Z2770,Z2770⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4179 u60 60) u124 124),Z7716,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u12 Z1419 12),(R (R Z5311 u60 60) u124 124),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2213,Z5849,Z2213,Z2213⟩,⟨(R u113 Z2927 113),Z6949,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z959 u20 20),Z4466,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1581 93),Z5527,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2334 45),Z6114,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 Z3198 128),Z7107,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3574,(R Z7347 u116 116),(R u65 Z221 65)⟩,⟨Z1191,Z4714,Z1191,Z1191⟩,⟨(R u40 Z1836 40),Z5675,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2575,(R Z6470 u116 116),Z2575,Z2575⟩⟩,⟨⟨(R u12 Z475 12),Z3818,Z7614,(R u12 Z475 12)⟩,⟨Z1352,(R (R Z5191 u60 60) u124 124),Z1352,Z1352⟩,⟨(R u109 Z2110 109),(R (R Z5783 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2786,Z6772,Z2786,Z2786⟩⟩,⟨⟨(R Z745 u16 16),Z4238,(R Z7818 u116 116),(R Z745 u16 16)⟩,⟨(R u93 Z1485 93),Z5448,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2238,(R (R Z5869 u60 60) u124 124),Z2238,Z2238⟩,⟨Z2982,Z6979,Z2982,Z2982⟩⟩,⟨⟨(R u84 Z1029 84),(R Z4523 u103 103),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5561 u103 103),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨Z2382,Z6164,Z2382,Z2382⟩,⟨(R u128 Z3300 128),(R Z7131 u116 116),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3335,Z7212,(R u65 Z30 65)⟩,⟨Z1102,Z4583,Z1102,Z1102⟩,⟨Z1736,Z5593,Z1736,Z1736⟩,⟨(R u128 Z2467 128),Z6260,(R u128 Z2467 128),(R u128 Z2467 128)⟩⟩,⟨⟨Z293,Z3641,Z7507,Z293⟩,⟨(R u8 Z1221 8),Z5106,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u40 Z1935 40),(R (R Z5706 u60 60) u124 124),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R Z2651 u20 20),Z6556,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z531,Z3876,(R Z7667 u116 116),Z531⟩,⟨Z1383,Z5253,Z1383,Z1383⟩,⟨Z2161,(R (R Z5815 u60 60) u124 124),Z2161,Z2161⟩,⟨Z2831,Z6867,Z2831,Z2831⟩⟩,⟨⟨Z830,Z4352,Z830,Z830⟩,⟨(R u29 Z1506 29),Z5480,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z6008 u116 116),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3037,Z7040,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3458,Z7250,(R u65 Z64 65)⟩,⟨Z1137,(R Z4635 u103 103),Z1137,Z1137⟩,⟨Z1786,(R (R Z5622 u60 60) u124 124),Z1786,Z1786⟩,⟨(R u113 Z2511 113),(R Z6378 u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R (R Z349 u67 67) u72 72) u103 103),Z3729,Z7527,(R (R (R Z349 u67 67) u72 72) u103 103)⟩,⟨(R u93 Z1292 93),Z5146,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1975,(R (R Z5740 u60 60) u124 124),Z1975,Z1975⟩,⟨Z2743,(R Z6656 u116 116),Z2743,Z2743⟩⟩,⟨⟨(R u12 Z579 12),Z4138,Z7692,(R u12 Z579 12)⟩,⟨Z1404,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1404,Z1404⟩,⟨Z2185,(R Z5834 u103 103),Z2185,Z2185⟩,⟨(R u40 Z2856 40),Z6914,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R u84 Z922 84),Z4418,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1553,Z5501,Z1553,Z1553⟩,⟨(R u109 Z2320 109),Z6060,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7084,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3505,Z7323,(R u1 Z103 1)⟩,⟨Z1169,Z4694,Z1169,Z1169⟩,⟨(R u40 Z1824 40),(R (R Z5650 u60 60) u124 124),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2528 49),Z6440,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3769,Z7559,(R u65 Z434 65)⟩,⟨Z1336,(R (R Z5175 u60 60) u124 124),Z1336,Z1336⟩,⟨(R u40 (R u8 Z2040 8) 40),(R Z5764 u103 103),(R u40 (R u8 Z2040 8) 40),(R u40 (R u8 Z2040 8) 40)⟩,⟨Z2774,Z6732,Z2774,Z2774⟩⟩,⟨⟨(R Z692 u16 16),Z4194,Z7728,(R Z692 u16 16)⟩,⟨(R u84 Z1444 84),Z5424,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2220,(R (R Z5854 u60 60) u124 124),Z2220,Z2220⟩,⟨(R u113 Z2939 113),Z6955,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u84 Z969 84),(R Z4482 u103 103),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u93 Z1591 93),(R Z5534 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2338 45),Z6122,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3232 u64 64),(R Z7112 u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3591,(R Z7356 u116 116),(R u65 Z233 65)⟩,⟨Z1195,(R (R Z4723 u60 60) u124 124),Z1195,Z1195⟩,⟨Z1848,(R Z5682 u103 103),Z1848,Z1848⟩,⟨(R u49 Z2579 49),Z6484,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z492,Z3830,Z7636,Z492⟩,⟨Z1356,Z5211,Z1356,Z1356⟩,⟨(R u109 Z2122 109),(R (R Z5787 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2796,Z6820,Z2796,Z2796⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4243 u60 60) u124 124),(R Z7833 u116 116),(R u80 Z755 80)⟩,⟨(R u93 Z1489 93),Z5455,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2242,Z5886,Z2242,Z2242⟩,⟨Z2992,Z6985,Z2992,Z2992⟩⟩,⟨⟨(R (R u84 Z1038 84) u116 116),Z4536,(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨(R u128 (R u80 Z1648 80) 128),(R Z5565 u103 103),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u45 Z2386 45),Z6188,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u128 Z3310 128),Z7143,(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3393,Z7220,(R u1 Z36 1)⟩,⟨Z1114,Z4604,Z1114,Z1114⟩,⟨Z1752,Z5597,Z1752,Z1752⟩,⟨(R u49 Z2490 49),Z6280,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3649,Z7512,(R Z297 u72 72)⟩,⟨(R u84 Z1232 84),(R (R Z5112 u60 60) u124 124),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1943,Z5716,Z1943,Z1943⟩,⟨(R u49 Z2682 49),(R Z6580 u116 116),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z557,Z3880,(R Z7673 u116 116),Z557⟩,⟨Z1388,Z5258,Z1388,Z1388⟩,⟨Z2171,(R (R (R Z5820 u60 60) u103 103) u124 124),Z2171,Z2171⟩,⟨(R Z2837 u103 103),Z6889,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4359 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1510 29),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2301 45),Z6020,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3043,Z7046,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3464,Z7285,(R u65 Z68 65)⟩,⟨Z1143,(R (R (R Z4640 u60 60) u103 103) u124 124),Z1143,Z1143⟩,⟨Z1799,(R (R (R Z5629 u60 60) u103 103) u124 124),Z1799,Z1799⟩,⟨(R u113 Z2515 113),Z6392,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3738,(R Z7533 u116 116),(R u8 Z356 8)⟩,⟨Z1307,Z5156,Z1307,Z1307⟩,⟨(R u40 Z1983 40),Z5745,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2754,Z6676,Z2754,Z2754⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4158 u103 103),(R Z7699 u116 116),(R (R u12 Z586 12) u16 16)⟩,⟨Z1408,Z5299,Z1408,Z1408⟩,⟨Z2189,(R (R Z5840 u60 60) u124 124),Z2189,Z2189⟩,⟨(R u128 Z2875 128),Z6921,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨Z926,Z4434,Z926,Z926⟩,⟨(R u29 Z1557 29),(R (R Z5507 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2324 109),Z6076,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7089 u116 116),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3531,Z7334,(R u12 (R u8 Z152 8) 12)⟩,⟨Z1173,(R (R Z4700 u60 60) u124 124),Z1173,Z1173⟩,⟨Z1828,Z5658,Z1828,Z1828⟩,⟨(R u49 Z2532 49),Z6451,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3793,(R Z7572 u116 116),(R u65 Z447 65)⟩,⟨Z1343,(R (R Z5180 u60 60) u124 124),Z1343,Z1343⟩,⟨(R u40 (R u8 Z2046 8) 40),Z5769,(R u40 (R u8 Z2046 8) 40),(R u40 (R u8 Z2046 8) 40)⟩,⟨Z2778,Z6748,Z2778,Z2778⟩⟩,⟨⟨Z696,Z4211,Z7739,Z696⟩,⟨(R u29 Z1469 29),Z5433,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2229,(R (R Z5860 u60 60) u124 124),Z2229,Z2229⟩,⟨Z2953,Z6960,Z2953,Z2953⟩⟩,⟨⟨(R u84 Z1016 84),(R (R Z4502 u60 60) u124 124),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u93 Z1595 93),Z5541,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2358 109),Z6132,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u128 Z3246 128),Z7118,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u8 Z251 8),Z3613,Z7490,(R u8 Z251 8)⟩,⟨Z1199,Z5063,Z1199,Z1199⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z5690 u60 60) u124 124),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u49 Z2589 49),Z6500,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z504,Z3848,Z7640,Z504⟩,⟨Z1360,Z5220,Z1360,Z1360⟩,⟨Z2139,(R (R (R Z5793 u60 60) u103 103) u124 124),Z2139,Z2139⟩,⟨Z2803,Z6830,Z2803,Z2803⟩⟩,⟨⟨(R u80 Z759 80),Z4313,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1494 93),Z5462,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u12 Z2251 12),Z5958,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z2996 u124 124),Z6989,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z1042,(R (R Z4543 u60 60) u124 124),Z1042,Z1042⟩,⟨(R u128 (R u80 Z1652 80) 128),(R (R Z5574 u60 60) u124 124),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u45 Z2396 45),Z6208,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u128 Z3314 128),(R Z7159 u116 116),(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40546 ok40546)
