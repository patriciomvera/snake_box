import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s27904 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144003926019784732) (lf 57349) (lf 57349)) (node (lf 15772000427) (lf 891797947497889800) (lf 15772000427) (lf 15772000427)) (node (lf 8560226109437932765320) (lf 9003074038853966594068) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 8389566517)) (node (node (lf 145136138895364) (lf 95667980976156) (lf 145136138895364) (lf 145136138895364)) (node (lf 12953460909) (lf 1062934734143586324) (lf 12953460909) (lf 12953460909)) (node (lf 9003002017000365523092) (lf 891813893100847152) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17047716032)) (node (node (lf 117108525670533) (lf 13423263798) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953526455) (lf 1130533260654116912) (lf 12953526455) (lf 12953526455)) (lf 106994141370981130044981282) (lf 3408183)) (node (node (lf 303139) (lf 116558702444572) (lf 303139) (lf 303139)) (node (lf 17114325167) (lf 1130537662727225452) (lf 17114325167) (lf 17114325167)) (lf 16040960235) (lf 3408255))) (node (node (node (lf 1335435) (lf 107213927071788) (lf 1335435) (lf 1335435)) (node (lf 97318390243469) (lf 792718755963994124) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114947084) (lf 6494001601647080685604) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 140204310421719)) (node (node (lf 42334217805837) (lf 100066161770526) (lf 42334217805837) (lf 42334217805837)) (node (lf 11363716799950764785684) (lf 747687708499165220) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1007711) (lf 1044949475108126800) (lf 1007711) (lf 1007711)) (lf 3211529)) (node (node (lf 118208171532423) (lf 138551351017536) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056383) (lf 129754721378412) (lf 2056383) (lf 2056383)) (lf 7315726437) (lf 3342661)) (node (node (lf 12148056197) (lf 900818893063749676) (lf 12148056197) (lf 12148056197)) (node (lf 12953526449) (lf 1071957875511640072) (lf 12953526449) (lf 12953526449)) (lf 139104127590605) (lf 12080930868))) (node (node (node (lf 11074084997) (lf 98966986162228) (lf 11074084997) (lf 11074084997)) (node (lf 61026184060943) (lf 747682759824424974) (lf 61026184060943) (lf 61026184060943)) (node (lf 61028331806791) (lf 9076590807967389319204) (lf 61028331806791) (lf 61028331806791)) (lf 958569)) (node (node (lf 1171471) (lf 112161729380396) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759972) (lf 1107975678689460260) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1663131) (lf 8781713142954398154832) (lf 1663131) (lf 1663131)) (lf 3359007)) (node (node (lf 1302683) (lf 139651667968076) (lf 1302683) (lf 1302683)) (node (lf 4094009373) (lf 1098986071620747332) (lf 4094009373) (lf 4094009373)) (lf 15906676901) (lf 3359067)) (node (node (lf 8486322024707295297670) (lf 918829989012013102) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111747322053) (lf 6051198666989325418510) (lf 117111747322053) (lf 117111747322053)) (lf 110621361578709332567834670) (lf 1736867))) (node (node (node (lf 4764852231) (lf 1135019269370642508) (lf 4764852231) (lf 4764852231)) (node (lf 8781505959783715651726) (lf 1130537656418992142) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430150867) (lf 8781541981979301953572) (lf 14430150867) (lf 14430150867)) (lf 9335178535360133824700)) (node (node (lf 1543675923) (lf 15033810990) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669463) (lf 1130534359494672422) (lf 135802102669463) (lf 135802102669463)) (lf 6375989279) (lf 3309867)) (node (node (lf 86441664369572064459407374) (lf 1835120) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592287) (lf 1130531063778312272) (lf 4362592287) (lf 4362592287)) (lf 15638257863) (lf 3457393)) (node (node (lf 15637717129) (lf 112157702864972) (lf 15637717129) (lf 15637717129)) (node (lf 127007083520135) (lf 1071957875914293262) (lf 127007083520135) (lf 127007083520135)) (lf 62129856716849) (lf 17046986878)))) (node (node (node (node (lf 90119) (lf 810737553727979550) (lf 90119) (lf 90119)) (node (lf 8633859947400709554314) (lf 1062934733338279944) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1663051) (lf 6493992586751244533782) (lf 1663051) (lf 1663051)) (lf 139104664461525)) (node (node (lf 1138699) (lf 13423050780) (lf 1138699) (lf 1138699)) (node (lf 7717969971) (lf 738675561106538518) (lf 7717969971) (lf 7717969971)) (node (lf 135804116164759) (lf 1107986675215024176) (lf 135804116164759) (lf 135804116164759)) (lf 3162371)) (node (node (lf 954848892909928580) (lf 14362787894) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 499763) (lf 1130537658700693552) (lf 499763) (lf 499763)) (lf 1876163) (lf 3473723)) (node (node (lf 1351843) (lf 963864888860835870) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702576) (lf 1130537662861443182) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 16040943787) (lf 3539327))) (node (node (node (lf 1089541) (lf 107213927350316) (lf 1089541) (lf 1089541)) (node (lf 130304812884133) (lf 891797947766325260) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323589) (lf 7674593222366639472676) (lf 130306155323589) (lf 130306155323589)) (lf 140204310323383)) (node (node (lf 112710479093899) (lf 10603839518) (lf 112710479093899) (lf 112710479093899)) (node (lf 99517816152213) (lf 138001058660388) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810643) (lf 1107999869891428432) (lf 1810643) (lf 1810643)) (lf 3178765)) (node (node (lf 963857191810515078) (lf 1736904) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1400987) (lf 134152767889524) (lf 1400987) (lf 1400987)) (lf 7852630117) (lf 3293511)) (node (node (lf 1368103) (lf 116561655726124) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 9076861008551869251592) (lf 581699) (lf 581699)) (lf 1135037413930598604) (lf 12886237248))) (node (node (node (lf 13221601413) (lf 1144014371850010678) (lf 13221601413) (lf 13221601413)) (node (lf 61026049777679) (lf 138001058480142) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929465414) (lf 1044936279626416164) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2072827)) (node (node (lf 9961593097067773902854) (lf 15033794604) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 9002857885867424645268) (lf 138001058676774) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8389369885) (lf 9076870070726705397868) (lf 8389369885) (lf 8389369885)) (lf 3490079)) (node (node (lf 10478020865789331144716) (lf 917582) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953559213) (lf 936857584546742342) (lf 12953559213) (lf 12953559213)) (lf 1892455) (lf 3162467)) (node (node (lf 15637733541) (lf 918844287226576948) (lf 15637733541) (lf 15637733541)) (node (lf 117111478853765) (lf 828752500919402510) (lf 117111478853765) (lf 117111478853765)) (lf 140203773452463) (lf 1753251))) (node (node (node (lf 9597689991) (lf 138551552344142) (lf 9597689991) (lf 9597689991)) (node (lf 35737416622125) (lf 747682760227078164) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430134419) (lf 8707800041680603316260) (lf 14430134419) (lf 14430134419)) (lf 14093884496544902398014)) (node (node (lf 12013723795) (lf 100067638165556) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 1130538757541249062) (lf 105015642742935) (lf 105015642742935)) (lf 15101321375) (lf 3359023)) (node (node (lf 14966579343) (lf 17046683760) (lf 14966579343) (lf 14966579343)) (node (lf 8523341879) (lf 1130534362313244752) (lf 8523341879) (lf 8523341879)) (lf 16040911015) (lf 3449251)) (node (node (lf 15637880969) (lf 129752774959212) (lf 15637880969) (lf 15637880969)) (node (lf 114912455614661) (lf 6493992585651732906004) (lf 114912455614661) (lf 114912455614661)) (lf 62129454063665) (lf 783715955829489692)))) (node (node (node (node (lf 1204357) (lf 1144003926154002462) (lf 1204357) (lf 1204357)) (node (lf 59926672416805) (lf 1107970729612066824) (lf 59926672416805) (lf 59926672416805)) (node (lf 15772246155) (lf 7674584207470803320854) (lf 15772246155) (lf 15772246155)) (lf 1135041812513980628)) (node (node (lf 11476770955) (lf 14362574876) (lf 11476770955) (lf 11476770955)) (node (lf 12282388627) (lf 882790749182656534) (lf 12282388627) (lf 12282388627)) (node (lf 135804116066455) (lf 8707908134668730171440) (lf 135804116066455) (lf 135804116066455)) (lf 3227907)) (node (node (lf 1237015) (lf 139650191573046) (lf 1237015) (lf 1237015)) (node (lf 1564861) (lf 108864000450630) (lf 1564861) (lf 1564861)) (lf 1892547) (lf 3440961)) (node (node (lf 1351717) (lf 109961766617118) (lf 1351717) (lf 1351717)) (node (lf 175926223011888) (lf 828743704423596040) (lf 175926223011888) (lf 175926223011888)) (lf 68727060930667) (lf 10940039198))) (node (node (node (lf 4630585349) (lf 918841538044854318) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488486564) (lf 1062934733606715404) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121509793800333) (lf 9076545771971115532324) (lf 121509793800333) (lf 121509793800333)) (lf 1144050111280365750)) (node (node (lf 112711552835717) (lf 10604118046) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702859493557) (lf 936838892849070116) (lf 134702859493557) (lf 134702859493557)) (node (lf 1827027) (lf 1108013064030961768) (lf 1827027) (lf 1827027)) (lf 3162383)) (node (node (lf 1543675913) (lf 16913072252) (lf 1543675913) (lf 1543675913)) (node (lf 1548349) (lf 891820488761327684) (lf 1548349) (lf 1548349)) (lf 7852564517) (lf 3457357)) (node (node (lf 10847144912192639614982) (lf 117659287535660) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1630403) (lf 8560027917512914272268) (lf 1630403) (lf 1630403)) (lf 9298226494919463764140) (lf 1638467))) (node (node (node (lf 7231862348606289805445) (lf 1135012670153392192) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 96218744414351) (lf 1130512367651176462) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843434573) (lf 1107986674409717796) (lf 62127843434573) (lf 62127843434573)) (lf 2072701)) (node (node (lf 96217938911371) (lf 98967723868206) (lf 96217938911371) (lf 96217938911371)) (node (lf 11437512784544503578662) (lf 1130512369261789222) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15101304989) (lf 3309861)) (node (node (lf 12684861589) (lf 1835220) (lf 12684861589) (lf 12684861589)) (node (lf 12685058205) (lf 1062958374113345606) (lf 12685058205) (lf 12685058205)) (lf 7047274535) (lf 3342697)) (node (node (lf 12416508041) (lf 98963563331636) (lf 12416508041) (lf 12416508041)) (node (lf 8412634141899923931268) (lf 8560027918612425900046) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 139654017663150) (lf 1835075))) (node (node (node (lf 10134610055) (lf 14362632304) (lf 10134610055) (lf 10134610055)) (node (lf 1369129474381430828) (lf 1130500273425743892) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 117112149942421) (lf 8781695104366632828964) (lf 117112149942421) (lf 117112149942421)) (lf 17114718431)) (node (node (lf 1220629) (lf 12080234548) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 1130511270421233712) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1843423) (lf 3178801)) (node (node (lf 15100797085) (lf 900814493943431196) (lf 15100797085) (lf 15100797085)) (node (lf 12953575607) (lf 1071984265065775208) (lf 12953575607) (lf 12953575607)) (lf 9076870068535266164902) (lf 3391869)) (node (node (lf 1044936279761125512) (lf 698140414741495816) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 114912455614601) (lf 8560027921910960783380) (lf 114912455614601) (lf 114912455614601)) (lf 16577896691) (lf 109964250284060)))) (node (node (node (node (lf 1204359) (lf 819749701120606252) (lf 1204359) (lf 1204359)) (node (lf 90673421238059478307651596) (lf 738675560435449868) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388872717) (lf 8560226081394077073430) (lf 44535388872717) (lf 44535388872717)) (lf 9298262528114529304756)) (node (node (lf 7453250302387237781643) (lf 139648446742556) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1482805) (lf 1130531059885998102) (lf 1482805) (lf 1482805)) (node (lf 1108003719927611542) (lf 9076870037741356564528) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3482023)) (node (node (lf 100615985488019) (lf 14228652096) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056381) (lf 114361558327376) (lf 2056381) (lf 2056381)) (lf 1925283) (lf 3178821)) (node (node (lf 10773348927598900822020) (lf 1144024267119116318) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953559225) (lf 7674584199774221926408) (lf 12953559225) (lf 12953559225)) (lf 68726792233005) (lf 13087637548))) (node (node (node (lf 4630683653) (lf 819754099167117364) (lf 4630683653) (lf 4630683653)) (node (lf 8707709976289488437388) (lf 1098963530625744908) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707800064226900869260) (lf 7674638258362913259556) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 9372058511608756486326)) (node (node (lf 918828891447050372) (lf 98967589650476) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915996881045) (lf 1130533259848810532) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728715) (lf 9076861041537218084932) (lf 1728715) (lf 1728715)) (lf 3440925)) (node (node (lf 1269787) (lf 14362968140) (lf 1269787) (lf 1269787)) (node (lf 8389140541) (lf 1130531062973005892) (lf 8389140541) (lf 8389140541)) (lf 15638241477) (lf 3539279)) (node (node (lf 12282290311) (lf 109962840358958) (lf 12282290311) (lf 12282290311)) (node (lf 1459221259950268482) (lf 936849886958714892) (lf 1459221259950268482) (lf 1459221259950268482)) (lf 69826572574767) (lf 13690830915))) (node (node (node (lf 2617319431) (lf 112161125417036) (lf 2617319431) (lf 2617319431)) (node (lf 131403384938639) (lf 1062934733740933134) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027423944) (lf 9002893903664964468772) (lf 14027423944) (lf 14027423944)) (lf 114852565098911132447113276)) (node (node (lf 95667109314694) (lf 112161863598126) (lf 95667109314694) (lf 95667109314694)) (node (lf 105015777091735) (lf 1130531060959739942) (lf 105015777091735) (lf 105015777091735)) (lf 16980353229) (lf 3227943)) (node (node (lf 10551816850382935736334) (lf 1835222) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 16980091037) (lf 1098987171132375110) (lf 16980091037) (lf 16980091037)) (lf 7986798631) (lf 3244399)) (node (node (lf 11879620745) (lf 138551887888462) (lf 11879620745) (lf 11879620745)) (node (lf 12027736546106338197510) (lf 828759097989267470) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 62129856946257) (lf 1597552))) (node (node (node (lf 13355901063) (lf 1144052854756982908) (lf 13355901063) (lf 13355901063)) (node (lf 1369155863667154988) (lf 891797948303196180) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1098999269653364932) (lf 828759099599880230) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 17114833089)) (node (node (lf 99516339626131) (lf 12080513076) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651826838) (lf 1130517867491098672) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 876645) (lf 3375413)) (node (node (lf 15033680028) (lf 116561655595036) (lf 15033680028) (lf 15033680028)) (node (lf 12819292335) (lf 1130538761970434152) (lf 12819292335) (lf 12819292335)) (lf 15638241481) (lf 3506557)) (node (node (lf 3154485291) (lf 792718755695558664) (lf 3154485291) (lf 3154485291)) (node (lf 128106595131529) (lf 1062950677062189076) (lf 128106595131529) (lf 128106595131529)) (lf 16577880243) (lf 116558702075932))))) (node (node (node (node (node (lf 90117) (lf 1144000075715338268) (lf 90117) (lf 90117)) (node (lf 11745452171) (lf 936833943771676680) (lf 11745452171) (lf 11745452171)) (node (lf 1044945627757707400) (lf 9076861015148939018260) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 139104664576213)) (node (node (lf 13490004103) (lf 98966515908636) (lf 13490004103) (lf 13490004103)) (node (lf 105564995961004) (lf 1071941933398343700) (lf 105564995961004) (lf 105564995961004)) (node (lf 1098999269653250196) (lf 936849889374634032) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 139654889996480)) (node (node (lf 117110136348821) (lf 112162400469046) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526453) (lf 1071953478740197424) (lf 12953526453) (lf 12953526453)) (lf 1892581) (lf 3424567)) (node (node (lf 319523) (lf 123155772211228) (lf 319523) (lf 319523)) (node (lf 17114325151) (lf 1108015261108060268) (lf 17114325151) (lf 17114325151)) (lf 15906726091) (lf 3441023))) (node (node (node (lf 1597579) (lf 116559776604204) (lf 1597579) (lf 1597579)) (node (lf 130304007577765) (lf 1130500272888872972) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886871749) (lf 828753601907441700) (lf 130305886871749) (lf 130305886871749)) (lf 140204310421687)) (node (node (lf 9887652997285959254020) (lf 105563719991326) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11363716799950764670996) (lf 792723704772952100) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 778267) (lf 1062963873617641552) (lf 778267) (lf 778267)) (lf 3227913)) (node (node (lf 118209782210711) (lf 139650862661696) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466539) (lf 138004548485228) (lf 1466539) (lf 1466539)) (lf 7852597349) (lf 3162439)) (node (node (lf 15369412773) (lf 7527082324569524437036) (lf 15369412773) (lf 15369412773)) (node (lf 1581241) (lf 8560226073697495678984) (lf 1581241) (lf 1581241)) (lf 139104127590573) (lf 12080144436))) (node (node (node (lf 13221568645) (lf 1144013269854871604) (lf 13221568645) (lf 13221568645)) (node (lf 25841409253391) (lf 1130494775464869902) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523106831) (lf 882806693040783396) (lf 44535523106831) (lf 44535523106831)) (lf 206716105818216)) (node (node (lf 43432789794827) (lf 11543363628) (lf 43432789794827) (lf 43432789794827)) (node (lf 9002857885867424759956) (lf 792724804284579878) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9224371956932425629850) (lf 9076861048134287851600) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3408159)) (node (node (lf 1269907) (lf 1736782) (lf 1269907) (lf 1269907)) (node (lf 8389107757) (lf 1130537660042870852) (lf 8389107757) (lf 8389107757)) (lf 16443547845) (lf 3391835)) (node (node (lf 11879637157) (lf 116559910125614) (lf 11879637157) (lf 11879637157)) (node (lf 125907840344261) (lf 6051207674188580175886) (lf 125907840344261) (lf 125907840344261)) (lf 110620845065368920025317422) (lf 1736771))) (node (node (node (lf 2617434119) (lf 15033983054) (lf 2617434119) (lf 2617434119)) (node (lf 8781505959783715618958) (lf 1107970730014720014) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16309199059) (lf 9002902910864219226148) (lf 16309199059) (lf 16309199059)) (lf 2089087)) (node (node (lf 10134659219) (lf 11677859886) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 1098969578946330662) (lf 100617327796375) (lf 100617327796375)) (lf 8523603999) (lf 3375405)) (node (node (lf 10671546511) (lf 16913268860) (lf 10671546511) (lf 10671546511)) (node (lf 8523358271) (lf 1062963871671484496) (lf 8523358271) (lf 8523358271)) (lf 15638257831) (lf 3482023)) (node (node (lf 12416589961) (lf 15034138836) (lf 12416589961) (lf 12416589961)) (node (lf 1035937878814244998) (lf 8781587005880947834894) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 62129722695761) (lf 17046683715)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819744752982736926) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 1071941932593037320) (lf 1417261) (lf 1417261)) (node (lf 5302231115) (lf 828752501456273430) (lf 5302231115) (lf 5302231115)) (lf 139104664461493)) (node (node (lf 1006739467) (lf 112160655638556) (lf 1006739467) (lf 1006739467)) (node (lf 12282405043) (lf 747682760361295894) (lf 12282405043) (lf 12282405043)) (node (lf 135804653068487) (lf 8560226095687728234544) (lf 135804653068487) (lf 135804653068487)) (lf 3187075)) (node (node (lf 954862087519248530) (lf 15033876534) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 516139) (lf 1107982275759226928) (lf 516139) (lf 516139)) (lf 1876131) (lf 3350935)) (node (node (lf 1368227) (lf 900815593589293086) (lf 1368227) (lf 1368227)) (node (lf 175926223028284) (lf 1108016360619688046) (lf 175926223028284) (lf 175926223028284)) (lf 15772246187) (lf 10940022812))) (node (node (node (lf 872488965) (lf 1135001675037114412) (lf 872488965) (lf 872488965)) (node (lf 130303739076749) (lf 936833944040112140) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 8560036937906308562980) (lf 114912724033677) (lf 114912724033677)) (lf 140204310192311)) (node (node (lf 112711552835723) (lf 14228373534) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702322573477) (lf 882795697320525860) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810635) (lf 1062977067757174888) (lf 1810635) (lf 1810635)) (lf 3195149)) (node (node (lf 963870386419851410) (lf 1753288) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 2056363) (lf 138005085356148) (lf 2056363) (lf 2056363)) (lf 7315693637) (lf 3342663)) (node (node (lf 10846928735012479320070) (lf 1135017068803883052) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 614467) (lf 6493920523659648335884) (lf 614467) (lf 614467)) (lf 1135037413930598572) (lf 12885450816))) (node (node (node (lf 11074183301) (lf 1144014369366499382) (lf 11074183301) (lf 11074183301)) (node (lf 91277957943850287122169870) (lf 882790748645785614) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644900102929465358) (lf 1062950678135930916) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2089211)) (node (node (lf 9961593105863866925062) (lf 11543642156) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1499191) (lf 882796796832153638) (lf 1499191) (lf 1499191)) (node (lf 15101305045) (lf 9076897092324469669996) (lf 15101305045) (lf 15101305045)) (lf 3178789)) (node (node (lf 10478164998020038606868) (lf 16912449614) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953559197) (lf 1130517868967493702) (lf 12953559197) (lf 12953559197)) (lf 7449944167) (lf 3178857)) (node (node (lf 12416589991) (lf 116561655791668) (lf 12416589991) (lf 12416589991)) (node (lf 125908377247941) (lf 7231862345302922264590) (lf 125908377247941) (lf 125908377247941)) (lf 139654017663206) (lf 1753155))) (node (node (node (lf 10134560903) (lf 139646433083459) (lf 10134560903) (lf 10134560903)) (node (lf 62125695688749) (lf 1130494775867523092) (lf 62125695688749) (lf 62125695688749)) (node (lf 16309182611) (lf 8781587017975575740452) (lf 16309182611) (lf 16309182611)) (lf 14093884496544365527102)) (node (node (lf 14161207443) (lf 105565196386356) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322663) (lf 101166882185264) (lf 135802505322663) (lf 135802505322663)) (lf 17114587351) (lf 3457327)) (node (node (lf 14966841503) (lf 139654889193596) (lf 14966841503) (lf 14966841503)) (node (lf 4228243487) (lf 1130537660848177232) (lf 4228243487) (lf 4228243487)) (lf 16577781959) (lf 3187075)) (node (node (lf 828759099600830600) (lf 130852286586990) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 128106595147973) (lf 828752501322055700) (lf 128106595147973) (lf 128106595147973)) (lf 13577312605488510992464) (lf 878297595318222876)))) (node (node (node (node (lf 1335429) (lf 783720904101576748) (lf 1335429) (lf 1335429)) (node (lf 59926672416781) (lf 698136016963354636) (lf 59926672416781) (lf 59926672416781)) (node (lf 1053954476615417994) (lf 8560027923010472411158) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 1135041812513980596)) (node (node (lf 13624254603) (lf 15033663516) (lf 13624254603) (lf 13624254603)) (node (lf 16308953267) (lf 891797948437413910) (lf 16308953267) (lf 16308953267)) (node (lf 1108007568553951430) (lf 8781695110963702595632) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3326211)) (node (node (lf 2080563219) (lf 13423345728) (lf 2080563219) (lf 2080563219)) (node (lf 1548467) (lf 138001998348358) (lf 1548467) (lf 1548467)) (lf 1892515) (lf 3473729)) (node (node (lf 10773132750418740527108) (lf 116561655611422) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953575609) (lf 9002677715489687502856) (lf 12953575609) (lf 12953575609)) (lf 68727060930637) (lf 10603749406))) (node (node (node (lf 1409392645) (lf 107214061289518) (lf 1409392645) (lf 1409392645)) (node (lf 8707655931444491223180) (lf 1130533258238197772) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 828759099465662500) (lf 130305886822541) (lf 130305886822541)) (lf 1144050111280234678)) (node (node (lf 112711552966797) (lf 138549069316126) (lf 112711552966797) (lf 112711552966797)) (node (lf 101716973625493) (lf 1130517866685792292) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827019) (lf 1071986466035187820) (lf 1827019) (lf 1827019)) (lf 3244303)) (node (node (lf 188437) (lf 17047289982) (lf 188437) (lf 188437)) (node (lf 4362575925) (lf 1130512371275055172) (lf 4362575925) (lf 4362575925)) (lf 6778560549) (lf 3490125)) (node (node (lf 12282355879) (lf 94565516820524) (lf 12282355879) (lf 12282355879)) (node (lf 1663171) (lf 9002749775282748817420) (lf 1663171) (lf 1663171)) (lf 1135037413527748780) (lf 1638595))) (node (node (node (lf 1105927) (lf 13423108174) (lf 1105927) (lf 1105927)) (node (lf 131403384971431) (lf 936833944174329870) (lf 131403384971431) (lf 131403384971431)) (node (lf 1513271052884099148) (lf 7674728330355460833316) (lf 1513271052884099148) (lf 1513271052884099148)) (lf 14020088513050675347516)) (node (node (lf 96217938911367) (lf 100067235512366) (lf 96217938911367) (lf 96217938911367)) (node (lf 11437512784544503578646) (lf 936839992360697894) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 14832804045) (lf 3326245)) (node (node (lf 14832345229) (lf 1736816) (lf 14832345229) (lf 14832345229)) (node (lf 16980091061) (lf 1130533262130511942) (lf 16980091061) (lf 16980091061)) (lf 7449927751) (lf 3244397)) (node (node (lf 15637880999) (lf 1135023667215827008) (lf 15637880999) (lf 15637880999)) (node (lf 8412670170696942895236) (lf 8781388847497343172622) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 139654017630382) (lf 1835203))) (node (node (node (lf 11208351879) (lf 138552827732092) (lf 11208351879) (lf 11208351879)) (node (lf 11216124835161333678124) (lf 101165472841748) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 134705007206597) (lf 9003056033251550101540) (lf 134705007206597) (lf 134705007206597)) (lf 17114718399)) (node (node (lf 1946329107) (lf 14228553780) (lf 1946329107) (lf 1946329107)) (node (lf 9076653869361651925158) (lf 891809493645049904) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1843421) (lf 3211569)) (node (node (lf 15101075615) (lf 7527046286976412385308) (lf 15101075615) (lf 15101075615)) (node (lf 12953575599) (lf 1130534363923857512) (lf 12953575599) (lf 12953575599)) (lf 1908841) (lf 3416479)) (node (node (lf 1044936280432230536) (lf 738675560167014408) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 128106595147913) (lf 9002749779680795328532) (lf 128106595147913) (lf 128106595147913)) (lf 16443662547) (lf 89620667285532)))) (node (node (node (node (lf 1335431) (lf 918828892922937388) (lf 1335431) (lf 1335431)) (node (lf 90673421238057828838834188) (lf 1130493675819008012) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928820162573) (lf 8707800033984021921814) (lf 59928820162573) (lf 59928820162573)) (lf 1135041811574325428)) (node (node (lf 1155085) (lf 94568603549726) (lf 1155085) (lf 1155085)) (node (lf 64324987412517) (lf 1062934734277804054) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108007568553853078) (lf 936856486981271620) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3514795)) (node (node (lf 118208171532435) (lf 14362869824) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564851) (lf 138002669437008) (lf 1564851) (lf 1564851)) (lf 1990819) (lf 3195205)) (node (node (lf 12148121765) (lf 900815594528817196) (lf 12148121765) (lf 12148121765)) (node (lf 12953559217) (lf 882806691161735176) (lf 12953559217) (lf 12953559217)) (lf 110016382146554406048989228) (lf 11678277678))) (node (node (node (lf 4630814725) (lf 864790095440904244) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 1107970729880502284) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132620) (lf 8560081973902582349860) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7986913385)) (node (node (lf 918828892453707914) (lf 100067101294636) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 134702859460757) (lf 1071946881670430756) (lf 134702859460757) (lf 134702859460757)) (node (lf 2056403) (lf 9076861042636729712710) (lf 2056403) (lf 2056403)) (lf 3473693)) (node (node (lf 237595) (lf 15034056780) (lf 237595) (lf 237595)) (node (lf 4094074925) (lf 1062957274601717828) (lf 4094074925) (lf 4094074925)) (lf 15638241445) (lf 3178833)) (node (node (lf 15503515783) (lf 117661167370286) (lf 15503515783) (lf 15503515783)) (node (lf 1459208065340948484) (lf 1062950676525318156) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 62129856700463) (lf 13691805772))) (node (node (node (lf 4764803079) (lf 123158994116684) (lf 4764803079) (lf 4764803079)) (node (lf 7010555477762724118670) (lf 1071941932995690510) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15034097868) (lf 9076680879959936892964) (lf 15034097868) (lf 15034097868)) (lf 16980549869)) (node (node (lf 95668115988618) (lf 11677581358) (lf 95668115988618) (lf 95668115988618)) (node (lf 135802505339063) (lf 1062940781927301158) (lf 135802505339063) (lf 135802505339063)) (lf 14832738461) (lf 3309863)) (node (node (lf 10551960965571011592206) (lf 1753200) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9298023808193998979228) (lf 1130537660177088582) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 6912794663) (lf 3342703)) (node (node (lf 15637815461) (lf 139652205445246) (lf 15637815461) (lf 15637815461)) (node (lf 1468229558381068294) (lf 7231916388498450808846) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 62129856946225) (lf 16912769148))) (node (node (node (lf 13356032135) (lf 1144052856904466556) (lf 13356032135) (lf 13356032135)) (node (lf 11879702701) (lf 936833944576983060) (lf 11879702701) (lf 11879702701)) (node (lf 990909030104334484) (lf 8560181054193896308774) (lf 990909030104334484) (lf 990909030104334484)) (lf 17114603713)) (node (node (lf 117108525670547) (lf 138550545711156) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 1044931880975925296) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 827459) (lf 3391797)) (node (node (lf 123158188507292) (lf 1135017067730141212) (lf 123158188507292) (lf 123158188507292)) (node (lf 12819292319) (lf 1071986464089030764) (lf 12819292319) (lf 12819292319)) (lf 128108541542600) (lf 3539325)) (node (node (lf 90068884478223274941366282) (lf 101165472743432) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107132035209) (lf 1071957876316946452) (lf 128107132035209) (lf 128107132035209)) (lf 16309182643) (lf 117658213703708))))) (node (node (node (node (node (lf 286725) (lf 774708756708950046) (lf 286725) (lf 286725)) (node (lf 15772016811) (lf 1044920334828765192) (lf 15772016811) (lf 15772016811)) (node (lf 1044949476249747592) (lf 9076897043945958047764) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 139104664576181)) (node (node (lf 13490004101) (lf 100066027552796) (lf 13490004101) (lf 13490004101)) (node (lf 1466419) (lf 1130534358286712852) (lf 1466419) (lf 1466419)) (node (lf 135804116164807) (lf 1044936280431722544) (lf 135804116164807) (lf 135804116164807)) (lf 17047486656)) (node (node (lf 117110136283269) (lf 12214452278) (lf 117110136283269) (lf 117110136283269)) (node (lf 105565532897460) (lf 1130534360165761072) (lf 105565532897460) (lf 105565532897460)) (lf 1925349) (lf 3359035)) (node (node (lf 352291) (lf 6420241643651337650206) (lf 352291) (lf 352291)) (node (lf 1581121) (lf 1130538762238869612) (lf 1581121) (lf 1581121)) (lf 15906726059) (lf 3473791))) (node (node (node (lf 1335443) (lf 117659288231980) (lf 1335443) (lf 1335443)) (node (lf 130304007577741) (lf 101165472776204) (lf 130304007577741) (lf 130304007577741)) (node (lf 112713566560397) (lf 7231871364596804927524) (lf 112713566560397) (lf 112713566560397)) (lf 135805995245751)) (node (node (lf 9887797121270128132100) (lf 13423067166) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 101716973740197) (lf 1130500274499485732) (lf 101716973740197) (lf 101716973740197)) (node (lf 104576584825608356753915930) (lf 1071971072872398928) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3293449)) (node (node (lf 118209782145159) (lf 13691846732) (lf 118209782145159) (lf 118209782145159)) (node (lf 1466523) (lf 130854233006190) (lf 1466523) (lf 1466523)) (lf 7047258181) (lf 3211591)) (node (node (lf 99517413499013) (lf 954862088592195628) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581233) (lf 8707800026287440527368) (lf 1581233) (lf 1581233)) (lf 130307497500845) (lf 12215148598))) (node (node (node (lf 10000375941) (lf 100066497790006) (lf 10000375941) (lf 10000375941)) (node (lf 61026049810471) (lf 792718756098211854) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028331806735) (lf 891813892295540772) (lf 61028331806735) (lf 61028331806735)) (lf 1024123)) (node (node (lf 43433863667727) (lf 14228488236) (lf 43433863667727) (lf 43433863667727)) (node (lf 9002839869819446395028) (lf 1130500274633703462) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8389369933) (lf 8781713156148537688168) (lf 8389369933) (lf 8389369933)) (lf 3440927)) (node (node (lf 1269899) (lf 1753166) (lf 1269899) (lf 1269899)) (node (lf 8389107741) (lf 1107993270875504708) (lf 8389107741) (lf 8389107741)) (lf 16443547813) (lf 3318163)) (node (node (lf 12416508069) (lf 117659421753390) (lf 12416508069) (lf 12416508069)) (node (lf 112713432342661) (lf 6125057700878335901710) (lf 112713432342661) (lf 112713432342661)) (lf 110621361578709332299202606) (lf 1736899))) (node (node (node (lf 4764917767) (lf 13087146062) (lf 4764917767) (lf 4764917767)) (node (lf 8781505959233624260750) (lf 698140415546802196) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295916691) (lf 9076689887159191650340) (lf 14295916691) (lf 14295916691)) (lf 14093884496544902529118)) (node (node (lf 12013707411) (lf 138550143057966) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418983) (lf 1130537658029604902) (lf 135801968418983) (lf 135801968418983)) (lf 15101321431) (lf 3391789)) (node (node (lf 12819095703) (lf 17047486590) (lf 12819095703) (lf 12819095703)) (node (lf 4228309039) (lf 1130533262801600592) (lf 4228309039) (lf 4228309039)) (lf 16577847527) (lf 3252619)) (node (node (lf 15637881009) (lf 85221278965768) (lf 15637881009) (lf 15637881009)) (node (lf 8486466154191170060422) (lf 9076861011850404134926) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 62129722695729) (lf 734173611149213724)))) (node (node (node (node (lf 1106053) (lf 109962102816798) (lf 1106053) (lf 1106053)) (node (lf 24741897609229) (lf 1098963530357309448) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772262603) (lf 7231862349700968775702) (lf 15772262603) (lf 15772262603)) (lf 139104664330421)) (node (node (lf 2885787659) (lf 10469621788) (lf 2885787659) (lf 2885787659)) (node (lf 12148170899) (lf 792718756635082774) (lf 12148170899) (lf 12148170899)) (node (lf 122609976533143) (lf 8707800048277673082928) (lf 122609976533143) (lf 122609976533143)) (lf 3195139)) (node (node (lf 954862087049461892) (lf 12214730806) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 417835) (lf 107764488822852) (lf 417835) (lf 417835)) (lf 1925351) (lf 3375425)) (node (node (lf 1400995) (lf 900818892124225566) (lf 1400995) (lf 1400995)) (node (lf 1441187619047702576) (lf 1130538762373087342) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 9224444023324234301610) (lf 10469531676))) (node (node (node (lf 1409359877) (lf 109962841055278) (lf 1409359877) (lf 1409359877)) (node (lf 130304812884109) (lf 1044920335097200652) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323533) (lf 8781397866791225835556) (lf 130306155323533) (lf 130306155323533)) (lf 135805189939383)) (node (node (lf 95118293049477) (lf 14362591262) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702322573461) (lf 891802896575283236) (lf 134702322573461) (lf 134702322573461)) (node (lf 2056413) (lf 1071984267011932264) (lf 2056413) (lf 2056413)) (lf 3244301)) (node (node (lf 963870385950048390) (lf 1835208) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056347) (lf 135252279517302) (lf 2056347) (lf 2056347)) (lf 7315693605) (lf 3375437)) (node (node (lf 10847144912193109418018) (lf 954875282731925548) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 680003) (lf 828752500785184780) (lf 680003) (lf 680003)) (lf 1067481769849749676) (lf 1638435))) (node (node (node (lf 13221666949) (lf 116561117995072) (lf 13221666949) (lf 13221666949)) (node (lf 97318524477583) (lf 1130511268139532302) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364644899552838074382) (lf 1071957877390688292) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 2056435)) (node (node (lf 9961593105864873598986) (lf 138550008840236) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 65424633159703) (lf 1130511269750145062) (lf 65424633159703) (lf 65424633159703)) (lf 15101305037) (lf 3195173)) (node (node (lf 10478164998020038606860) (lf 17046683726) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 16980123837) (lf 1044943975603830854) (lf 16980123837) (lf 16980123837)) (lf 7986815079) (lf 3211625)) (node (node (lf 11879637129) (lf 117661167419444) (lf 11879637129) (lf 11879637129)) (node (lf 117111747289221) (lf 7305649321597894688782) (lf 117111747289221) (lf 117111747289221)) (lf 1144045712696983726) (lf 1753283))) (node (node (node (lf 11208302727) (lf 14228414576) (lf 11208302727) (lf 11208302727)) (node (lf 62126769446959) (lf 792718756500865044) (lf 62126769446959) (lf 62126769446959)) (node (lf 8929188018558074372242) (lf 9002947946860493013028) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 17114783983)) (node (node (lf 14161436819) (lf 13423247412) (lf 14161436819) (lf 14161436819)) (node (lf 135802505322647) (lf 138001058758704) (lf 135802505322647) (lf 135802505322647)) (lf 14967038111) (lf 3506479)) (node (node (lf 8191210140077751713934) (lf 711654510547943452) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341871) (lf 1130538760359821392) (lf 8523341871) (lf 8523341871)) (lf 16577781927) (lf 3219847)) (node (node (lf 1044936280432230564) (lf 698134917183275016) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 110514274869385) (lf 7305649324896429572116) (lf 110514274869385) (lf 110514274869385)) (lf 13577312605488510795824) (lf 864780749122306076)))) (node (node (node (node (lf 1597573) (lf 878297596391964716) (lf 1597573) (lf 1597573)) (node (lf 59926403915789) (lf 698139315498287116) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 936849887629803542) (lf 1679437) (lf 1679437)) (lf 1135041812513849524)) (node (node (lf 13624270987) (lf 10469900316) (lf 13624270987) (lf 13624270987)) (node (lf 16308920467) (lf 936833944711200790) (lf 16308920467) (lf 16308920467)) (node (lf 999917328870719638) (lf 8781713125362212110384) (lf 999917328870719638) (lf 999917328870719638)) (lf 3350935)) (node (node (lf 3691241495) (lf 112163071557696) (lf 3691241495) (lf 3691241495)) (node (lf 1548459) (lf 114361557975067) (lf 1548459) (lf 1548459)) (lf 1990891) (lf 3522881)) (node (node (lf 10773348927599370608674) (lf 109961766895646) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12953575601) (lf 828744803935240200) (lf 12953575601) (lf 12953575601)) (lf 68727060930605) (lf 11544059948))) (node (node (node (lf 2483134469) (lf 107214061568046) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488486540) (lf 1071941932861472780) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898132676) (lf 7231916400593078714404) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1112522164304265398)) (node (node (lf 774704907278172292) (lf 139648580960286) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 134702591025317) (lf 1044925283906158628) (lf 134702591025317) (lf 134702591025317)) (node (lf 2056415) (lf 1108015263054217324) (lf 2056415) (lf 2056415)) (lf 3375389)) (node (node (lf 188425) (lf 13690847308) (lf 188425) (lf 188425)) (node (lf 4362575917) (lf 936856485035114564) (lf 4362575917) (lf 4362575917)) (lf 15906709733) (lf 3359055)) (node (node (lf 11745419399) (lf 1135024765385277484) (lf 11745419399) (lf 11745419399)) (node (lf 1728707) (lf 9002803818478277361676) (lf 1728707) (lf 1728707)) (lf 1957999) (lf 13690830883))) (node (node (node (lf 1006706695) (lf 138551888470140) (lf 1006706695) (lf 1006706695)) (node (lf 105015105872015) (lf 1044920335231418382) (lf 105015105872015) (lf 105015105872015)) (node (lf 184725470322766) (lf 8560172045895129923620) (lf 184725470322766) (lf 184725470322766)) (lf 14020088513050675216444)) (node (node (lf 783713206178758790) (lf 105564793733166) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101717107957911) (lf 1130517866820010022) (lf 101717107957911) (lf 101717107957911)) (lf 16980353237) (lf 3162407)) (node (node (lf 8117414155484147122316) (lf 16913170556) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12684992669) (lf 1071965573368102982) (lf 12684992669) (lf 12684992669)) (lf 7449927719) (lf 3309933)) (node (node (lf 15637733513) (lf 116561924390988) (lf 15637733513) (lf 15637733513)) (node (lf 8412670172895966150788) (lf 9002749776382260445198) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1144045712696983726) (lf 1335408))) (node (node (node (lf 13355835527) (lf 138549404860528) (lf 13355835527) (lf 13355835527)) (node (lf 1369155862660497452) (lf 138001058529300) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 121510330671253) (lf 9076843009546522525732) (lf 121510330671253) (lf 121510330671253)) (lf 9408965512754617893054)) (node (node (lf 29139004465171) (lf 14362771508) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651925142) (lf 1130512369932877872) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1843409) (lf 3244337)) (node (node (lf 15101075613) (lf 954857689471877148) (lf 15101075613) (lf 15101075613)) (node (lf 12953575583) (lf 1099005862830047336) (lf 12953575583) (lf 12953575583)) (lf 1621357445551800420) (lf 3441021)) (node (node (lf 1044936280432214152) (lf 747682759421771784) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 128107132035269) (lf 9002758786880050085908) (lf 128107132035269) (lf 128107132035269)) (lf 16443662515) (lf 85767142006812)))) (node (node (node (node (lf 1597575) (lf 918841537910636588) (lf 1597575) (lf 1597575)) (node (lf 97318390292621) (lf 747682759690207244) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928551661581) (lf 8781587010278994346006) (lf 59928551661581) (lf 59928551661581)) (lf 2023543)) (node (node (lf 42333143932939) (lf 95668115193886) (lf 42333143932939) (lf 42333143932939)) (node (lf 64324987297813) (lf 1071941933532561430) (lf 64324987297813) (lf 64324987297813)) (node (lf 778333) (lf 1062957276547874884) (lf 778333) (lf 778333)) (lf 3547567)) (node (node (lf 118209782145171) (lf 15033958464) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564843) (lf 127555698122856) (lf 1564843) (lf 1564843)) (lf 8929278100447367282850) (lf 3227973)) (node (node (lf 11611185285) (lf 7527055302971760164908) (lf 11611185285) (lf 11611185285)) (node (lf 1581245) (lf 936849886690279432) (lf 1581245) (lf 1581245)) (lf 139104127639725) (lf 11677491246))) (node (node (node (lf 9463472261) (lf 918833290969448500) (lf 9463472261) (lf 9463472261)) (node (lf 26941189316623) (lf 698140415144149006) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854107422429315212) (lf 8781442902787499622436) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 974965)) (node (node (lf 7527046286980775231620) (lf 105564659515436) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702322458773) (lf 1098968479434702884) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728667) (lf 8707908152260916215888) (lf 1728667) (lf 1728667)) (lf 3490077)) (node (node (lf 253979) (lf 13691125836) (lf 253979) (lf 253979)) (node (lf 4094074909) (lf 1071964473856475204) (lf 4094074909) (lf 4094074909)) (lf 16443613413) (lf 3211601)) (node (node (lf 100617059360903) (lf 109962840637486) (lf 100617059360903) (lf 100617059360903)) (node (lf 11953940561512599404548) (lf 1071957875780075532) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 69826438291535) (lf 1335374))) (node (node (node (lf 1543626759) (lf 112161125695564) (lf 1543626759) (lf 1543626759)) (node (lf 8781505959783715651750) (lf 1130534357884059662) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15034097864) (lf 7674737337554715590692) (lf 15034097864) (lf 15034097864)) (lf 16980549821)) (node (node (lf 95668115988614) (lf 14228504622) (lf 95668115988614) (lf 95668115988614)) (node (lf 101717107859607) (lf 1130533259983028262) (lf 101717107859607) (lf 101717107859607)) (lf 16980353181) (lf 3326247)) (node (node (lf 10551960982613777399830) (lf 16913186940) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592311) (lf 1107994370387132486) (lf 4362592311) (lf 4362592311)) (lf 16040927463) (lf 3375473)) (node (node (lf 12416491657) (lf 138551887888496) (lf 12416491657) (lf 12416491657)) (node (lf 127008023060679) (lf 882806691564388366) (lf 127008023060679) (lf 127008023060679)) (lf 62129856913489) (lf 16912449603))) (node (node (node (lf 7305658333200028598407) (lf 86871887822876) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 106114751783085) (lf 1044920335634071572) (lf 106114751783085) (lf 106114751783085)) (node (lf 1098999269653364884) (lf 9076861025044543668262) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16980385985)) (node (node (lf 117110136283283) (lf 139650057355316) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115288719541) (lf 1130531061630828592) (lf 106115288719541) (lf 106115288719541)) (lf 827427) (lf 3424565)) (node (node (lf 15033958558) (lf 918820093407363100) (lf 15033958558) (lf 15033958558)) (node (lf 17114325175) (lf 1130534364192292972) (lf 17114325175) (lf 17114325175)) (lf 1925227) (lf 3359103)) (node (node (lf 11745468587) (lf 138001058430984) (lf 11745468587) (lf 11745468587)) (node (lf 1044949476249747652) (lf 1098979474081218580) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 9224480056519836713138) (lf 85769423708188))))) (node (node (node (node (node (lf 548869) (lf 878296495940796446) (lf 548869) (lf 548869)) (node (lf 15771984011) (lf 1130531058946473992) (lf 15771984011) (lf 15771984011)) (node (lf 1044949476249731208) (lf 6125057705276382412822) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 134706483601589)) (node (node (lf 109960357789828) (lf 105563585773596) (lf 109960357789828) (lf 109960357789828)) (node (lf 3691421747) (lf 1107970730417373204) (lf 3691421747) (lf 3691421747)) (node (lf 118211661586583) (lf 1071957878195994672) (lf 118211661586583) (lf 118211661586583)) (lf 16913268928)) (node (node (lf 810733704834072708) (lf 14228570166) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516157) (lf 1098975076504469552) (lf 516157) (lf 516157)) (lf 1990885) (lf 3391803)) (node (node (lf 417827) (lf 900814494077648926) (lf 417827) (lf 417827)) (node (lf 1441187619047702576) (lf 1099009161364930670) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 16040943819) (lf 3506559))) (node (node (node (lf 7158066364012550996100) (lf 94568939651116) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460010125) (lf 882790748511567884) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871693) (lf 7305658340891777351716) (lf 130305886871693) (lf 130305886871693)) (lf 140204310323415)) (node (node (lf 95118293049483) (lf 112160789856286) (lf 95118293049483) (lf 95118293049483)) (node (lf 101716973740181) (lf 101166076878884) (lf 101716973740181) (lf 101716973740181)) (node (lf 1827037) (lf 1098992670636671056) (lf 1827037) (lf 1827037)) (lf 3326217)) (node (node (lf 819742003734659206) (lf 1638478) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 2056371) (lf 138004682702958) (lf 2056371) (lf 2056371)) (lf 7047258149) (lf 3227975)) (node (node (lf 8412526040113556504708) (lf 918844286689706028) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 565315) (lf 8781587002582412951560) (lf 565315) (lf 565315)) (lf 139104127393965) (lf 12214362166))) (node (node (node (lf 11074117765) (lf 1135007172595253302) (lf 11074117765) (lf 11074117765)) (node (lf 34637770711055) (lf 101165472792590) (lf 34637770711055) (lf 34637770711055)) (node (lf 61028197523471) (lf 936849888569327652) (lf 61028197523471) (lf 61028197523471)) (lf 1040507)) (node (node (lf 9961448981879698046982) (lf 14362705964) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 9002857884217955877012) (lf 101166211096614) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6241755165) (lf 9076861061328427384936) (lf 6241755165) (lf 6241755165)) (lf 3473695)) (node (node (lf 1286173) (lf 1835086) (lf 1286173) (lf 1286173)) (node (lf 12953559221) (lf 1130538759554515012) (lf 12953559221) (lf 12953559221)) (lf 15369543845) (lf 3514795)) (node (node (lf 11208532105) (lf 954868686198931508) (lf 11208532105) (lf 11208532105)) (node (lf 125908377215173) (lf 6493992582353198022670) (lf 125908377215173) (lf 125908377215173)) (lf 140203773485231) (lf 1753123))) (node (node (node (lf 4765048839) (lf 138549404860494) (lf 4765048839) (lf 4765048839)) (node (lf 1450033) (lf 738675560972320788) (lf 1450033) (lf 1450033)) (node (lf 16309215443) (lf 8560226089090658467876) (lf 16309215443) (lf 16309215443)) (lf 14093884496544902529086)) (node (node (lf 14161191059) (lf 139649654702126) (lf 14161191059) (lf 14161191059)) (node (lf 135801968418967) (lf 1107976778201088038) (lf 135801968418967) (lf 135801968418967)) (lf 17114603743) (lf 3457325)) (node (node (lf 14966579351) (lf 16912449648) (lf 14966579351) (lf 14966579351)) (node (lf 4228309023) (lf 1071971070926241872) (lf 4228309023) (lf 4228309023)) (lf 16040911047) (lf 3424633)) (node (node (lf 15637815433) (lf 96767426125872) (lf 15637815433) (lf 15637815433)) (node (lf 1035945575395639430) (lf 828744804740546580) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 62129722499121) (lf 774708756574732316)))) (node (node (node (node (lf 1138821) (lf 1134996726899245086) (lf 1138821) (lf 1138821)) (node (lf 26941055082509) (lf 1130537656016338952) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980235) (lf 7305649325995941199894) (lf 13758980235) (lf 13758980235)) (lf 134705544077493)) (node (node (lf 9597722763) (lf 14228357148) (lf 9597722763) (lf 9597722763)) (node (lf 16308936883) (lf 138001058545686) (lf 16308936883) (lf 16308936883)) (node (lf 135804653068439) (lf 8781587024572645507120) (lf 135804653068439) (lf 135804653068439)) (lf 3219847)) (node (node (lf 954862087519248516) (lf 138550679928886) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 94905178124558540946620442) (lf 138001864130628) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1990887) (lf 3408193)) (node (node (lf 1466531) (lf 900819991635869726) (lf 1466531) (lf 1466531)) (node (lf 175926223028272) (lf 1130538762775740532) (lf 175926223028272) (lf 175926223028272)) (lf 1941613) (lf 13087506460))) (node (node (node (lf 2483101701) (lf 918829992434565166) (lf 2483101701) (lf 2483101701)) (node (lf 6936768500368374268044) (lf 1130531059214909452) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306960629957) (lf 9002758795676143108132) (lf 130306960629957) (lf 130306960629957)) (lf 1144050111280365782)) (node (node (lf 112710479093893) (lf 15033679902) (lf 112710479093893) (lf 112710479093893)) (node (lf 103916265447573) (lf 1130512369127571492) (lf 103916265447573) (lf 103916265447573)) (node (lf 1810587) (lf 1099005864776204392) (lf 1810587) (lf 1810587)) (lf 3293453)) (node (node (lf 963870386419851398) (lf 1638512) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 9224227824150015983770) (lf 138005219573878) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 7852564549) (lf 3391821)) (node (node (lf 10847144907794593103878) (lf 918828889500385324) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1614019) (lf 7674584201973245181964) (lf 1614019) (lf 1614019)) (lf 1135037413930401964) (lf 1638563))) (node (node (node (lf 13221798021) (lf 117660629622848) (lf 13221798021) (lf 13221798021)) (node (lf 131403519221903) (lf 891797947900542990) (lf 131403519221903) (lf 131403519221903)) (node (lf 1712209) (lf 1098979475154960420) (lf 1712209) (lf 1712209)) (lf 2056427)) (node (node (lf 9961593105864873598982) (lf 139649520484396) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 11437260579116744491030) (lf 891803996086911014) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 16980386013) (lf 3227941)) (node (node (lf 10537312397) (lf 1753300) (lf 10537312397) (lf 10537312397)) (node (lf 12685058221) (lf 1130531063107223622) (lf 12685058221) (lf 12685058221)) (lf 7047274567) (lf 3309929)) (node (node (lf 15637815463) (lf 1135017069340753972) (lf 15637815463) (lf 15637815463)) (node (lf 8412670172896167502018) (lf 7674584203072756809742) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 131407344877742) (lf 1835171))) (node (node (node (lf 13355786375) (lf 138552693514364) (lf 13355786375) (lf 13355786375)) (node (lf 62126769446957) (lf 792714906532446228) (lf 62126769446957) (lf 62126769446957)) (node (lf 134704470319301) (lf 9076734923155465437220) (lf 134704470319301) (lf 134704470319301)) (lf 17114783935)) (node (node (lf 7748434236364146507923) (lf 112162266251316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 882802294390292528) (lf 135801968320663) (lf 135801968320663)) (lf 17114587295) (lf 3522863)) (node (node (lf 12953313437) (lf 6420241642551826022428) (lf 12953313437) (lf 12953313437)) (node (lf 8523341855) (lf 1062977065811017832) (lf 8523341855) (lf 8523341855)) (lf 15503777959) (lf 3375485)) (node (node (lf 1044931881714614408) (lf 698136016694919176) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 128107132035271) (lf 7674584206371291693076) (lf 128107132035271) (lf 128107132035271)) (lf 13577312605488242360368) (lf 864776894858919964)))) (node (node (node (node (lf 1138823) (lf 810742501865848876) (lf 1138823) (lf 1138823)) (node (lf 90673421238059478307651620) (lf 698140415009931276) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928820162629) (lf 1062950677196406806) (lf 59928820162629) (lf 59928820162629)) (lf 1103514964915290292)) (node (node (lf 13624500363) (lf 138548935098396) (lf 13624500363) (lf 13624500363)) (node (lf 8929043885775664726162) (lf 1044920335768289302) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108007568553951382) (lf 9076861030542101807152) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3449251)) (node (node (lf 30238650327059) (lf 12885540928) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548443) (lf 114361558589520) (lf 1548443) (lf 1548443)) (lf 1925315) (lf 3547567)) (node (node (lf 10773348923200854310916) (lf 1135017067864358942) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1581247) (lf 828752500516749320) (lf 1581247) (lf 1581247)) (lf 62129722466349) (lf 11543273516))) (node (node (node (lf 4630618117) (lf 1144021519413788718) (lf 4630618117) (lf 4630618117)) (node (lf 8707709974640019669132) (lf 1130534357749841932) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8117504253868195217548) (lf 7305703376888051138596) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1144050110474928310)) (node (node (lf 918820095354028164) (lf 95669054717996) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134702591025301) (lf 1062939682415673380) (lf 134702591025301) (lf 134702591025301)) (node (lf 1826971) (lf 1108019661100728436) (lf 1826971) (lf 1826971)) (lf 3391773)) (node (node (lf 172041) (lf 14228750412) (lf 172041) (lf 172041)) (node (lf 4362575901) (lf 1044942876092203076) (lf 4362575901) (lf 4362575901)) (lf 16443580645) (lf 3457359)) (node (node (lf 15503581351) (lf 963870387492798510) (lf 15503581351) (lf 15503581351)) (node (lf 1613893) (lf 882806691430170636) (lf 1613893) (lf 1613893)) (lf 69826572574799) (lf 13691543628))) (node (node (node (lf 1543577607) (lf 139651399835774) (lf 1543577607) (lf 1543577607)) (node (lf 131404458746023) (lf 1130531059349127182) (lf 131404458746023) (lf 131404458746023)) (node (lf 123709085556937) (lf 8707745998485074772004) (lf 123709085556937) (lf 123709085556937)) (lf 14020088513050138345532)) (node (node (lf 86871016292486) (lf 13423198254) (lf 86871016292486) (lf 86871016292486)) (node (lf 135802102669491) (lf 1044926383417786406) (lf 135802102669491) (lf 135802102669491)) (lf 14832803997) (lf 3211559)) (node (node (lf 1302559) (lf 17047388286) (lf 1302559) (lf 1302559)) (node (lf 16980091053) (lf 1130534361642156102) (lf 16980091053) (lf 16980091053)) (lf 7986798663) (lf 3162479)) (node (node (lf 12416589989) (lf 14228717646) (lf 12416589989) (lf 12416589989)) (node (lf 1630279) (lf 9076536752677232869390) (lf 1630279) (lf 1630279)) (lf 62129856946281) (lf 917571))) (node (node (node (lf 11208417415) (lf 138551552344176) (lf 11208417415) (lf 11208417415)) (node (lf 1369155863667154990) (lf 882790749048438804) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 134704470204565) (lf 9076861023945032040484) (lf 134704470204565) (lf 134704470204565)) (lf 17114833121)) (node (node (lf 3557007381) (lf 15033860148) (lf 3557007381) (lf 3557007381)) (node (lf 9076626847213796245654) (lf 936845489918836784) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 843877) (lf 3309873)) (node (node (lf 12886196380) (lf 954868684588318748) (lf 12886196380) (lf 12886196380)) (node (lf 17114341567) (lf 1108013062084804712) (lf 17114341567) (lf 17114341567)) (lf 15638257865) (lf 3473789)) (node (node (lf 1400875) (lf 1130494775062216712) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 9002803822876323872788) (lf 114912455598217) (lf 114912455598217)) (lf 16577880275) (lf 116559172567068)))) (node (node (node (node (lf 1204363) (lf 94568939372588) (lf 1204363) (lf 1204363)) (node (lf 130303739125925) (lf 1130494775330652172) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947140) (lf 9076861016248450646038) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 8523800631)) (node (node (lf 42333143932933) (lf 98966650126366) (lf 42333143932933) (lf 42333143932933)) (node (lf 11363716799950764785700) (lf 1130534358420930582) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 761883) (lf 1071964475802632260) (lf 761883) (lf 761883)) (lf 3178761)) (node (node (lf 100615985488007) (lf 12885819456) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564827) (lf 138004280049768) (lf 1564827) (lf 1564827)) (lf 1876069) (lf 3293509)) (node (node (lf 15369347237) (lf 783720898397323308) (lf 15369347237) (lf 15369347237)) (node (lf 12953526449) (lf 1062950676256882696) (lf 12953526449) (lf 12953526449)) (lf 130307900154029) (lf 13087653934))) (node (node (node (lf 10000343173) (lf 116560313475124) (lf 10000343173) (lf 10000343173)) (node (lf 61026184060967) (lf 738675560569667598) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854109071898083468) (lf 9002803831672416895012) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 974953)) (node (node (lf 918828892453707908) (lf 13423181868) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 6936804533563976614036) (lf 1130537657895387172) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056395) (lf 8781695128555888640080) (lf 2056395) (lf 2056395)) (lf 3522845)) (node (node (lf 1286299) (lf 138552156323916) (lf 1286299) (lf 1286299)) (node (lf 8389107765) (lf 1130534361507938372) (lf 8389107765) (lf 8389107765)) (lf 15906676933) (lf 3244369)) (node (node (lf 127005875364007) (lf 1144024268192858158) (lf 127005875364007) (lf 127005875364007)) (node (lf 1459221259480481796) (lf 9076861010750892507148) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 69826438094895) (lf 639043))) (node (node (node (lf 2617368583) (lf 1135019267223158860) (lf 2617368583) (lf 2617368583)) (node (lf 8781442908838841073806) (lf 1098963530759962638) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728595) (lf 8560181053094384680996) (lf 1728595) (lf 1728595)) (lf 16980484317)) (node (node (lf 783713206178758790) (lf 14362722350) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802102669479) (lf 1071947981182058534) (lf 135802102669479) (lf 135802102669479)) (lf 8523604047) (lf 3162411)) (node (node (lf 10551960982613777399822) (lf 17047404670) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592303) (lf 1044949473161969744) (lf 4362592303) (lf 4362592303)) (lf 16577798375) (lf 3408241)) (node (node (lf 15637880997) (lf 1144052857240010876) (lf 15637880997) (lf 15637880997)) (node (lf 118210990497927) (lf 1062950676659535886) (lf 118210990497927) (lf 118210990497927)) (lf 62129856913457) (lf 16913031292))) (node (node (node (lf 1122313) (lf 94568469331996) (lf 1122313) (lf 1122313)) (node (lf 12953460911) (lf 1130531059751780372) (lf 12953460911) (lf 12953460911)) (node (lf 1098995421161226388) (lf 882806693846089776) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 17047716064)) (node (node (lf 99516339626117) (lf 105565330604086) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416639157) (lf 1062946279485440048) (lf 12416639157) (lf 12416639157)) (lf 843843) (lf 3359031)) (node (node (lf 15033958556) (lf 85769423798300) (lf 15033958556) (lf 15033958556)) (node (lf 12819226783) (lf 1099008061853302892) (lf 12819226783) (lf 12819226783)) (lf 7449976939) (lf 3383707)) (node (node (lf 11611234443) (lf 882790748243132424) (lf 11611234443) (lf 11611234443)) (node (lf 936859236700815496) (lf 9002893894868871446548) (lf 936859236700815496) (lf 936859236700815496)) (lf 2007157) (lf 107212853608476))))))
set_option maxRecDepth 524288 in
private def p27904 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6bc71ac6dd1c3b1c2c39583da891f00b45f780e30062314c710802915662ac40a7810908e211d41e080b70126130c2478e1c9c6708fc0d74e31874e14bc1df449b82a2185224cc4990962126a717c07b1ab538b623084969c5717c42a1851c8e930ebc3a44e29808a053c6f54e27859a385a712c39f02ed388e3208c47056e31b2710c02f00562eba70fc55707b538760b38e0085f31d1435242f785ee0c6c17c4e1b807a323270cc05d0116002a70bc1830c3538560c1823d035e031c709c6d90d671d943594e1180220034093461b8aa2018c0d842c980ea0f8a162c2c906260b12097c3f50a7215ea095c12f003204aa30ac0e3020d16ce30d85070c2916be2d985050b5d383e22b84cd087d38363bb86e78ec61b9a4e9c60113a5382e2a381a69c130bbc17081ec9c0f11c42614e05811e02d216dc5f10c250b5e16d82d7065d07061bd837f0381380e1bc82f09c03038c0944dff994232942eb8ca29bfb1c2c3a84dfb8a7e34aa0cbc181006a08540cb4df981c60432647c1030585323604780b88c6f038c04780268c6718cc28786369917323464785d7191537de0c5856d038137d61d784cb099a0f526f9c7830e071da43814df18aca19b43184def875e141c23583d509ae03ec23e4ded8c6218bc17784949bd7023c05b4de9828a04fc05b4de788c617f26f2c08f01ad32266448c849bc706340ff80269b8b016c6e24de1803614726efc55b07b30ea41ec4cb78c8232da6eec28b065d376e18b8329045d376602681089baf062c2b4851c98f7016402d8c7a9bab174c34f4dd3847a236a6e8c8f30c022552366c0810d9a373e3b686a08deb1d9437a4dcd8aea06bc6e5c5d30e9537263b586f09b7736ec6e080809b8f36d439d4dc587520f646e1c0810e4637063b5869e9b2f00646cb4b6d8c762db26dfc1fd04b536f628e864d0bee130a6ddc3a90e460f6a6dcc35f07111d9e19b838a8d2f1a5c3b34db78672194a1dec3a7077936d63b587229b6712bc26084369b6306040cb46538c8a194a6d7c06b010d36b612d85ce9b57191419f86529b5315742bd4da58c9a36926d3c3a70a4a0ef26d2c5f3098502fe0718108817702ec00780be9b47134c1e084369b4304f41b3811502b9367e09e836b018a057a6c7c35f1b1d1d7e30486030a391a3e1a185990cad043e26285930ebd042e0858011021d1a36005868f0d1936762c3841287cf01e41d884910ad60f9a644c63f1911366e1c08674879f14e41e744738a4e065a237c46f08e6130a6ccc1630252365e00f80d69b2b0a4c1974d9389a610ea6c5c1631b1603526c8c04d0219363e19c838c9b1b328431f8ca89b17007c0944d69827e35a26c4c0e30259361e1d284f502f919d632586749b0b0ebc0c4804f004d360e23084c29b030fac6b74d7f8e961d5e3b5875694b7297452d84c29afb151c02783d08e3f1d1438f4d7b82c6049c00f80d49af31db43664d7782c6036a6bac5f10c6935ce14c83049ae30fbc6b7c5611acd35b6072832e9abf012c15e810c8da7058c6af46958d2a1b4a04cc145013135ae04a80d69ad3130c18c81549acf0ec41f14d658ace15bc12e4d5b8762356a6b1c19d004d35862da82608d8f1a643634d5f81ae338600f81268e6f338439b4d5d8b02172a6adc56f07c535660c581c09aaf03a40934d5581c6049a6a9c1fd04f609826a8c10101f6009a6a7c4d308f535362b58d4b87620f9a6a4c3b10ade0f9a6a3c18b0ade07026a2c4cd08ae10da6a1c4610901350638e86ad8eca1ab239ac77f0e691d4e3b287529a7f17c43084d3d899a10da69dc76d0e351a6634c87368dcb1dcc3724d398e3e1d143684d3789b210f269ac3491a191ae637e87690d7134ce38d876d0e9934c60a0814501ad34be13688d69a5b180419f86549a5716042d5475d8eba17b2694c6fd0ed21dd2693c1fd04b934962af857a9a4707f42d2819f0461348628186309a3f143c28a85ca9a3b140c28285ca9a370e3c3bc4d198136163c686477d8aca18c23aec77d0efe1d724c7c36f131d1d8634c876099eb0d0467a4d1799a21dba68ac64709be16dc3324d05867a3412689c2fb1a230c8c1324d0f831a063c1974d0b8c8e137c1b185b71a160e2a686c1fd04691a6e323869a9a170e44335469b8b6e1a6a676cced125d342620784c29a0f19241ab85a70cc1338e3228ce29a0b191426486010ca933961ae8ce49a0733a41c54d018e1e1ade3b986b68dbf33a41c4468b8d161b7c0fd4cff833633f61a7822e8df71dcc37d4cfb87660ed42614cf98f661ebc0134cf781e217fc23e4cf58992165432b4cf3851633c24bdc339066e25ea678c1fd069e0cba677c13b0992052a676c26f117d33ae32286010712194c674c7710e1d339e49380c51149339614382d299c7132432a47498a860f4a38ac6cb0ba71dac36a45d187220c1a06ec5d10a1a174a06dc0db002e037234ec69d0e291bbe34e86ee8a031a2c3a4850099c31d8c3c246eb8ec61baa66fc38106e61a02374c77f0dd13376071802699b7118423e475f8bda195c3af87718ee61dc266cc06901ad33563238cd499af1c34360c77f0d813356270813d0b6e0dbc335815f19a71e1c364c7470d9133463bf877c8d7b0d3c118469b86c6137c335838d07231df43bf870c871f1a6c35e430787220c1c1c74ccf881a10d2666c35d071d) (q (ReplayFast.packedGroup 6 0x186c36981230366036a30dc3db000a31745cc8061179e366411c449b88c2124a15dc2bb0935170627c85c2800b08e4002863f0c82311c6378c6d09220efe2b582e11ae908e61df8c46846708cc18a8238877f0f6c0e883be8a530fb46b343bf98220f6c0028c290306018c5cc806f188e04cc5f781e318720efc30d86dd0e161d4475f8005173215441ed83ed18a614942ba863f18de3ab463443bf800a0f6c0318b9903c630e42a8818305960b3463783bf179e08f40d786dd0e161d443ad856b0b810efe5cc856b07b600fc03780050aa2060c0f18c39010e0fb4629852518d215d43a6874b0eda1dac38d86d50a52001429283a7011e2ebc01b83be9d7f359c756c0050ad63ab2759c0391c85393e0a78107003e02d2711c5671acd2e665cc8c5d07b60014623863f0c8231bc63681d105c217c47598c2898d716042d44b9998222e640998bee97332e6461c83db03c6311a5cccc1118ba00146358c291c3e31bc5cc851f0a4614946368c5308ee17c471186169733317470f8b9918dd31ae6358c4685db0bb40b281269c7b14fc7274cf386f233ca635c1d107b52e66002854f1b9a31ac2b28e3d17323af638586dc9d7719b43194eb9881e10ea759c3db000a37c46358e3703c630e271bc1830a9e0ea411f8e369d6301a40434e078aca3aca5ccc0050a9e1d445cc4dcd830608fc2ef8dcc9b3301ac6cc4007800e15d25cccc690ae90f6e1ed8e071d622e62732c65b0c25390e1d38525077d0f6e6238b99000a31741d4854f00b60f6c392876d0e361904636813717de001431f8c6f1d46314c2928e649c0f311c5cc80050c7e19046378c6d0be2381c614855100b204d460882e11aea37c42b58c6b18ba39245e780711b12390a75bc3a907b5381e2b682df1ae911d623a8e069d6b0e9c1df41b1830606c2724c1831d1a09247244eb38cda18ba733c53d1ccd3ac600281351822124475645c1800a190463685f11be218c463586630a96177c2e084f90ae93abe0a781069d5b18fc6374e33830638ca755c5511c993aa603a8d4a9d4f14942a585df0ae93a963b586d51c2d3a8e2f88e778a8639da634c0050bca177c6348c6b1d43160433685ca9b83160c26146b19b821ac274fc07b1a913a7634f80809bfb1a9c6fe8574891737f4353448589161212352c6a504ea1d1437b4e9b8ac215ea74cc3b100f212441f24e9782ae051c749c38502ed3a063b586b08eb31d943ac4e7b842614ac20e8e7a9cab372413a4e4781be08ec13a4c6783063a02382c1630251059e3bf8705061d00160b3800500de2e6403c8e4695631584558400598ce311c0f480049ca3105473c400598ce059c62e8e551852156c5cc8c471d2600147284e95869e0b1a002c071179e014c72686d50ed61a7c00280809c9b060c7264e939c8e2e62748c5f10c5d3a3e29a8e6c9d1b154c22383d89c3b14542e7448386a60afa1f1c3b10ac20fcc1f1447f88fe12a42414e19869208ba0b3c1671732319c0f48c468d27156c03381830752386470e869287a70ebc1e94e8b87b23a260658e878d661c9a742c5050b9d3a0e25c84b309253a060d782771b93372436a4e7f807a021a727c3af0092393a73ec30302ed0a9e15782a7065d39ee2bf859a9cf3053c05b4e71829e05da737c16301ad39ae2888513004d387e1d482cd1c3e396471fce3f0e51397e0b18de49caf0ec429a804907d6393e21983d09c4310c421284c2956314e47354485890a130a294c1af09fb08ec06c416798ce059c727448f80b639120b3c4fd09ee14a40b38e55091d13ee32d8680891f30a402c8ab10d4a1d1436d81af1ce2311a175c2e505d60cba0b3ce79091e059c72b448f98ba14a472a8c29188e13ec62983af00b6147c0f28c391cbe020409a80291c423044219848f07a1397e27e84f70d4a1d1436d81af047639ba27dc05b006213ec040452998d214ac62983af0a52158472f45298a52317273cc5630abe059c614452980b631a42948c6d09f6020409a8137005238846238c1117de053c15b861489f713ec27b8e1d0d4d39de23b82b70c2d39d604780d8843b01140a78091043a02d2739c3a502f939c611d856103ca30e4737c23f1cd231aa736c5810b5939ae1f5857a9cd316042e74e35875238d2733c5f10cb61842727cc671c9e3954614805915621a843b6871b1ade0fac6298ab3874e3992558c56107622acc5588081026a04dc01480311c4230445f78c5307d614e41e983d107ca118423a8425091a130a732c031077d398e33680dc9cc308141974e5f87d60f8a6e7cdcf0e3539760188e309cb7060c2ac82cd0361393e7278c669cb3060c2ad81b09caf30a472ac1d3188d394e2ae85ce9c9f311c72781d31851393e62e81671c8e311c7278e5183ca30e2727cc4705c2156c0c1805b075204dc5f783db1aaa1ca40b18745179e1b6c726c23d035d392e1d4855b07b51c8e11d80de82cf31742ad818300b631bc72287290e461d143b586db0d3e06c404082cb059a04dc01480311c4230445f78c53029e038c6aa80bf025a059c23884929c931ca471f81ae9c8f04d46084e458752387a721c13717dd390669d87249c7f1d1436d4e3d830606c471381af059631bc11d8e3b8aca19b46f885150b9938e611284330171001e6da874a800b01dc614807918ba156c0388bcf00020014003823d1c6f) (ReplayFast.packedGroup 6 0xc0458d3b1c622ec46398bc518ea15ac6ba830102ee053c7664bc5982630ac30e82cd12121f2446f8133004e0de45f880e505f52f0e5e185550ab231c463a82e11d752f0e6f6815702523804075894f12b22f06265847a877f017c6c542bb8996130a064c0b903da24ac06482bb178a2f1c03183bf179a1cfc5eb864107fa2f54751813317810efe1f68bcb0c7e19042928bd717aa1db46e68bd28577001449580b903da032402e82bb077e308461385e90886153c6f783d8877f24ac002863f0c820ff45e18beb1c161b6c3948c5318c63a8c0998bec8577020c1f682bb18423b4461285e90c7e19046188c2f0ad617c46e6862f185a198c2a582410b8a35fc70342bb8aa218fc32082bb077e382c2e9874b1c0e15d462d8c590a3e14842b58d750be2315c17f8e64877f154461a8c41187e381c2b58d750e960b2c75240c9817207b4495800501920efc5e28bc7179a18fc3208bd717aa37346368bd2877f001449580b903da032460783bf1842309c2218cf4877f0efc0024c078e96381a1dfc5510c7e19041df812b02ae2f0c5f58ded088a110c6304beb80be30dc61f876b1b9a30f25e1c05f18ca362c62043bf8596382463284431bcd032604183ed17d603245e1863f0c822f5c1df8bd497d7301c31f864118620efc61747259c1617a46e540c98aa2017c31f86410192149415d85750e9a1d2c69d85d31d66382c0d88be91b12302215dc5dd0bd230f46208dcd187d03266068c5b077e316205cc1e3179202e449580050192078c61140c980ba078c0648c4508861cfc3b58de718a231341658eba8193020c6a68e7a8173078c5e481e31816078c4958083010a032415d8e391892308c0028ec9188a310c2218c530a4a379c3928db5059634ec3a5812d1c0e007c07185e317d6312c01c8225077a105405c4c6198ca3aec6304e39857603240f1892b1892078c0418085000a311461184430a9e314c6f38db505961d2c096801f1c72312c29085e30ae90aee06481e31256020c04283ed184631245538aa900be3b640718e01025a0dec73d864105ce313c15d821d065d3b66624855118862fac73d8eb30ad61c6432085d3189e06c42f882cb0c693b5e26684349da311146a58567185903260f180051da2311461180c917591ace2c087408193017c045844318a6379c39382cb0d6604ac0ab80c89da3078c7684ed5888a352c2b38c709da715246a54ed187ce39ea767c1d11791371e6e384529d9b04cc5f84ec181fa03ba6cfc0371b3d36762298575082a3b02607cc0f08863672065c31105f5002e00580ca9d97010c29c83d09d9315442ad8c5e9d8f08f46964ec580863b0e03780869d83147c1e84d9d980e017c6078d9d18113afe14680ee9d5b13dc1de400b8d66002a755ce411d6d3a6623d84b9086d3a36137869a8e9311dc3a44e7b98a218fc62443e580de0f9272cc4ef02d9393e2078098955f2ab455784c29a270de46894e4988320ef271bc171111138ae34487189a6734cc7034dcb9b96381a70fc74d1c2b34ec75a4d8985963622709c6c102b933d667a8bd1179a2f142f48def17dd33d667a84550e76174c6da8e1318be2fbc6154e139c16309c36a854f07b1382e02f8eaa9a0f15440d74cf59a0e17a4615855b1bda33d46f34e078a4a15d26f7cdc708a937b602f823d035e384c0674de797de30e671f8c389bbf14d42bd4dcd8be2381a6cfc4191b4d36762ad823d1a47348c5f74d998a7e0f426c5cc530ab635f611e8d229af7347c7034d47888611045e94d2d8196384c0d74d238e563af40d74d07986e17a462f4cf582ae0b2c09543e58ac20f92671c0671c9531be2ac8dba98db019c71b4c698ada37b23bfc05f1c29043e322810e8ee70114727476d8aa237323b5c5531c911da60088dee8ecb01c46bd476380e2362a369c0710da5186e1d7861a8e8f015475547458bb639ea3a1c0591c991d061d78e2a8e7f019c70f4473830211ca347c6450d1d052e09d814a82b304f40ac415f827a057a32cc6450cb106560c08194832706040c94199830206620a6c13b0299052609d814887730e9c1dc43bb874e0eea0b0c13d02c1057609e815c82b704f40ad41ab830606aa0d7c183035d06b60c181ac8ccf191c33346698c8e19a2332c6470cc91cce13d8d228e63191467a47178c8a34b232ac6450ca9195e32286568cd7191c33546bf8e2e1afa385c7470e651a9e38586a68e531d1439446af8e8a1aba397c7630e611bf63b486fc8dc31dcc37046918ee61a42384c7730e5d12963bf84a48dff1dfc37f47078eca1cfa355c76d0d551a263b58688894b1d0425246e18e861292187c709061d1a46383830e83f71b840fd400b8d22002a344c6890015317628a85aa98a7156c033844307b1311e0308e8c9873019c72c42c987620b220e0c18b038130a60c48e0a982319346f341978a5a065a5f7c0671bbd2f3e1d98d9c975f13846cf43cf875e0f3a077c14301dd17f632685fc8413063410444138766104a0aac13f02a9069e0c481a687ab0ebc1ea458d8c9e16321f2c3b107c90a5e0c7829688db0ed4236416d828205b2330c6490cc12e661a28ce287a30ebc1e8475b8ad63a623a8c07b1a8d1c6e1d78d7c8dbb136468346d580c2019c5e2461b88560f4211cc323063a0bca002c00518ba2e640338c2900c22f3c1ed823900d6))) (q (q (ReplayFast.packedGroup 6 0x379e0898ba900aa07046638cc90d3e174c0e18c7d1b9b09246834daf980e32ec0e08cc71992044c5d4802f006231dc65c85471b12330c2ee8daf1291372e63e8dc7838a32d26d7cc071976044c5d48031197200bc63b85471b12330c0168c03199211145f2808f00ea36140718d9d983e362e0898135175136261f4861a9afb053c0718c5b8566041a603cc07008a31021d0c3a10506072c11d8d0718f9301e0898ba919920704663854b180e2f942238dc519922f9422381c1198e316c66185dd1291316e0e08cc702262ea40178031005a31dc65c8c030a8e10ac1ea8c3188ee30c2603c08f02262ea402d8cc90382331c2a58c5b006200b465c8c031cf210542158cc30bba11046034c5b811e044c5d48d7d1972316c661842b1cf235fe09b8c0298b7044c5d48cc90382331c2a58c5a800f152c2ee8441000d35f604781c1198e1494664854b02262ea46be8eb3077a39446014d7d80b63aaa6bac53907ea186a6a4c34b02a9070666481c11976154c0898ba900b6314464b8d49197214e46158c7d047e303c0d78cc30db60fd417c861b1a9b02040158bbe8e9301343a4461b8092186a6a4ccc9038232ec2a981131752016c0188dba9a83304c34f41c182262ea40e08c7380b230b20e0cc4118e601d40898ba9038200c46c08cb88383314464b8cc918e6310c66180750762044c5d480810d421a7c3518d3b0ba61bd46998c7d031635045df808f008a070401380e3183d35066b783eb197231840e48c7699eb14e461d41c1822233246288c971a6631f40c58c7300ea15841d8808f008a33d46ac80270522074c17a81c101bd34ce2aa8e3299eb01146288c97199231cc6218cc30bc208ec13a820b19bb053c7024c7398a2325c664811317522f9465a8cdd0ba631cc0e98c7c99bb32d463a81131752015474e4c7582262ea401781df18ed31ce2aa874298e314dc2bd4c6d80f235ba632c41518c714cc1de4c438ac2310a622c55500563112630c5331c91317e2a9802b18b711046e24c59881a163262bc28b05e931460f28cb4989f058c60f4c4b82c601c46f24c419882300a624c55500b2311612480811baa06ba621c3ef059131060898137175130f60898ba9026232d41598c0298770fac1e84c238bd215d2354c6890d520292003c00707b11dfe01a820f1b611a4e6bc874d0ae9078e39086950331044e089877f19761a4c61d8c7703c630f465a41e383c6325c0148043007a308c65c4c3d8a4e153c03581e3192e021c0e88c7d00ce30f465c83f7198617a461a8574987b00ec2938c371d6a1c6469d85d30e9a06bc1358574986b304c3a54c2d98fa30ae0e98cb48eff078c64b877f0052010c020803d197231dc611cbbf041e30da3bfc11318462f941d8806b03c6325c3bf8c7d1b5e0fb41f983f11972331c66185250aa217a42ba8bd30e9a2efc69d808f18563acc63b8c0303123372611c113018236bc1f98cc7184630f227ec5df1859044e0898bbf007a30d465d806f09fa331c1f9808689fb30d465d806f09fa044c5df803d0efe31f46118086986b307c27e8be5187a01740f18c970ab635f475b4c2786aa08c227ec113177e307c61a8c3d0d2631dc27e8cbb07da0fcc65c8cc7184e154461544fd80c6023c034855b1d6e1cac75e84fc986b044c5df80691cfd1a4e0ee8cb48227307c0898be50d2601a461a4c378a6636c469c8eb48d27078c64b877f18fa32d40ee81e918ee331c01a820f0a4e154423986cb1af230843a68cbb0aea0fc42f48cc28227022c61b811302ae1a4c61ecc7d0eff074465a469383c6325c3bf855b0aa232ec1f98cc6822730dc0458c1f00ba30f465d8499115a32d40898c410d26074463e4c41806a077463b4c3d81360fb41f983f11972331c6618439074e00dc20c8d9f0f6a229c38c81130d1130de61b892a9877331c0f48cb4986f307c24c806f186b021c01f813318050f8e03783e298470fb41f88c22986319046654c2f833231da616ce23199130ae01d85270aea1d3469d8d79077a36c420a820b1c35309e03483f1198617742f48cc9192e30961278e749847330c65c8be5087e325c0f1c1e319691c9601d8eb4887f15443924439887212ac21f4c218ab6019c609cdb51d6d303e2ad8067047e11046914c0d80720eea605c55b00ce174c27ec4fd035d1c9e2a783d90e4e36d4383874b1b39302612c85691ab12f4e6998d9e97970dec17a445588d617e407740cf874a05ea032c0651d6d02260678ecf0111033e04481d50112074406741cd80c2311c1208e88819f31245e581cd08aa02242b480051796110c0e680ce88ab001422180610a9e0f64393870708aa17a42ee8c3c839b07340444bcd85160afa5e5c08903a22f4c62245c5840a1472067ce7b179619042f48c4f179a37343318455189a1cec2a582410b89033606780090199301e6e383d897e336d46034bed8482170a5f5c47707a92f5e12088da97ab14342d44bd3811201b46a44bcd9cf63a446274bcb83a230ca5e2c52b011600dc10980a51a820ef25e1c479021917163ab85c497630df419740c98ace352a05cc2b708f10226495808907e6079c0f48c231792001461983bf188902264958083010a001405c81ed01922f446158c3b077e317c1f68ed518aa2f0c7698c1318560efc62f8ed5076208f402f8e4d1bda3b1c36b81570112) (ReplayFast.packedGroup 6 0x1cc013475d8eba19aa63ec6c70895262e1b6836f131531de1b7866918eb334c0af4c738e6e1122628c5bf0cd5310607b814a986334a41504c2d8cd61cdc2254c2586e609825f6c3690c3e19a239cc29b02cd1bbe377873897531cbc35d470b8e161de24f0c413098513f63bb872f084110c60d9825a87cb26cc4f080a112fd0e66299877e83830fcc1f24113838210c41cc811317ca32ec27e855b185913f65f681c10862044c5f28cbb09fa3092375cc510731044e27e811317521bac0408bed873231d465a46eb87321bac1f58cbb0d3e36d427e8cb503a6392c63e4bbf8ab606ba375c6eb19712e16366877e8dd7044c5d48031073213f45f686a11a761bac63b81df19691bae0898ba9006214cc75a44fd8732044c6398ba88733044c5d486eb18ee0e6402c8dca8733310465a86eb18ee331c5df8cbb038a0acc63e855109fa1d2c2e9839889fb331c3758c77038a31f42a881d7192e2efc65d843100ea044c5d48b8505f230c427e8cb900620202618ccc70dd631dc0898ba91c0e15d465c8523199611dc6af80e31c812e1666386eb18ee071463e855105662efc65d86db0733341c0d8823b05960c140e08567170a2e0c06e85cf0ce614542c48399065e300e0728296977f044c5d48d9d005200c465c802d180600ac5df86eb18ee151c6638cb5056630c46614d9d998e153c612cd4117d9304e03887048dd7304c3754c1f8a4e00bc350869f1af2174c23981991a0e0cec0fc830e982710c40388d9c8dd7044c5d48cc7183e32ec2a7805b184a2efc73b8def18fa1bac60986ca9bdf044c5d4805b1cee37bc64b4e77805e1b3471c4c25822606442188c250381307e0c884310382044c03a8c1f177e30960478c2503de096406c4d7d9812096409180de983f331c0e0843100ea044c5d4802f032235f41338e3903ea07bc3688c0905f20b740408057183d35f60898ba9005e325c6be86d105f232d40e58c7d1c0301640404d7d992e3804375ccc702262ea40178473041607042188c97049e06440d481f1073e0a0a187c55100b2341c0d8828706ca092c375830e9adf15442938c22985f00bc615c0591c292f9603a8e22886332d40898ba917ca01542188cb90062020434f85d3185631f46b78e4d0362325c1658d7d198e1494617839f060930be65a811317522f9402a8431197200c404086a11af2310414c82b3185d35f66158c7d02262ea45f28055086232e401880810d3e174c6b78e4d18a2325a6b7c11317522f9402a8431197200c404086a11a7613dc75a46e3822e1a32123c527005e154402a86a10d3e35e42e9847303321d1c68381b1050e0cec121824702ce1b8c10c4431886239e45df8c41009a044c5d48be500aa020409a802f183e32d46be8c769987069c1ea80b3021510c66618431198d330e34f8db51cf22efc6158c7d17ca044c5d48d751986314c65d83eb1add10c634f85d31cf22efc620804d185631f40898ba917ca01540e08b831a0e08ec3208cb51996150c23b8e7707aa143c28a8431084a17343388da49cf339e465a4e1d8a1e387273ccc2b18fa044c5d48be500aa39e466385511bda1a7c2e981b105961d0c64b8c41073e190418282b7199539e60898ba91cf232ec6158c7d0ab62f9402a8d411bd939e61f58113175235be6b780791c8304d460f4d7f805a3ad25f7ce4117dd0f4e2a383d2985735fc6158cc69ccb14cc39245f58bea0a5a6bfc113175235fc65c80310a4a2f9472fc0551c2b02046e3ce150d4135fe0898ba917ca37bc64b80550382044c5d48dc701021a846bc8b830c8232d466581c518ee38e45df8d7f0092150c73b847707aa10942188da50ce2347a27ec4fd0bd20fa46614dc78226371c5d44e51891a352a6e3c02f1b8d38e6293877e9c67151c02783d49b8f371c63b4bcf81262f3a70dc6911c131c3c1c54d878dea09d26a6c54f005e33262938c06843b14542828616838333240e08cc7043a2efc6a68c771b16325c6c38e0198fa37be0e58cb49b17149c2a585df0d261dfa6c3c1131752332402c821d177e31145f28113175233240e08cc7043a2efc6a68c770a4e30f46618d8b1b0e307a6f6c02b1bcf01540404d4d9b16307c0898ba91992371c63e8059043a2efc6228be51a9a1a7c2e981c1198e341c11d8d769a9b362c60f81131752353402c805518fa2f9465a82dd0da535360898ba9043a35326c3c1631b0d0f4e02783d29b5f1a7c6da8064989f00ac0404c3d8056152c2ee8c079bfa02021d0c415077908760e08cc7043a31dc2938daf1992152c61e8c070d421a7c17c8d790ba61d3c23985750416177c64b83a1196930f60898ba900a6015c02a8c1f1cbe2f92603cdaf17db044c0408ba883c701140a786150532078c75a421d9b5e044c5d4821d17ca0154040821d17ca301c65d8cc90382331c2a5869f05f2379c3ab874f192e177c7038575197213e428f8bed1b121114661421d843a300c6038cbb00ea37940898ba90262313a10ec1131752011c6038cbb0762062410e8be500ea023c01380e3183e015c6d780810d3e174c0e08cc701b208ec6838dca843b011c6d78c3d043a325a61ec1131752015466481c1198e152c2ef824101021a8c17c86f50e9e09d47038575041632e42918c29057a332a10ecb85170608840a7821d0ee60ae41548c3d065e307c1ca816502ed)) (q (ReplayFast.packedGroup 6 0x176c014859b1ab21d143a9c1d3154d1d1601489f303ea2ad416e8a8900ae02042a585210bb637f22cdc5490ade158c5568ab500b61484603457f8e8a1e643aa88150afe3c3c2ed852d032e1b3c3a9859b08361bd46e48279028a05044ce80df14a526761c2817b827e050427a817a8e8b09cc3cc8755102a3c3c0148a1913da14b46d886cb0ba61d1450e80591a651d162ed8a190a5a00a46d88d790e9a1d1478a8a2c8e8b152c2ba42738f321d5440a8f0f0e8a286429685db005204fc0a08db10d9e1bd44108a1304823a4c1394745895e13043cc8043087a0c5c19482350eaa20542ed8f0f028a05044ce81970d9e1d4c37a87451b9203545254dc9848209d24cec043028a0504555841d133a090406a8a3e902b2aec2968a35032e1b4438f8815008601345058137150520a606f8a5a902b28d40148b3d0fd710741de47558f320c5c19482350982050c09f84af028a3614025843d0eaa2cf451a8a83083a084c4b981a101ee268a3aac7990bb601040a281431b0a00a43f582130eaa27fc40a8acb103708fc2aa805904ea37240d74815828a050c6c28807838a2c323aac41d0a561d143aa88058e3e0ef23f5c04b008205140a18d85144e27b450a852b0fd63c3450e47eb847e155402c81af0dae34ec6bf4799862e0ca411a8143063e05144028807031206446c28f2b004e1e643f582131e2228d450e825d0bb608fc41a47eb876212bc260843d065204fc18f8a3116f62cec5a8881504ba2b6c11f883101421faa40ac553006e071c0e48a0916de016c04085df0916381a3ccc317065208d44038145028606243cc8026900f201418b8329046a050c18f8145103620a4403825d0316009c7878798900f3c3c0a28141102a201c5bd824101aa2962403c815028a050406f8143028a3c740c58027075e201a787cf2f1e1e28c2414c81b100a0c5c19482350982050c18f84af028a10f41d78027031609744108f1d102a3cbc4148a309e5f083c1098ab69e3b3c74120823d15bd3c7626084b7095e12f4520823f14b520860a2814101bd206e4028317065208d42608143063e12bc0a2814115fe28845818aa31036085421e83af004e062c12e8ac3102a092406f8a44900b0c5c19482350982050c25781450282208457f8a211e562a8c10a881b087a0ebc013818b0a2620145618f1d032e2bcc365855b00ce174c0d7823b01be207c0628a4490372a8c10a8143028a206c20d841d15ee2bbc1d780270316142c1e883f707ea07ba795ca2115fe13040a184af028a06246c28027087a2bbc20e87ba9e2f2b2c11e8a4a905328745098a19047a084440a48219e2e0c5c19482351052050c0a288210422084c50c81891e56009a796c4431e153cae69885170a223ca6194831f1b593c966ea808090430c5c194823510523c5c79284af098210f46988820903b0d841c5481b8286051440d881d004d3c9e793841b082e289a793ca2b083a2cd2410c32902860c7c0a2814104b620544038027103e2014793881a900f0504410881d100e3c9e0628a4b083a284a792c317065208d40a18145075e3c8e3ca80269e43173c78fcd3104b53c5e0a1814514623c5c0138189156e083c18b8329046a1e5278ecd671e370fb41f581ee9e2f0c5c194823510522b6c518814502820ebc1d88b3b16a200dc2ad80671e362adc10785331b623c5c3654f1b95b60ec45a880670ab60ebc59d8037028a050478d8b6f03c22824040869f1e2f174c7268f169e372b6c1d88b51075e2cec01b85251e361c7c75a4f1b80ce156c0a281410db6382c78bc1af0e462962414c143028a062c013882914623c5c55b8f19838a2c8278bc20f0f3120a625784c1075e10f41d88f11042214b440e8829144e28a401d8f17145a17942a7869308e53c5e25784c1075e10f4108881d10523c560e98a24905314b41d883af006a10745988829166e07544ff8f1380b62e12414c2110bca20a2788cf1104261e62788cf0d143120560a18145102a204c0134f0f84222862786c1c514493c2e6988a129e1302840a64f078a7e14f423c4f058246125a781c35d059e0e2c780c7030e213bfe327858709853bf60c6818b04b53bee08d8121004d0af6230847a84c70af41314ef9875e0ecc21a460b8c0a182c28e4ef78a1e140c30b4ef582aa1d2421c4ef387ba0ff2778c0af02a912ce25c84b3092d3bbe22e84389ddb160c2094eeb979e130a774c33504d23ba2131c545034d097e131831d04bd3ba60fc82189dcf06cc17b4ee583663b8e11c825c8ebb09bc2cb84510eb903be23480ee9dc307e4062824a9dbf16e4377c36f09c619aa225c0c504961bbc2254cbb81e232ea76ec4c50cad3b6e15b86128bef17dc2364ed985ba01dc6aa4ed58bf2300a6b0c0c11ac11bb612586c90dd93b4e2dc86669da315142a086608d1f13143474421881610823aec3630b6e137c3ae4ecf89ce19d2766c1bd1c053b261b186689997137c6654ebb83360a3415f4ea589c20dbc6654e9183360afa744c5630af539ee2dc866a9cf30a2c1614e41896610ea6f9c6df0ca937be0dc82f09b97138c5f643898712367667486568e1712e421d441f8e16107a6afc2d31be619a2694c40b083d30c6143833f18621952665c5b70cd5331e3b8865482c3138406281609987118424a4cbb8bfe0b0a65cc40b089532d607882c4992f) (ReplayFast.packedGroup 6 0x15b456f4c439886159c2b58b8a934707a40798d7d180e34ec3a68ea70c7e19041db84af097a15242a78551134611e46218dc7896e12f45aa8b5d159e19b42f88c68934703cc62189a29afb00c42928dc69ab3016c75b4c43896e12f40a28d4b18862b9c24b8b8b147635f46f68a6298870f9c7508a9d826a2a72596cb251d422cb2603c0311c852c1e7508a10951316046eb49a396ba399c5ac41e983d22baa4cec4f502f107a60f48afb028605044ce812705c218fc585499d951a267454489a30173050c09f84af097a042405c810695132a340f48afb0c7e2c2c0998a6d1d46190458349ad8a7e20124ceca8d133a00fc4d1c13314d92676546813513f125ce292852715de013c551480588520f423ddc4190f7507a65108145028607a44028027075e2bbc01b83b115e6145c079853506520c5c4b9822f154616b42998415077a1c646da8aeb03a6338c561497383be2baa40ac4370b5920165108189154600d418b8329045e14640c581e90fd603cc29a8ddf0b5a105440a8db31e360fe457989f900b6201474e481583122a8c1fa83ef15de2bcc29988050e320ef2402c18b18422b0a3f5c143028a39aa3aac50d0b611c1602d86a10d3e34ec6da8e5d1c8a2c1c2f88b0a83d320145778a2103d227e43828af70efe00a40a0804b1546318439086a7010204d402c8aeb151a3b645614705900a2bbc0f489f9005203cc5108329062e1d54025822f154614cc38286a11a7639741de8b07082a1e6632d85ae8e0b050c25b84bd028237b4522813518862bac54687051aaa0b8424947558fd607a60f48aea81e71e64079875515de201602189f9009a1dfa3aac0f314422bfc3cc8755042a2a8c020804b0fd727e43bfc13714d91d5625784c1076e10f40798a2115fe10743cc8317065208d43aa804b15d61dfc53682b512e6268a3bfc3b7095e12f424089ac8eab03cc5108aff0f3200a4551841d0a560ef43908695032d14b640286d0879f106446040f381e61e642968a0900822adc1e78b3b00523c3c61b452d81e61e641e78b3b005228c42968ab704e7012c139475383be2c82296c3990da20be43a98b6f0a5a2d4402d80808ea70e6436882f91bda02046c58a5900b22dec410825915b514b61cc86d10e3e0be46f68c6114b2310c5b143cf8086013413cca0904e704dc54040f38f320c5c1948235098212bc0798279042609cc021843d0a5a1d4c40a875507f60fc459b83cf166114b62578043098210f413c80430426116479389a6879f14b44ce42738f3209cc07982790efe388c50087eb083a20544ff852d009a065c6bc874d079e28142f2854f0ae90f3e20a84af097a0f3c544847c8fd703cc3cc8317065208d413c877f042600a43f58815032e1b3c3568a911a6227ba548c08b01491fae26084af076e10f44d3477f8f3203cc13c877f098212bc54883b7083a10f43f54a91902a27fc29683f507d22814500899d8bca153c34981968fd71e640798317065208d413c82131a6227bc54887ea8eff084c18b8329046a1304257877e8fd727fc1e489ac8eff10ec4ce8a028eab3c9c460475384261d5213cc02913da010c0208a271e1e286413c8a2d03d2289213cc4730da21c7c72140f384e61e6401480f30efe28a42b387531e1e286413c8d6707d230dc5134753809604dc50a427981e628ac2f38799005204fc0a08f0f143214b43a986cf0dea3a4c13c477f81e61e646988a130052201c516805b01021a8434f8d790ba61dfc0e48a1d0ab639323bfca190a5a1d4e7878db1143103ce139879900520c5c19482350ea61dfc3f580f3100e29ee6988a54900f016c2f285210a9e301a079c05b0752084c014808b100e2a4459b804f009a2ad453e8181032e1b2c36786890d5a03cc05148078bca14842a78dfd1bd91fae014880704262d342f287eb0dae1bcc13a823b14f6013453c8821149e382c56781310ad235645498c7185ba2c4253dc4c1095e10f43aa8b308fd714842608143096e12bc25e81451a7635e40cb8aaf1b0a1fac5984807898212bc2b38d6707d210f44038d3104261d54525480780aa2a4459b8807047a341c6ea8dec900f015459b8acb0a422e144038aaa8eff1d4c1098799062e0ca411a84c1095e10ec638841b1e4e2d7c02785e5000a060471c86cb0d9e1bd413a823b1042294c02a8a7a8ea709cc3cc80290ea614b47888f1300521dfa53dc029027e230443f879708363c9c04e804d0d1203cc53d477f8a5a1dfc36882f90d9e1ab41098b851bda0024052841b1e4e294c5a483eb17c93c463a9852d0efe1b4417c82730f3200a40a281411ae22e146f6805b00b22f165278bc5159d31c61098317065208d426084af08762302544c55d18e11d4e13982130f320c5c19482350982050c25781450ea62a246c2804b0342077c21e8f11134629cc4b9c13f01ee25ca788c41d16192a260148aa100b2084c7888a890aba04bc555852b077a373e6e780809e23157420e841b155604bc0024f0d828a05045e2c25901bd1d4e0e48752952310745e24a89862e0ca411a84c1095e10ec002899d8836230240dcd790de5205640a804f008627ca40ac9ff00822aaa3aac41d118109ce194831f04e61d1669882608b372a44586857f85ba3842139c7990eaa3c3c40a85db04e615fc4f9859b10362a822cdc75504e615fc4f98799102a)))) (q (q (ReplayFast.packedGroup 6 0x12dc25784bd028a361421b8e8f167a0ef427b8dc5088627066988a5a935f07a401a89a300a215f4627805b00b22b3c0e98b108e8b2aec0ef8b248afb050c0a28a2d140a2d7c5a6802b00b615f43a2820f156a36147358b3693371a840404745945a28145af8b4d0afa016c01580810d421aac5488a7a8afb016c0158143028a050420c8b371b0a2ad41078081170a1a8c27b86f51b8a110c2288e4714a901464d180510afa28144cd814502860ec40c58027009a1d124cdc1e9134600d42be8051166e05140a183b10316009c0148a2d16be1e6455a81c5163915f6028803501e60ca418b85350afa16040e4822f0b5a2ac46d9457d80a2074c5128035162e00d426084af1b0210dc0288b0d083207a42be85e1164915f60f48329062e072411789af041e2a9a028c03500a20ec42608143095e05142be899b1b0a10dc4fd499b81e601442be8581006a14d42608329062e12bc1178ab1102915f62be89f5006a280c4f6805103d20ca40a18317063e051412e8a0b047e17844c28d8507d608bc4f9820f1335261650189ed098212bc21b89ff083227022bec1e9006a01440798535076213041948143062e12bc0a28985143a01642be8437025e020434f85d31a66279451a49fb81e614d41948143062e05144f2498583d200d402880f30a6a0ec4260832902860c5c25781450afa10dc4c289e58b0216b411781891ac5261601583b1028605143458189004e012c4c2805901021a8434f8d3b0ba634cc5b38b3d1506106460649858d1605140a183b10312009c0258821826e29a2345c02b0d162b4c5658aa10f330e6469c8c608d1700ac02c80810d421a7c6bc85d31a662aec1cc8b3c8afb3604028c035134607a40a18145145a28145af8ad70afa0164015841901021a8434f8d3b0ba60ef427b8743035e362c52a4035934607a401a8051145a2dc4502802b0d161e644108ad700b225be7928d3290430ec40a181450316009c026804b166e2ad41cc86d105f237b453d4799934601445028745826e29f2345c9a300a200d4194831f169a1d14345457f8afe2a5a345c9a300a200d45b881e9145a05140a08a6501be29522becb371b0a07ba280ca1d15be2b3c5328a4080a300d469881e906520c7c130814502860c5c028822f031206740e480271e3a1e7a0c0c25d104104be0158031144d014601a8329063e1d1401a80f300a204bc29a81e910423a2478e88d6825f03cc09784c11a8a04fc0a0817880a303cc0978535006a07a41948143027e0c7c25784bd028a16b428b8519004e14040c0847903a6077c12e805110423c742be8303021515f60f488e3116e09bc46a418181e614040a281430a6a16b428b8519004e00a4286812f030200d4194831f0afa072412e857b07de208434586a10d3e34ec6da87991cba30223cccb59170e311c52f468b8102016c588457d81e612bc18b8501028a050c29a85ad0a2e1464013812f027e0c9425e8051058211e408545018f3203ca097c535085216b4286812e830307a401a80f313da27fc6fe853513e614bc20a85ad0afa0604144c1d313f506064f98533041e06041d38a0b13ca0ca409c813f063e05044fa825d047e15541cc898512de1b2c367809d0ba6140437a82710d1606b41448361066e386a356c715035d14be1cc8533006e14b201ac1e901e616047338ac10a5e14d473684151d3a072463d89ed13e627fc1078399006a1b3c3568a911e1a27ba63dc0f30b023a740e48c7b1e2700bc0158a1898f705140a080f30a6a39b42c08e9d01ae072420a8ac103d231ec02d8f131556289c107808114961a843558a909e2731ec02d80f30a6a39b476dc4151cd702043508d3b0775371e29a8da898f703cc29a8e6d082a16046b8855d15822cc45148c7b0e420ef42998edb155931ee3538dc71bda2084527452f81e6399c56089a303d228b45028b37005614bc55a83990a661b4417c8b851bda016452a8f0d15ad14be502852f0a92159c2b48c7b15ae020434f8d311db114be2c08e6b0a5e01547868a548a5f150473684150b0216ac5608b3701021a8469d83bd0a5e196c5ba4ed98ba61d0c52a4e6781e6268c1948317045e399c76c8a2d005628340a2814303122ddc7888b4d0762358a788c05b1b86123a76dc1c91cd53b660798317065208bc0e485811d3b1574735c329063e3c82733c9a3062e0ca41178a051bfb077c4fd4c71952631c40934dc7805637b40408a4f00b209645674ac18a7e2b026c5c23b104135f66988a3e9ab32cc46a68aaa980f110c6034d4d80b63532621c0670ed9299604581cd888e0732506c5651d41268e0f480f30652050c18b8145134629944f689ff0a7e361411789f31b16282c2c08641141a196c2d54c09826e2c3453b804b0171301e6988a4a958310a47364a6583d203cc0a181450c8218fc6038d851582299451c8b29157a39dc6c5805900aa2e1c5718a5f05be3022560ca3b158239dc6c5805900aa2e2c5738f0d14c5299673384770be205140a18d850a7e0c5c192865b0c260afc0a18141026a04dc53282e185c2049a603c4af097a2c345a08c071689268e07983b70c8218fc4d184af097a27ec5068a11180f14f473385f10cb63b6c23d49a381e607a431f8641006235f460387191a7636d43a68ea7134638046218d591b8e2d626efcddf0ad215945734ddf9716) (q (ReplayFast.packedGroup 6 0x96c4f68053027e050450285511c161b6437a86d114121aac2ef8a0b0dab159c73446d18426179413a46ab9d26319a349c0090d2627d403b84b7097a0f5c24a89ed13f20ca418b81410d5608ec1208a0b0da208d45048213131203144d846d18ad239a2355c69313ea1aac0da80088d57002403b84b7097a0f5c24a88de8d27030400481a9063e0ca412d89f90ab627b404580531c9a3b1c36d84470e52282c7228e63142115f609a8a168a5f050c09f802d1e26316c50a41e9828206bc11d80da806b04fc0a080348013002409f81411339074629f804307ee201201ac3a302ed0026004803503d2074458b41e9898212bc00480350316170421b81e90652050c18b813f028a15f40ea81c7045e14bc1d88027010a0f92297c693166e2ad420c852e8d4b14cc296c52d1b611a4e26084b7095e12f42f486931b3e2f4c390854f0d2a38e4557469396622aac2a78e390a4e1a4a2bec009006a074451240df9662110459e40359a6200d2028c4c1096e12bc25e8a29041e2aba01ac3170652037c1178035001207a4079831f04b615f40288f1d03260f3c10786a51c721b4438f86ab1b3e3c5a355c7950b811a9652a823d15ad0f3e550823d147d064e2c08e5280a307a42be831f0652096c0c9831701be08bc004813f00a2144c40987e9041e0284556882f0a5236ca028c035063e0ca412d8193001213040a184af028a170421b8051079e009a2e0c143028a0ebc02180268afb0c7c194825b032600240f48a29143a284c11e83b1028605141e7879b004d0f3e04288d6832700d40f48329063e34c412d8193143a284c2218dd283270c7c1948d3104b613040c9831701be08bc01a800903d212bc2e084370afa1a9410783ce8d4b2a8436a8a3f0ab6110c045823d1d15170618f832904b6050c0a280430fd6009c28c879b0b9e3c722becaab14962b2c1078443047a267a1f2c9251112028445f418186520c7c0c041938a2e0c5c19480df045e03cc28484c1095e0ebc40a40df806a00240f480f309820ca40a1831f095e05140c48d85008210dc3f5802700a234c412d80df032639a478e4193906220cc20c84431495037e50e8a13088608f44194051876228a43dd8b30806b34c45698a2b001207a41948143062e0c7c0a2825b14a608f43cf879b004e01041178005041e22da004c1e906520c7c0a28141006a01440048b4907ca2d9c0c9825d15a6037c11f8a53088e236a1f2c0f30b0207a44d1803500a215f42ae85cf06520c7c78f819383d2268c01a80510afa00240e98b1680131cec39e85c100a20f9400480a308323cb451440a3980e2cc2004c5c10e761cf41f2845103d200d420a89a300a215f407984c10652050c18b84b7063e12bc25e814502820ebc6c2822f1d1e1d5c3528aaf16aa083c39184450de61bdc52786ab1af20be406f819301020974004818b0146009c07b804d14f11a9626084b7095e12f40a2814100b611042218abb14b6083c06f808104761a923abc9fb14511cf60a181451e26361409743e58e7601441f28a2901e637142a485530aae28d47508a3a87cb1cec2e0841503d2268c01a80510afa03cc20c83e5166229a40f489a3006a01442be85c108320f9439e8317065208bc0c48143027e05144bf8865004e012c0d28a7701ee274239ec41501e614d40f4832902860c5c0a285e1167a16042ae8e8f0b9616a411786770312218c6b143e58e7600ac0f480350b8210544d180510afa03cc1948143062e04fc0a28d85045e3a3c1f285e115762d5402d8dc509ee2e1239dc5c1082a07a44d1803500a215f4079832902860c5c0a289ed140210644ff8d85045e27cc747820f1416178422089b28b8303cc0f489a3006a01442be84c1028612bc0a289af13da27944f98d85086e27fc2e0855d031214d42c085cb0b520c9425e865b1d4219dc2fe885b0a3917065008037028a050450585e10882154c5328a5f13de1cf439d80df1a761d5c11d85c1077927964d783170652064411789ed03d2083c0288a0113ca282c22088c293cb0c5c1948191045e27b40f4820f01e6268c01a80510afa14d42608143028a15747478db3075e15ec6d183c51046009a391c145028217846e482750e46293a4d7c1e9006a268c028857d135e279451449fb888228d24f2c05b028605144f28a191b0a04bc51380810d4234ec1de84f71e5a37124f2c05b01e614d40f48329062e0644017822f01021a8434f86a31a7636d43838c63144e297c51a8e8f13f628746298f0a935f07a44d1803500a215f407984c106520c5c257802b13ca06443cc822f135e10dc5988a699d1e317c59e49af935e279418b8329032208bc46083af062e0ca40c8822f0286051479183170652064411783c5117d27960f48035134601442be80f309820ca418b84b7095e12f44f2822f155e016c015853518be020455d869f1d1e36d453449e583d200d44d180510afa279453dc1df16212796015805b1b8600d40f489a300a227942be482989820ca425b831f095e12f40a2814104ba20a252fc5e10882114a4f2c1c903be2b1c6298d31148d26be0f4803501e6268c028857d041e26bc350869f1b6a297c0ef89e51621297e26084b7095e12f45578aa703a6297a534cdb313f6297e5508c531af927ee1d7855d028605140c58027078a15ea4f2cc5f1a76082c01584c10286) (ReplayFast.packedGroup 6 0x12dc25e806f00d61254495405f806e017c0368a0900621b3457f807b16a2014c0068329062e04fc0a280810d4234ec6bc81a509ee153c1de8b6f082a072455b82311b6202f478741a5806e017c03d8b5100da2824018805301021a7c6da807700ca2a6a02fc6cd006e017c504803103ca2bfc56d8a09034a2d420f2c6cd15fe2b6c01b8329063e01d452c825b047a235a0d2c0530ab604d454d807114b203d6792874280bf2b6c3668aff006e0ca425b831f097a01a4037806b14b2096c24a823d137500de02f8a3103ca2dbc1108b3b059234c452c808b0a4a00dc1d384af098210f41948317027e116450483e511121eb411b804b034a2a0447680f51d6a015471544598592088425784c100be10f45188329062e04fc25e803f008211ec11b897913aa02844d442c98286051467c4221828a050c67c8221079a24a2110c32900be0c5c0a281431b0a08dc518813f07c9017e0f28b6f03962d8c3f98b3b04422d447118b7b00be00a472181cb16c61fcc59d8d3b0e9a3a9c5908aff073e05ea02fc1e516de072c5b1822116a2388c5bd854b07621fcc59d8525028604fc0a287eb016a093401382c904162b6c0c48a59156e017c124803b0b8109e638a8db0844307945b781cb16c61fcc59d8525027e051422c8815082a09e405a820b04422adc296c03b0a59205609f8145016e09e601e804504f11fce024842b1bd111660e58b630e4610ac59d841503ca2dbc22c8e7f14111166292803108b20ef2391c329062e04fc0a280b70176011c11844598062016c6e741e583962d8c6b8872316a2282402d81e51aea2cec0188edb08b11d4e0e58b631aea2cec018813f18ca02ea0f2c1e501e51c8e1948317027e05140f081e7001208c401e80b4849b050c0a2818b00f6009a0e5c24d039628c42278329062e1b3416646eb807a02da366c13f0282389459046ad8a6600ec3668db08b831ab46d8424f849e036a166c231098204fc2578145017602d40248434849b072c518844f0982050c2578145008e09340e58a31008e04fc0a282cd153617043a942cd859a2d4478c8adb039628c4194831f0dd62964221872315fe096c6e94723808e04fc0a287228ea72bfc391c22101691bae0348135141117061668b511e322b6c03883bf14b10b3678c8adb039628c4023844f098204fc257814500ea29641668b3b086a02f41108aff087e1a22166c07500de28240298a591e322b6c0e58a31008e1d4c5b78b2103ae2bfc11e87470bd21b6436d86f505f209d4040820b005a30a41598a80849b361421a8de88397026c0e58a59059a093456d42cd8b820b34344c75316dd0b361668a0900560164040869f1b6a1a8469d85c1039629640a181450aa2367c59d8d8500ea3adc5a845c1859a282401581cb13d204e455b85c116de149c3448adb00b230f40408e77183d1a260e58a59013609360a2814100e603cc12680d48b83072c52c809b0b822b6c0e780730011170655b85c116760ca404d8317046e0b3450480590056113c26084af013610ec09f80810d3e36d41f283eb1c962d422e0c2cd141200ac3cc8c6115fe1c840e786a71c022b6a166c1cb102a29620e5c44f098212bc04d843b028605140e58a09059a11142218b7b16a20ec42b3806f0b82359c59d8419010a1edc01345c180de010c2e083ed0a160f42166c1cb141212dc25e82cd00de01ac24a8944859b072c504844f098212bc04d843b059a2cec20c8934859b026c1948143062e04fc0a285c11b0a1fcc42c82370142207a0e5c44f098212bc04d843b06520c5c09f82cd0396002411a807b0e462d420e5c1cb164113fe09a8a9a8397072c166cded1baa022c02a8adb09fe2dec3448a9b005637b434f8183047a2bfc1668e1716de07960f28b20859b08ec16582cd1c761baa344cadb005601546f686a10d3e34ec6da8c5316a2218c2e981b105961a22431c4f70aa215645b78b830eb60fac7248b3a8d131a7c6da81430282314c5a88079024d13fe1248555088a34b20c1c1831d02174c0d781ab018e13fc08b868890b715446644833847a2362391c4430e4520c6271815e905f14842ba481580d234c2409caf716ce34cc569480589920d1432b47e995ee110457947bb975e1d5e66b838a8e7b1b44222844316a91cee2228a348e47223446180a112691b4626084b7095e12f45298a5b0882293a365c13f0d2705040bb41e989c6372c6698da0832f1b446fe80090d2627bc039872300a628244f68075140227d42ad89f3032e1b2c2e981e88e47002434989ef00ea280403989f50ab601c44f889f900a61c8c5058d331c7e0192391c6d10aba002434989ef00e227c403989f500ea280439f8b068e3f08fc72a8d328da3002434989ef13da1b4411d86aa8da327bc03989f9140a1b440f946f7859a26da368c9ef00e627d402980751402156c0d786d90dea1b4450486d71af238e44f98541001a04fc0a086f7041639f40d346f793de01cc4fa805300ea28042ad81af0db21bd413a82710bd20e140bd8a028d57050406d469393f200243498a0100f627d411e831f01820ca412d89ed062e1aac11a8a09042622da355c69314021aac2b089f9001201ec4fa823d063e0304194825b0dee0fbc1f58e69140626142f08a0a8def1aac29a86931d362802355c0090d2628044fc807b13ea08f418f80c10652))) (q (q (ReplayFast.packedGroup 6 0x51400182c900be00a4018802f039a113c2f48263086615f2131c13f028a02f411585c3155507360e6803680bf01fc01b813f028a13e413180b7039602d42e0820b04561c8402f83da8b8310546d3800684c713e413186a101021406029850084c717a401b84c1027e12dc25784bd028a34ec6bc86890b82369c20a80bd041608ac1314689889e01fc01b85c3880a38f22e0c037027e05142becd590a6308ac05a44f9806e003402480470afa13e420a85311a76369c5988007155617a46a6457d808e003426084b7095e12f410585311af2098e2398263155d14c64cd8501828a050402d805900aa2f1227cc13f01750b2601b813f028a2bcc02d80df01021a8469d8d7905920fec05e804912e63ad457743fb882a10cc6d38aee859300dc105822b08e62a8a06fc13f028a13e202fc69508e5000e02881430282017c0c580df0006098c5aa854b0bbe0b24753874f05f20204029805718e10b2601b8143028a2cc41d78049004e0b240298cc884c7016c1fd41cd9bd2001e21684331669000e0c58037028604fc0a280010052000c018802f005a14042ef82c9039a0f940398027075e356453b822b04c602f45a0842d0a46001c59a42c9898204fc25b84af097a051455782c91661140609f8145167a0b2455d43e5827e051452582c9147d037e02f8051006e04fc0a280df07ca13e601484f881bf01cc698405f86520c7c12e805f00b2037c5798b030ed61aac52244f9806200bc5778aa3059310cc0e7c22b0179045e0068d3081bf017c02c8329063e0974028809b0272037c4f58117001a00a402380811576091c4144117806e072c06f8b55098212dc25784bd02822d9c1df80db14b5037e2a88059006e04fc0a2823f0bbe34cc3b6871f0db21b6c27c852504161d6417c85c3010200a405e842d0866037c59a405f80a201fc01b813f028a2b0c5678adf00b6177c6a68aa10a8208ac02381f3034e02f415a842d15c62b4c291800680a3002402981cf00a201cc038805f022e0b2450e8acf151600ac2a78daf01010b26004805100e6017c0e7811700e21404097802b005a288451482c9146a28546218523144a3a8c51c4501801201c402980810d3e174c6838501047e14be09a8a8c8a0300240388a9c822f00240298afb145a2b5c5b8802b12dd017e02880370b0200240388073039e014c08b850114522b3c549802b01021a7c2e98d071c4e08ec02f8b5c8a03002402981cf00a201cc03880370b02045c2be802b07f7020434f8db50a9e3ada08bcb4d145a2b5c54b802b0ab61cfc0408b770d3e045c02f42c9942e287439f8a3a80a3073c02882c907f62d32110c22108b30c9425e865b0bf90fee5278af3145237b434f85d31c162b3c004805308b200241fd803688b328a45278b55188a14040e28b10859301440048053001a11642a7852f00ee0b2401580811b8a1a7c6da853100ca28f2298c009088e014c72281a91bbe00dc0e28b2c8593153c5098d4105922892297c54f0012014c297802b1442284c50e8e350e8d14be004854f00a636ea22cc00900a62bec5168a550056020434f85d308b22a5c03b8ad70ab61d0a22ccafb14aa28b400481cf00fe044422c807c89ff08ec110c5810441116601b8a6516e20fee2b48581037706d42e74051839e00240298329063e3c4c04086a11af201440dd83f7836a096a028cb4d15e601442398aac8377002403f81ef0376014c78981cf01021a7c6da83f707f60fc46a683e51cee177c51a43fb9cd200da1fbc00900fe07bc0dd80531e2600dc040869f1b6a1a846bc801b15f62ad45168a5507322e145328e45166e14c45b88b770d662dd21f8ca3f188e2aea1f2caf3148a2bec581854b05c3111c6e242498aaa34cc0d78249148909ce56b8adf1d4e2b2a0f2c3e903c9073e004807b063e01d4194825b04e601ec03a81cf1e3a235c1ef88de8307294c54a8a2b15a60b24015808b047a060a164c0811bda14ba139c31f001201d4194807b04b601e401b8ac3148a2bec5108a8d005631246f68b030d3e16042b385d31c4e2c2c110c66d0b990796214871a839f1b5401b41cb885a37a2079c143028a145c28c802680bf15942e74037806e072c5b180f314120fc45a883fb16de153c0a1814100be1c646da80650c7e2a6c5c1806b05c22c8202fc05f167607947328ab681e713fc01b807f01e6017c2018b5100b62cec0f28ab70a6600ec61780810d5a2b6c350820b00ee34ec0e78753001103ce02f8b3b03ca2adc299803b027e050409b8a81026a2a6c590817700f2078c1cf80f283cb079402082731411079634481e51412077459041e58312050c0a281e516a20ec4013807909fd079601b807f0ae6017c1eb8402822f08ec164405f80be2a0402681cb16c600dc1fa8b6f022e19045bf411780be2a040a1813f08ee042202fc1cb16c600dc1fb8137141100de01b822100f62d441d48077153601cc52c81e51412017c59d805303962d8c0a087f3146200ac6f6808b114a1eb435081b90d1a045c480422183ca282401b822114b201c427f422195b60794504814100be2cec01b805303962d8c1108a9b00f22d442ad87f3146200ac6f68dc5114a1a7c06282c98ba606ba110c22115b5060e0c1869e84430794504805f167600dc02981cb16c605043f98a31005637b4045869f19ce060a0f2c037034b) (ReplayFast.packedGroup 6 0x14d42c0855d05de16a42d58415085a10cc105822b00fe00dc219842d0aba16042e7823b061e06d4051430f806e10cc02d80810d5a1a7c56585d3177d01fe02d807f07b62aac04086a10d3e34ec2e983bd09ee371422185cf147e08ec12c8bbf15410bbe01b81d300ae0bba051c05b01021a846bc83d71b621ab427b8b3501463712177c13f028a02dc2d380b485c300746f041998aba0662110c66d08b1074e00480370006074c0dd80730aba160402d80810d3e36d42e985cf0b9608ec5df8e450cda2b9a0ddc55d0b020ca418f8dad0aba16040dd800883a7016c02f800303a613dc2a98a35170a1d120e9c05b1b75037e2a9855b15bd017e001803700be2bcc06f81d304410b2601b813f028a02dc05a8415041608ac3528aa283a700dc06f81d300be2bcc2a982c881bf00ac06f8a2085931fa46e242219e222c0c585855d1d41074e01b805700be000c0c08aef039600c4579805b096e12f400480811e221a7c3828b0b1b6a157c6718ac3037201dc24a863483030fd44d6405f80be01e4297405f80ae000c01b80091cae2bac05c877e80af015c001805f03a62baa02fc05700be2bcc00680090052000c01b8ac303022c0c6248247148906062b0800d0012004c00a85350b02088202fc00d0012015c0098015006e000c29a805b15d6074c1648ac3160606043b58a4480af00a4001805705de017c18781d316222c94523855305c10e86350869f1af236d41ec84f70aa636c455d430f801a091c004405f80060bbc2b1800d0012005401b85350b02017c6eb42ef85de015c00680090026005401b80030a6a0b240068acf00522b7c0c0855305c22902177c057001a000c01b81a900b20bbc0c08f1d061e1a7c2e98d33035e156c5aa430f80520202177c00d0012004c00a8535059316042ae82218a3a017e0cc805e839b156c69141999d42116208bc0590352020434f85d31b6a34cc4098c5316a9015e00680090006015c02c8561008e01140248029006e0c3c08b8a6701021ab4350869f041634ec2e98c631a6610547478a82822f016401480810d421a7c69d85d31a6635fc023803709ee14cc0d78abb0476004c00a85350b021474110805f8b5202c42d54057826e000c006800900ae01140e98a7280af00340048045104101461f7857a800701440018afb00be2cdc018805715ae07345a681990ab6016404081171db21a7a0ccc00300ae2b5c02c805100be2cdc018807f006e06640408ab50d42150411581a71a7607cc15a8e3116e90736001805715ae01640288afb00be2cdc0188037027e05140e6800d00ea066452a8081156a1a8434f822b1a76174c05e8e4d04e7105475641cd8762000c0288143028a073455a82638312011c01341cd80a2015c0018ad700b2017c0e68b3680af000c028814104c60ec41268273163a015c2bf42738006014402f8b3704c60ec41268047156a073629981cc84c700dc09f8145169a098c55a822b008e02d2131c05f166e14cc02d81cd806238520ccc05f166e04e62998031027e051404086ad0d42082c69d83a10179017e01b8049000f10cc6f4400380a201fc01b813f028a000c1d88139033200a4018802f005a0934003805f017a0bbc11583da833304e400180510332073413182c9076209ca187c13714ed098e028800303320ec41318273849a0124022830e84c7014400181390332073401b8143028a09cc6c282ef000a2d9c57b8ad30a4e098a139cacb1a620164139808085df14fc6c4427395de3c7413941cd806e001c0068de8833304e40018051006e07340cc800d00a601d40e58af705de2b4a0ccc1cd00060b240cc42ef94a63c943a342c9806e0ca418f8f1f0da906660e68525076e04e4028807f03322bdc13b804703dd09de0e58036833334c478e819900aa0204139c69f05f2174c3a78d0704e50666520819904c701643b641cd80a2000c1d8824d008a15bc29280371c3e04dc5368ea7150618fc7508a868333130425b84af097a270209cc00300a20734131800d009201140238139059217a41778f0d061e149470f8ea71c0e2aec541854d17162c9416f8df704763acc38e87210dea1a5413b8199070a35ca187c14114ee04c42cd42ef8bd201240238045076200dc1778aab14ee292c293805501021a8417c8d790e9e06642ba829d0a9a152c5a08b45061e2cf2177c5e91c8605043908d3b0d4e1d340408e0700aa015c2a68a3d14c60bbc708430f8b0217c429e8dd6859301440e68263001a01245778973048e397c52242478282379209cc05104c601140e6813901020164410413980a2098c023804900260734001809b05f21d3c164824700b204e2123c2f90e9e1a8469d83b1006e2b0c56582730bd216042b38e311c0e2b8c2a6853d15ce17c428e41398a4e1a846bc819908e60cec17c874f0d3e174c09c8d6f10b6341c4f385dd03f2091c18742c995562a8c55085250bd215442ba4263839a000c1d88051006e050c0a2824d04c6105421982c909f20204350869f1a76174c1fd8da715562b2c0c48747004e01d41f244f9828605140298059004e062455042c980060ec4126807f032207ba131cde900a1073600183b100a201fc01b813f028a00a4018802f005a093402f853f08660f5405e822b14ce11dc3208abc80bf2aac53b85410456069c15981f28007014403f8037027e)) (q (ReplayFast.packedGroup 6 0x606023822b034d04be211842f0985045e2a780310a4a3aac75a40f381ca17d205cc0591a0d01fe0268bea80af050c0a2826280a31604003c5670b95000e01b8329063e000c00389f900a227bc02b8a0300fe03cc5008561022e27d412d823d025e02e44dc412f888a39a450540b98006001c4fc805113de045c4fa823d063e0ca412d80f314020ec403f8037028605140c080b90312009c1ef89c48173000c00380f3140201fc0cb80371cae0c7c0288329022e096c4fc89ef13ea08f40c0812f017207aa097c4af097a04ba0c0c9f913de27d411e831f0652096c0cb8e57095e12f4022812f88f6270a08bc003000e0a2403f40f380fe001c0018057140601444f789f9077e0a244fa407f800e000c02b8a0300a227bc4fc8197006e28142f4807f1402101422180610a9e38f41ec8bf113fd01fe001800700ae280c50289f90bd201444f78197006e04fc0a283b100fe09344fa823d087e382c4ff86d908661bd405e820b04e901fe5018a0513f2065c006804913fe101c21f8d5b13e9015e0018007006e065c0e5804900ad01ce1058053807630da028c003000e065c01b8051001a072c001800700a201d4500807113e201cc4fa855b00a627e401b8a03181e3adc39f8a0b0e56284475e856509fe2efa028c003000e091c0cb4007825e00dc0a18145030200240e58de9086601440c58027076207540034051830200240a08de5030200240978037022e37a4219807f028a0ca40a1831f04b601441e7879b0f3e009a028c051006e04bc0c080090396045c6f484150866051409f80b5041601fc0a180f302720ec41f98b37166a009c2f487d48303020c028c051034a0022028c12f006e12dc25e81cb022e38f402887eb00de01b4034806b092a0224079c145027e02d41058de9082a00dc08b807f027203ca028c037025e38f40288086800f37a401b8145027e02d42cf820b082a045c03f8007156a2cdc09cc5330a5901460978de9006e051409f80b50b3e045c0e5806f00da01a4794805100fd04be006803d001103ce5988b3515960efc5254007827e051405b8415016a082c0a187eb000e009c09785250a5a03cc002412f966a03ce2f487d8800f34c400340a380ce073203fcaa315de00ec164400783163ca43de873d0da2001c5a48b6700bf019c3b5405793fe00dc216813f039602ec0148047041630dc4f9405180a2130425b84af097a2b7c5b38b55077e296a028cf1d06520c7c12e814101b6236c39e86d1088e2d22003cad31482111456f4003806e000c29a800700ae15840284057806e000c02b80070146060403f805f0a6a2cc413b8009003a006c02980810d421a7c69d85d301e601cc5678d3316aa16042ae85cb0a3a173c110823b0b5209cc0d740f3896e01fc25784c1097a00dc0018057000e060459882771452017c051800900a602043508d7907322abc34f85d303762d5412481c9159d001e03f805f00ae000c0a0812f01e62d2400381c9155a00bc0c18b550bc20664598813900a601546f28a4e8333062c01b8143027e05141d78433004e02f402980730416020452786a30482361a0c1c0f300fe00dc001812f000e072455685630316015c29a858103062cc41d784330a3a06642d441838a0204e2003c07f01e6000c53d80f300fe2b3c02c812f00ae00dc5568139000e2cc2079c12f039e091c1d88057049a03cc02c8055148103ce18f83b100ae0934194825b00be05140a181cf004e0624079812f000600dc72b85610b9e060a0e7c12f000600dc72b83b100ae093402f8329027e0c7c0a2805300ea096c0e781830456077c05e8415161a00c473541cf8ac239a20c1c1cf03062cd440980311e49073e09f814515762cf401786ad0102082c35080bd1a7631920c1c13f028a17840c1820b017a10540e78d330db21b6c38382f908a6020422280311495073e5508acb005e373c63141838e3e2a843568aca825f01fc02f8057006e000c29a8329063e002400e8183039e074c1268075187604bc12d8ddb1d1e3c7434588db0e76284a0e9c05700be01fc0048183039e014c00d801d006e000c29a8a290056020434f85d305de01cc5678d3316aa16042ae81d285df0ca418f8a4f03762d5439e826117ad04be02b805f00fe00240c181cf00a6007401b80030a6a0ca418f824d00f201d461d825b025e020435081df144a0c9418f82f102820bbc5658a8b14820e9c20c808b0f6a229c371890285df2c3452384191065060e029801d1692093403c807503062c5a0e7cdb3082a000c1778ab10012014c03f805f000600dc5148dc70056020434f86a30ba61c1c0e742ef9b661054004805300fe017c001803707d628a401580810d3e1a8c2e98707039e15740dd807300e22b3c5498ea11cb62d720e7c05316aa17846998453159e01cc39e407f800601fc01581cf1e26077c51241cf806e015c03f802f0062073c0038aaa83a7172c2d482210a39073e01b8057022f04fc0a28530814700bc018813f028a06040978aab085a073a03fc057006e074c0e5807f03a6016c1eb805f00ae000c05181c9022e020434f8db507e20bbc368873d188e2d9a177c05b01021a8469d8037027e05146e283a10aa6082c05e84150866318c59e41178282037e0398de481470ca418f814104ba036c06f83d71b8a1b4439e811715a501fe0e980370006) (ReplayFast.packedGroup 6 0x78a533c27b03660de469349e586c62792235c46b0bf929961438f0294c7193414a832e94bf144c28c85ca94b7007c00880b694b30ccc5254a55867e0fea257c345095d294e4b983a0949f06240c581ec8f071e0c3864a4b86c60e2a523c5d70c8529163608cd110621bbc06085b504c929062f886308edb0df43b64a3f8ac2147214fc5ff053d28f600680d892ff0dec4bf4a3b8be23bdc31849b38366344a3c3c1b30376097c364c32313651aae1bc81b304fe0c0435586c90f0e0904377861d0b6a3b8a355c30104fe0dbc271883102ba03040888a3b0375056e0ad81111dce074c33686aa94770c8c0e94a2d945a28a211cc1b304723b9c0b181ba94730b8c12d47838d8220c238ac1fd0f061e043618714853f064414f4a358a7608ca518c0f7029128b635f877b1a0928ae35781fa944328846724a2989920e82510cf01070d1e0e1a284c90d6e1dc4510471586de1c52169c2870f021e0c37d8703054204cc1694a27807e041a512c5030c2528860cb8d190cad28761b48cca943303a414b4a178d6e052a50ac5370c25284e04d84388cb313241a28659032d28460108013016d282e0238045057d28261b18cca940b0cd410b44ff8b8e13fa501c46309852806271836f02b927fe1a9860d09aa1982418c36f10610f361e681051a9d27ee1c58cd70f6927e61ee840493eb080c0548e4e93e717fc65a49f186c6137c1c5839117d927be2da80c104bd27b623089eb8782353a08fc11f1d9927a629e85aa93cf15b431a49e5895e19aa4d9c66d136527560d981ec93a306340c5825c938b13ac33a49c38dde0dbc2718c7481bf098406f825c9383035c77e421b8ca6383410d49bb80d2379240ac8150f6926e62a085aa936f193c73049b384a60bca4d8c46109a60f0423c49af8a1a16aa4d6c6d904bd26a608f8119004d268e1448cae8aa719342a9499f89a6360a36fc4db06a21b7a4cec5f11a421842371c38302461b8a3a9c469098503fe1a880ff0ea5266e19a838c9027183435346bb86f6204a223c28b088d17160fc85c48413082419742198d7608624c7c5411a5526261b1838c848b0d9466886ff048a059a4c2cce917310bd614582f4861f105c187424b86da16e4125497f89da048c0b649798ad618c22e2c5bb0b891b662b686308cb31afc32c4225814e089436c80269053157441449739a020e2a4b7c1fd04f608c2495c4df185901b6034806d04b522de19182ab046121962dc8c988ed70d943b548638a22145c2e547218c3a0444390485b868a33ba38ec36f09c61c7437741e386de078a42cc28b05e114be035852e871f026c1c74705868a132438246598ef61962383c4c9068a0c8c1188707045d20ce30882c08e0f163c383482f80d6049a414c55f0ce9208630f83bc8863135c218481f8abe18c2154c2a9065d0e3e1c7819683c707f412d8d27018216d440a8830807700ec0f1481599a61bba409c11f1bdd17261c085c88fe70dfc67847eb815a08ba17ac12305e91fa608a82d28a03135c28047d98c3a044417d47b589c636823cfc4c50836195a3ccc35d0715170607885c08eff048424c476d8c5619d2251c4a30cd11dae30f8ed2848b091433345c98b92171c31442d19dd20cd437282d08eb31504163475383420afa3a3c58f0cb6085c0c882c08e8b196c162473d863a08da39dc4df18a112be25787888e570f7c24c472184821c76669815c8e2b1bbc6b08830883b107464d470781361c1632b8d1b032d129e2538e408b87193c100832e861b02cc2e142d18e1e0e32122c30d048a0b42376c143051a33c236ac4c9068a1b540a5468d81a61a32371c62b05e91b7e07f8ef08db307b403681f48dab346c5cc46bb8dce1aea368c3c10579054e0a980b31dd51b3607c80ff004d1ace2708da08d5b335c0ac46ab86460972353c351191d1a961a78323055208ba351c5031d091a8619183150652166a34ac323062a0b02346c0d1004d1a2e14785fc8d130a340134629869e33c4687828f0a3917be26983c1087e11e22e2cbaf06d61bb22e1c4db02a917062ff82c689f318a427c4209881a103c104459b9a1e1714197457f808e38122bec19b03dd154e147832e87eb0fd4163454d865e343c100851c8a971d5c6d0453180920f52216c42d08b514be03481828a5b101c1fe806f1a95149e27783830ce91406081815489ff172428e44f98c46147227bc5b50bdd12f62318478896f080462c44af8d3a0e2a239c36102bd11661aa80b30469114e2e38c58888f0dec197444584021632221c77b0d3a0c1a21fc4b9086910c61a78103016605521fdc5931db90fd6191823687e30a2c5e543ef833607d21f5c4db1de90f962a8882e87b7153c61143d986da39ea1e7c02f0f310ef62718c7687430cf4620431f80b237320fdc18503f5098e1a082628483138c1204197868a065a187c03b18c500e601c8e3085df0ce467542c98dbe36aa144c63f196d06062a0818081e70ab4079407f8a8601fa126c3b1049909de1fc8eca84eb013c614427386de1b0466884e30482057430e8111092d098e2638f08849306e403481ee848f04040aa424186de19a2110c34509921adc3b8814b19762e620e9c1b31c05073e09a8c1c839b09b46dc41cb86d2263a0ddc379086106961918313033608c20ccc25d04c2023c64b4197899205320c1c3831cb1))))) (q (q (q (ReplayFast.packedGroup 6 0xcac190864b04b6295c2ea83bf0ace2d3a02fcad900b22bf4195832104ba2dcc699805f0db6295c17c8071189e39d451740a38c9a192c31882cb1872338a01cc1ad00020c8419389fd1592028c58783db00722c4c29285610ace0bcc0f98b1f164e18e41ed8567164e158458f854900b206bc1ed856103c22c7a01cc0a3161e0f6c00089fd07ae074458f81db0abe15745768b2f00721b6c0ecc729091d07460518b0f07b6152400089fd159215cc0f981d903a107861f2854e83a3193c324822307ca074459141d983b22c8c2eb8b3b164d028e0f08b1301462c7c000811713f9028e0f08b1315920cac190864b0312076c29d8aed063e15dc2ae825d164e08fc05189bf0b6e26f218fcaed1592193c195864d0642192c28e831f04ba2c9c11f80a3106e16dc41a431f8c96218a0f0c64f0c9a06241d881e1163e14ec51f41e1959206b400089fd0a4a2cbc2ac832706420bcc1d8857303e607842b38b27063e381c31cc5d70a9f0764591431f80b206be3a585d3035e0c7c11d863883c3193c32681890a3a068c0f045258c9a192c248856b0c5d088e02c8c3483c31934324863b15062caa0ecc64f0c92074611189b8835b00040d641c795922a3c589873f165d06b64fe8135151d018e326864b103d00e65648b27168a34ca000c00103c2077458f40019636174c0ee81d90c9e192c5768001035a154454780631c4e06bc6998b27165e08ec2924001838e07640ee8aed03a21d3469d80010a92154401c854e800307640ee8b1b15da174c00081ad1c1606bc0d8823b0596077431cc765149106b60e381dd159100e60e383b10082193c32684ad097606241ed851d159a15140d18ae5007229ac0718bc28003071c0ec81dd16362bb40e8874d1a76174c32784bf0c9a0cb425a84ad0c9606240008b4114860ec42b58491151a0f6c31c8545059606b45668e3115c906b670581ad04761d8c5268e3114c1290e5a08001038e07640ee8b1b15da07443a68d3b0ba6193c3258a4300ce29445998b4d047e14945ab4b4d835a0b2c3b24b3386560c8412e856507b6390c5994a43838e2d040ec832b0642290c12e85650c9e2d2632585ca94872b440308d7714852946705806714a12d16589806715912d065a083270642071c0ee82f30da52d060e381d903ba2c6c57685d31592382c5244b1b83ba076458d8aec967b177457a856716092c6e3a581dd038e07840e88b1e8a4b15942ea43db8c9e19340c483af0a8e14720e8c64f097e0cb425a84ad031207441d883db0a8e2a3429043db8c9e192c5878ea7000e2c9a0e8c1d1167a19243258b13161e14941ed8b1b09ea19fa2a7c54f0aa22b4259ec64f0c9a06241d785470a3a2cee2b285218c7e2cba0e8cb13164e153c2ef8ea70aea14845878ac9181e2c8c0e88b1a814708fc0514b378a4a148c5a1493d966e259c2cc893c966f165c2ca893e966b15742b481ee82b30d841998287070e05643864a39864628e22e2c0c50b89172632585c89663103421d4b2d8d6e216a592c4cb08f112ae25c84ab08f12c862728cc2963b134c23c42c9866609bc2ca82c8962313440aa4b0d8996336a1fac34f03360fd2585cf070b52193c6e047838f060c1a4cdc26f13352c1e19c826f0b2a36744cd4b03959e292a2d0c5a10c12198239dc3330715045e02d811688a70814229436d86da1cea235c29508d52bfe19480030b1e0c5c11a419993a2066257dc06718dd0b6616c84b292e70cdc4b94a638286298a3a4c2c10e920afa57bc3430ca92bce00f810892e725cc0a64aef9a361a3a3b3c3610ecd2bae34788bc95cf005c00680b495c715bc28e4531886614c22c6c2070b192b7e25c84ab08f92b6e0c48ada95871374330450186a2140255ec46515850a3e1478abc888f05042234adb831a08c24c4c33913112b5e2c7800295a714dc29d82c0959f0e4476448b7869e22da565c3530c1619820f8c189031607c2536c18914d92b1e3cd82690f2902f650580bc95870a3476047558a061d52560c36107192af63038c108a9b0d3c2a64abb88ce188424b441d883a328a536c18b03d514c629f85308c470df43118a6c956f192c1458bb0956b1b046d04aad86a204fc344cd0f0d120cba419c189031e20ca555c3391be520ce28d850b10651fae19a8339119905661b5813d02b11bfe1318d0113350b3e0a087eb02d9090e1ec8d1707f5056636086ff02ce056412182ce954711841394aa19a2e195a54eced5065d1b161b386c4953714d46954a838a8a184a06aca8301aa14723f5c0e9065d0b9e0ce87ea81d30b9c0744a2186ba288251ec03d1bd50b860078a3c81af003c00680d681ab0b8401180d481d303a42fc8296861b0d54186424789ae0d54056824680ef01dc6ab4a9789da38b2545c59515152a5619982a09527165417744a3809608ba122ccd10c8e128c1224a918672195a546c56b1b791c0e3da861f0d8b1b1438187e89517180432947e9850e1fa2390c37903660dbc27181d30e420bca14dc6e50d220a6c10b4a79833a29e24e0c0210036270222ec357065d10f6269843d08ba10ea543c22f0b0215042d44a838042006c06a4a81812a104a53ec01f0032036222ec3c108b929ee28286128d731ae41d04a79816208ba53bc5fb08d20a5a38ac27d06e60d2438a49fb86de27ea536c29305e529a613d81b306f2) (q (ReplayFast.packedGroup 6 0x84c50d4525897612b423c8001097e12d455780051a8e275a032cac515f22c04582806515e1148e324864b07461a0228bc64d0c96157c317451188c211e211ac015046a08c40478d628a130ddc4e244fd86460c5415f448f802a15045444057802a015c004448b802a188c27f447f86da334c5d74441866e1e62215c337149510861b8842088530dcc13e8d2688430bf462b43e5800200141088af8877f0cac1df4015802a1f4a1edcaa10ddd0f4e1b0899a877f0004118431f84fa0c7a1dac33907f50ece228840b09f90ec62288420875f041c5fd42b399d220720ebc35902a9008e1a380228303135423d41179a02052a011c28b05fa0b0a00ec3390f31005627a8117003a0acc1d784cf076610dc01180150b4e02d41da8649027e130c27287cc803b144408b8649077e14241d883af0af60ffc0f381d7003a00546f48008822f045c0c0864b0cf61a4c0eb4181827e13440c041ab84fa34d208bc3d3022e13d428b85110b9606ac430886910f611442db8b6916ce075a0d5c1ab0d0205d43c743d390ee06ac3ff839982ea1a0208bc4f50566142428b85ab075e13341d9843701660e643c781170fbd0efe1d783b10f6613d41fe439990aa06ac3f8432d89ca1252187c20f061e0e6218fc3731b7d0c3e40d827085f30df43c342b589d6130a159c4cd1df106be0d7885a847f2bbc1314223830a061c34841e584da363a0f0c4c9083e20120d5c7c503561f4a0edc10708fd0766078885a822f115c266811683af13c42798cfa83a30d1435b87710f3e065a0d7cd1b100906ae1d783b5099606ac23d81ad8bfe03c436a41ab875e0ed459241818c96139c67d411787660ebc77c84370b1e03d604d870480cb110403240b98b0216141304073829e01cc05d40a38a7a196c16d40819a9205f2032cbef061d017e2b5874080b70d14681880480571924325802a8073192c324867e8063193c19583210c96172c06e856904b500ae1d286808003000401581c51626062401580310a8a071402d802b039200e202dc641165500c6327864d07622b8a000c02b038a00044fe802b039200c401cc1c5163d00c6015803107b615b40e28520806300ac0e28117161d00b6326864b0ada18ba015c00100be00c44fb802b159a00b408b8ad0805b0ec432784bf065a12d425681890c7e2ba45468545010100ae018803900be00ac56884b5075e06242a384ad0c9e12fc1968a8d15d203d431d8ae480570f6c0278001006227dc01c81d7158a017c0ef83d700b600ac2028ad50bd21c9c2208ae10aca18fc574402b8062017c00089f700ca00ac0168a1f14d610ac03f80818c822b92032c0310072017c0eb8ac5000227dc1ed81df0c9a19244038add085219043aa8ae50afa2a0a018c0010062017c0328641141d019607a8038806300c436d80650e52338a032c0310ba61d2c36b8d3b00be154401c81d70c9a192405180b901020f6c2a383af0c9e12fc19684b5095a0624032852316b62a3431f8b8e8147028c05cc0f5166e2acc3208b42814719343248081030202e405183e915e906060f2864116b5028e05c83e901462d4a05cc54706560c6425684bb07a6186c23e82350359019603285750bd22cf2032c64f097e0cb425a84ad16962dac5468b6c806300e43268649010200e40eb805f00ca060459b80591a6615440d882cb017208ec0d5863b035e00c461541af8c9a192c5a3877d167d06ae32580dd1711060607a8641161103d632686490101019602f803903ae01943208b090a8e193432482b50c3211dc09b8a7080cb016402f8551007234cc03281ab16d217a407a82b505662e245428523005a15d42458e0081eb01646998547075e193c25f832d096a12b40c480f5171a2a345ab81af189e28dc0c08b7d07ca30843a541af98421a7a07ac0591a661934324863b01e906ae0d5805e81030ad4541406580be154470580591a6602043a5874f05f2313c03281ab817208ec32580dc80cb36d42a38a5d146e36240478b57181601940388a9e8103016469983db0a8e017c01c81df03ae0004327864d0c92028c040856516fa10a42d886410afa03d65418b888103028c02c8d3307b603d42b3808081eb0f6c2b881e516f9028e2f283e481030f6c05c823b0c9603742b8405f8072077c0eb800115fa281c56c805f01460f6c2a485670aca2d3c5bc873f1532076436d87430102295a051c05f0072077c0008a0715b201640eb8afd0c9e0cac190864b167200c4051825b14ae17542a480f4814700e40ef8001140e017c56c80590146020436d82f9189e312c517408180b202045bc855903620b2c36940818c9e193432585650efa17541658080814700e40ef8001140e04d454c4081847606aa02fc0810072077c0008a0715b201640eb8afd16e634cc36d82f900be2ce40188e0080bf2b6402c8afd16e634cc36d82f9189e28bc39485550a8e36245a7806500be2a62040c03903be00045038ad900b2075c57e8b6101462dcc69985e10db61c7c17c820b010200c40168b3914fe06b61598274814700e40eb81df00022d8456c81ad0146159c5f283db080d028e0ef8001169e07441ed80a3035e2de20e8c1df169e156c0008a0700b20624288856516f21cfc54c81af009e07446a08e0083a301c4015802d145e18dc53f41af969e281c59c803115f506b656c8afd0c9e) (ReplayFast.packedGroup 6 0x1e5413787d480c70e5c03142118c0220e2096c601101102e6300883c80c712d401c80b900c6142c28d84b50c92184c25f84ad0a3200ac2d58211042a04b427a8875086a0f941e085e7085a2c22108c50b0a36192430984ad09762e04216827108f904b6285851b0c92184c0c48595055a2afc1088b088173018c285851b096a1924309851901722c2429285ab104e2e042f3812c8a4b00e425a4063896a0c6432485190a16063c0c4830305820afc41985ab0bfe03c4081852500c620ac36a87e68a3f187c42344b5873a12d210ac21510ea165c42f42158b32165442e42138a3e08541098c3e8a4b004c01080b48a3f2ecc1088bb4896b06340c783bf065d10b643783ef8c0220fa1dfc0130036008409f80b500110ee60c6818f06922b6c56b832e855b210430088748533169c1ab8ada84f303dc3fb42778b522b6a138c013004a05d4083426186f227020f1c36106c620420e0c08703dd069619e8a528333124c24a861d0222357a0cac13f0c920d6468740cd8e1a02f624e8e128173205c300882a81130de40fe8261027e0d541978291052609e405380ad004d01b62288cb8807724f446088cb0b262332002c03b068e0c940028e90807700ec002806d011208ac3a2408986e602f40d28cf080db0dcc05e8cf100da0692039c45103c101b601d837303fa0d1c05e80050dda08ac162853d00e602ac058859f0a9e0664292806d166901ce002803b04560b1429e85ff0b1e026c1b980bd19e607f437685a90b0202e40cc80c1015a01cc0b9867b011219644b5890f104222ca044c87d113207a4442407392c61964449403b83fa33fa002c1fd017a0d1c1b980050d4a2bfc197400583fa00140cd86bc800b011405e83730dda07f40cc83470b1e16040018553000a10cc29f8e290c31001600284f5085900161b981c10b4a38a429a851f017a163c0018cf1055a08ac022814f0dda082c14c838504760fbc084800509e61444044819500e61b3c37a827118fd00160e0837303fa011405e86ed033234741b981c10a6a053c0bc8157017a1bb402281fd0b4a38a428f81990456082c1c2823b030619b400280cd19110016002803b1935033614c89610bd209c437986f11a7635e4740819517a231540668451077107061b980bd0b1e000c0fe83470aa6011437681990456160429282770aba07b205ec347064e19243268001058202f41df853d0c220d1c1938001057e0dcc19580bd045e053c50582c1077e14f407885ff0056193c32686490c9611dc07e819904ee19fc0b984f5017e070436a880f03c621e20e0c7e503c6200205fc20f0ad215741fe40bd868e0c9c00082bf01e20b042ff864f065619343248373007205d44f480bd0c22041407e81c100c621fc36a88cc817b193c193834700020b04324803913d213d40ba82bf01e217fc01584bf096a12b432584bb0a862b4c3078407086a021405e81ed036602fc031899d092e25d436a89b48c3709844e88538838307040cc861984ee096a05ec0bd14162bca305c017001a02da2eac75702b9174e26583c11a8a12e423d45c98b4e11622d8ca4b04e61c322cdc2691b7115f6234811b092d123e3138621041d0e2619c838882030d6426e81011de109e60fe825b1a1a123c1174117866e045c21541b181e22cb202cc3330992294a017c02f00b209e40d84575843e08a419745718abe17e4107456d88a2043a2b4c5810ace083a2b1c3c5015e10da2aacce90039126e272849a8a9b18d455b862e8a63012429883d50a861982049c5830126104a00ac0150a99154600a8aca8a9f00543444549802a2ab22a2c0150d99150600a89a889ff005427f4225802a089229cc0150d1914a600a85c88a4b00543144523802a166a290c0150d4113e600a84f8833300540cc451d802a3bea28bc0150c1511e600a8d50877b00546f14277802a375a11ec0150ebd083e00a851c804f005401341c780de14a20e0c04519b900c60718eae805700ac01885230382193425a864b097631a429041c19c5e00aa096c4f516d500ae0188523005600042b981ec806300ac2a080310c92193429181c7142a000419584bf063212b432584bb038214e429a847904621a0433f84f502ea10d408580bb025a018c4d241c1802a0004327864d0381071e00a80010c9e193418c832715a60706536851d0ac607aa096c00115522cac14e8a7480cb14d42d540638002083c5528a23042a2c02018c54103aa148c0e0832b0632000411e822f0c9e12fc3268321095a192432583270976018c179861d0a2e048c0328da900622b4c13b80c113260ef44ed4065807213d40e0852300c60c9c19082f30a2e0474091875b0abe01ac195823d0c9609746bb8065101a215c416847f10a5019600a832b097e026418c8001045e148c327864d096a12b432483270976009c28e803f008614dc29a8ad31ad21494032820f134226ac516897080cb019457a406380d612d425d806318da124c0968011010d070629184b506420c9c25d81c100c6145c1788e2f092907060ea84bb096a125c0e08523038d09de50a84790a7209dc2d5867f09ea10ea11ec4b506420c9c25d803d03aa021c037806b00d20bc424a806306420c9c1788a8f06560c8412d8b2f14922bb4564823d0ded15062918b1e87cb0f945b2420f8002083c2a08ab8841f08441078a328a83))) (q (q (ReplayFast.packedGroup 6 0x1e6c5d787bc821300dc1ca82670f520c1c38680cf0f221f3c36087a50f6a153a067c5130a360dec0b2816b070618c43e08e2d0f9100de3e78037073e1ea413383070e1e1adc0ca8649019e1a4c68740cf8f16004c012802106ae0d4c3ca80b504c61edc3e081070ba61eba01bc1950f16099c0098021006e0e6c1ab83530f521e5405a83070e1e1adc13187b70f821f3c289850b0026006c01281070ba607c201bc195002600940c78189006e04241f240378f42192468781950026009401b810714e500de0ca878b067a05043c88189154e1f5414e8b29074a196c067867702f61ea401b87e1162e138c2ec89e482130b0430681088c530dfc10a4623833e25ba020c1f3008207b2174c2e905c60cba005c05d0116002a30cc29101dd18461ac8ac28bfb0d0c13784430cad03361b0899b019a2c1a2bac37d0d910b4613482d08ac700042ba44db89b6158a2e2c1410fe5168618d8a388afb09ac2e24571831e15c2288c4ed0af91366265851080630114018442789b216821cbc53705b50c7618e83968127109c04944b78b3e12da14dc33b05350896056822482a704fc0a942d186be0b422e6c33b151517061998a208a670ccc532452186ce1c0a22ec26f152510a61b387e8872f0cac2904293852617f21b9c46508f5051e3ca818d031e099c0a3834915b6163c0018373072e08521b9c37302ea1f3a1b9c7db04ce06340c48349045e026c56d858f0e0a1e2a0a3c1470f521e6c13687d4842b192422e41478b821e540c6818904ce14cc0a3821506e6214421486bf0ef620142c786bd0b3328b441d4429899206340c481970742026c67e883a86e7062c21483730c96297a10ac64906e60852299c5330f2a1464289818b0b3210a45a483728b3317043ca85190a1606340c482670b321fb22e0c795070a17040a382150b82051c1c281b102fd170628c850b031a062413385330f1616661aa8adb045e02cc2d445338f1606541bc838106fe1e943f081e90f21147e1c0832e848b187c1224483898e25ca1dcc3b900c511d60f487a506f21e6c1f7c26d0ba23b7a1b9c37304fa0ee21f2c18f0312120a15bc2b7060907c62bd808703e10d361a98446842b004c0108267069a085414c80b6877f1744504434d831a0624133834d042a0d5c117434d831a06241a6822f00c50ac606285bb08a22f8a157c337098e052a0ecc18f03120d3c15f41b18f921e2c0ec87db055e0ac40c5818f03120efc23a81b106220bcc31587e0836306240d888190a4a21120d8c33706ba1e640d8835a85631f6c3e4878b0a16004c012851b0b990abe3ed87c90f16142c00980250a3617343ed81d90ab61e2a0ecc7c90f16142c00980250a3607643098107161a0fbc43741d99d261e2c3e481d9055e1f8410985c10fb50abe28f83e5055e0ac458687c08a3f187428f886f095b048c54b41e3961a208a0ecc7db0f921e2c2858013004a146c2e6878b0f921f6c2cc81d909ca0e142998461092e078c2e084ac83c70d741b181e302462122299c7c90f16142c00980250a36063c0c481090c2214ca2ccc337031e06241c5835b0e1e17fc35b885b01e22c341f785338b820b1a16cc5ff0a6507663e4878b066e004c01281d905b203c408382af0b3218ac109884704c2203c08a84410baa1c3c24e8a1685b321bc1c2850b0a362c3430982b10d020cdc3158213108e0984407811505b217520ecc7c90f16142c00980250a3607642e6c613020e2c341f741d9866e063c0c485ab0c561704109826107160d6c38785ff0d6e076416345c1869e0abc1588b0d10da149441145ab870a1a022ccc87908561c346688ec909be219a2adc34f08e9149613784430e610fbe1f782790da912d60c781891d2912b61098176836317fc38781b1058911d60c78189086b0b040d682be877f0d8c19b84c9077d0f961b18337031e0624264835b0b82045a1dfc35b13e6045a159c33905661c5a1adc98507150b662708866842705041f2420d906227bc3774067841a019c03187a90f2a084c17f87a505b21e2c23a835b0fb50b66033821305fe1e943ca80630f5208342ff83bf0fb60074386870f0d821dc457b849d1b420b643c843bf842608341adc60d0f81084e031820d00ce084c285851b0c260c140ca837d06f20dec3f0879b0f2211fc3de4213841a019c03183bf0a16063428d818f02ee184c182864906f61974197420d80c6004c0128021096a084c0a082d9095a10d43e780b50f161e8407b8107041a0d8c3f0835b07c9083609d879500c6062410a838717562fa45378bf70e1a083439c44ad84260b6425a806705fe050403185190a26146c3ca878b0f4a11d43ed864906a60f9468786310fc20dfc10a87d50b9a187c432879a88eb0d742648b070fa90b660b887ce84c30d841ae880a84271e4425a806700c6149425683050f8205f41b087c90f421e5426b8189161a1444272814f02a20b643ed826104250b6609f818d0c92065423a82d705b112b62928351095a1f022a7c6770fc114ce0788b0c8a4b018c0bb44b580c61ea2256c18f0312040c163443586660cd440b43e58c960e0c687435b8cee0d6a13cc279107d09c626f89e484c3098456342138c02084c177406794da293c031818b0026006c0c4808707f20fcc10a8c7f190230cc63c85330ab6019c755872483af13740eb42158f52) (ReplayFast.packedGroup 6 0x36ac262858f127202cc18680f1128a0a8c5d7819111be07f411b43b982e222421d6c17512b10eae36187810482280430e811108410ea60b98958873f15ac1cf43a7881a103c0c782f2873f352c1f3839b80ea060a1ccc4670d150e5623084ef092d0e4e2dd836b1dc10e3e276812902d902be10081ff13c102a605480af00350d6e2558436860716542fe42f589ba336a179c129152d0bc626e84610c1a040c23e42ef870618ac17a40f988d2046c07c8ebe85bb1cdc226407f86b2137429881d7009a01fc1ea853f0c21008e01187d085b31034012402380461ec214cc7710d6e216c16c8b9884f313947164261866616c211ac4c7034907b6228844880e7164c03940238fae008c22b844f04c20e141d383ab0f7208d43f186770fba0ce426281ec846b1efc26f82348047008c3c9829904c209e416e42df87920af20a4c3c10da226c4078865b1426052216ec7dd0cee1f8c3eb842b0e1a334450487be83db164c20f83fa81eb0f040f685ff0bde12ac2c780f51b4509e6130833900461e4c13c87e306c605c43c684c90f86132c3e5811706b6118467b427980461e4c13c829982e21e3213cc0230f26192c0a0826106721f0c3eb8a2d0f4614943cb827906b6016c2ff858f0b2617bc3dc427986ba0d7c3d38cf30f3909863d5817304c109de228892a84c31e4c011c0230cee1f8c011867d0f561efc3eb8ea50f121a741e985b70e3a0eac1d484e30f0a1a6422680c5022a1e743cb8a690f4d08d61d483ab0f7e1eac3eb8277141216dc63940238fba09e4130802283e3040c586402384f20b740ba8385004608d43fc87fd053204443fd84e51c5a18740f8824085bb09e43d584f105061c343f187cb15461f0a156c70d05050a761b085d485331c742db87f485070ce440e40238c8a04f41d683ab09920d1425286e10d6a1c343b786c310b60e8432a8da101e217fc011881d109a2c34427402381e204cc50088430046212a13cc27909c21efa13cc67b0f56139c19c83610baa1f2c3e18111022a38b431587a683e3191409e878103e213243c642778f7e1ee422887d684c31384271886a847b164c40242358fde19ec40141e18b260782112c3471bb9084e2b581c681ff053c251810c81231404081828b06a20bfc07f82bf0002111c048821302d62af2109c28b05fe03fc35d801a84230bfc73c420f85ba0b7c25941f187560eb437041ed89a61b545cc80f10ef20e3c74c41e3899e19820ddc27b0375076e1bc827f06023b920ecc3a3000906c618d8d10806f164c01b41958a7a160c0124013802615a20c7c013091d02fe00980be8113004c044418d802608d20c5c0130915017e009805e8313004c2a8417b802615120b5c0130a81054600984fe828f004c1124139802614e2096c01309f104a6009851c81ab004c28b4067802611e2031c0130e81009e009823c804b004c107401b804e004e3e7801b00ce06340c7801306ae2b6c2c78003042a19f401281710f521f543c884750a9d009600d8189031a019c0098357045e0a64508402189ca352a009c01b00ce082c285818b0026009428d818900c604b406a81eb0252184c01041298316062400d80d503d6019c031812d036204e206ac01b00ce018c09681b101aa04a409cc3030f5104b600d85190a160d5405982768253142c28d86130036018c06a80670416004c0128021804202dc0d88107082a13343d4834907262b6c1dc84330976120409440638036019c0c6818900c5035600d80670a26142c0c5818d031207b42bd83f901aa018e0318cff045e0d54141817681ab142c00d818900ce14640c680d5025a28442d48c26825b142c28d86130036019c1058013004a105405981db02510356289850b003606240a38067041614640c6851b0d7a07642d4814f082a06c43d48173000a03540968bc702722f6a0a3c01b00ce082c0a3412d8f7a1e44062879a8253142c28d861300260094083818904f210b45f9813917fd033e2c7870480c7006c0c681891c32018a05ccda119ae333201bc4c50711006e1d2801b006e1a1a00dc3a5006e1a0405c864b0702006c1d2803703e204a200dc0b90702192c1d280370a26142c009818d0036146c0c78021025204fc2a485230c2605440678873161a21ba067c037074a04a4325818f0a2602e41c0850b0a3604fc2918151031a008400d80130a92184c0b8812d019e21c4586886c825b078c41240cf874a099c2ca87a90f220d84067412983621ea205cc3a5006e1a04133803702d604a4109819501721f6a084cccd022a1ab205cc1b102f6098419c838d0e1a1c3c36087710172127426281090f6e10c43e04109825a194c3db858f01660422096c12d1b42084205cc339071a1c3c3b881b107122aac2c785ff0212053c05984b5055a0fec05c421382d60e94739821306aa05fa094c3a5053a04a40bf429d874a05ac09f8355053a04a401b8682825305ac01b8129073e0bfc1418177027e0d54340829d8c960df4687428382f605c4428883b145a1fb2094c16b006e04a40b9817b02e21fb4428855b0b3104a60c5801b004a063c141837d02510a0e01b8399006e06c40ca41f1827e0d546874195874a1ea20bdc171036105ae1d2828282530bcc178862b025104260c6818906aa08da067c2ef0f4100de01b83950f52099c183870d0d82033c3c8810906f2)) (q (ReplayFast.packedGroup 6 0x377231bc20504b918d617e80048c53146400d444b84d607e41b5840b0b76112a10cc263014208622f3c5e7082517b644c80a1119d179e2c5832e85bf135416f456988a217b204cc3bd013115362f3856885730cf42a642a985720aa230dc34f1d7508961b8822485c70cd4746407785c601da13ec3ed1d8906ee0fe81ba800b09f4002419986d20662122c365048902fe2c080be828f08ac0a3461986fe186a30bc0e100150aae15582368bdb16ec2cb85ec8b370cd42cd45ed84d617b22fec94911b616e44a6458d882216322fcc4791d85011e0d3804b008e075a23cc03d08f117ce30f88848a9f153c15a4395824618ac1ca45d38006174c57f45ef910211fc44645e58ac2124a2edc5b30a0e042c6e88bfc8bab02b40a780ee863f07f453c81fd0e6606d40a88a630901022613e831f037a02220e5c1cb1995167632f859d13c1174e2c78722856b192c15a418188c206022e4c535146916f61ee855f093111ee275876c810f118402185bd010d010e021803f08f516f6035806f1985147e31280248527119c14941b99c5e147a03ec1b9024a020c1ef807c8a77047430c451f8a3e15840f942938c4a0a4a28fc1f30a3e07aa00fc1f303d614ec6d44011803e004453e838e8b63140c5ea459982c605e22b5cc8b0ad232f42ef8cc08ad3176c2f28cbe8ab7050c6b6455783361a5467f4545848e15122a8ca63093d153e25d8a77065d026600d80ad0131153614380f7054110fe254843e8a8b049408e84808a6319b429845418c1e0f2a29ec461092601e47164539833625ba298c4b7031d14b64d881ad13d9147e29d857a8a3b07f431443c98792100a28dc339066e225a28cc1430ea5145e233849e8a27185c2f9849289031204285c0ab0035141e44780f711e513fe32581fd0a3d13e61b0873a89ef2e8c5d385d7174908762ce821d0c21134e2c38a80896b049408e801a895f274c4e344ab91ca11fc4a544a385160bea24fc5a50b3e0092240c4810035123e0fe827b045d122e1ee857707f90aa600082a887970f2c58e4481877a393a173c1fd04f60b9a23cc03f03ad11d6086801b014e075a227c01f08d22782173c35505cd02b605380ac889b0a4410a4437882614542868630886b0f7c1ff442d87be1252210c07500350fe622b83c107fd0fae1ac86dd0166169c27a83ea87cf344c0df8522815b02b400d40fb88ca03ea1f2c5a30b3a00921e9c61d0c7e13dc29343b98b7601b2175c2eb0bf2279a1d4c50718b90e263058de482130d8408440238c9a3652005c02300150b261fe856b0a590a6e19c835f070e1c3c3228b070b2a07e4164849f05350c0e2de86650aae112217cc5530a990b1e17e82c682b706cc17c80c102b507ee27085bb018a2ebc363806c83b31b146d0405b83b2256433b805a83b3257c0ec84df128907961a7819b051610d20ecc95900b6076433b895e83b30764456895907720764456895902e6246c19b895b13ca16dc4a2405b83b222b44ac83b912ba19140ec88ad028204ec26483450752246c18188c707a6257c325838312b6079446f8a2d11ea33cc6788909050a11041ae870d0e1e016c4b981670d6e164c2c8808d03f6216c357803301490796264835f04da07940d2838915561c3c47a858f0bfe1adc42d819701e2026c1fa43d386c6256c4a284af19950c0e264830312b50ea60ec83a911590eb6137830683b30fe41f2895d075a07644ac83e707a605d448d43e79122256c1f3891b128a0d841d6842102be057402e834504161f1c061814d1c1110861a2875687cf19ec0ec414d8d6e1dc40a643ad875a0fe44ae43ad87ca231c1d6891b066a0d841f3895b04de266c2ca870f0ee2253c32985ff08ba23d41a881030172084448443ad875a0f9e1f383f983b219dc4ac43e79122231c4ae83e7123613241b08b0712b50f9e0ec867b12b107664af81d911be11fc4a2414d80460d14264885b029a0fec07080330d510b1e1a3828b04420eaa106c28b05fe1c820ecc95f058e07644ad83ad07cd076613384e306de10dc48d81d911ea0fe43608cd1041a19a40d9861f12110fe63868a5887cf0fe448d41d9886e246c0ec88c704de256a0ecc1d911210b1e4af84e306de0b1c47a83e712360ccc1c6870d0d82334450088310cd219ac08880c10c3a16d430f89b31211107e0fe827b0b910f9e1d683e681f703ec4f543e7858e23d44af8891067a0f9c48d842d12b50f9e4ac889112be0f9c33e895c87cf1c5420f42c792be138c1b78421027e0d444ac84d107ce257432481e912120de41458cf3136e0cbc46381f7040605d448d8307066a1c34387878313ca175466886e5018216d408886690c3a344c0df81bd031203540bd858f058e064450243e789c60dbc0ba891b13120ce44fd870d0e1e24243608cd10ee20de41458a010cd2044430e82fb037a253c2808abd01520f9a21bc1e90d562422210c95f11220764463834112b210844ae895b0cfa246c216c69b128910860ec841f918e256c398876f19a23a944a241d9869e07f413d819b19fe25bc04d858f0e0a25742d38939083e076448d441f86de120a1fcc26f118e256c1f788df14d207a448443d387a619dc4ae43d387a623d419c881d129e1c3c218877107cf24e41fd895a87a70ce440e870d0e1e1b0437d877107a50f96270894487a70d5419f86010e2e) (ReplayFast.packedGroup 6 0x238c23f894883b319ec4b041c182e625820cfc1f112a5057e24484370985056609d859302bd04f608a8307027a05620aac4e1053904de17f85768263140c4d74057982e2fe40988b9e80772e5409b8be6801306ac01d867d127623242cb89608007002402b8329062e000c2c782cc817b242c47b80bd12c605bc45785210cf2259205ec16f115e242c08a8961017a259432b8946817b258448588f702de22bc08a833f050e0d9c300815501e20a8461880bd0df1055647b8601069605bc457895109ae0cfc0aa805b033e142430e842903b21c040dfc49d198d067e47b805b08c213ac325894709c2054c6d088c90b9a1b0a0cec96112c6164c49d418592c606bc449416b8b2606ba0afc345047a06bc382876f00661b040c2815d0c2e057a0b4c54d0ad617842f48cc4821713840ae410586a61834082821081cf0de431681be81970dbc27182990f021b0c120815d0c3a1a4a017c345067e220a006c1b314ce09ec017800d033a1b541aa834906322bfc0fe8cff0376134c0e080d1027205ac065822d044e067c0f7810b01ce05a415d817e845b299c017827b0daa06cc006819d03760704068816b01960c4c0e981dd141a08ca0cec19d010a089a0e0c02f14ce09ec36a8355069205da006c02f14ce09ec006855d0b9215ea006c02f14ce09ec36a800d037606cc116822904920702116c27b005e08cc38d819f14ce1b540068355069207f467f81bb036605dc0bf80d1027205ac06582db03de042c0738b24801b06ec533802f04f61b54189819d046606cc2d88d5d001a283417d400d801e003473742278dae08ca0f7c56508aa14ec0a8862e805f00bc0f7837906aa07f409f802304f6299c0dd815105d637940cf86230a6a09220f7c02f025b1a040ba867e805f082c0dd8a670c160d241a7822d044e09ec0d98a3d03de00bc2b98331013604b41c481970d7e1dec257823d145a23ba257c6ad11f10e2636d86b70e1e10ac3b3896b116625541ca805a825b225c4418319062e134c300812d071225f44c184c5056625b44c084e90996130c230805a8713164c445412d8662194c3ba86970c86187402d80cb024605da017c6871bd601140248a3d06320c5c26981b307121a0416584e70b8e0544096802f0996280a017c5fb095e16cc3688bf518022e4c5f98c050a5615640174389836634741c4866d0196048c02d46db946223ea305c27b14ce06ec0d981fd011e182c52d8deb0dd606340ce86d798d614d40f746d583fa2a1c68646d1821612bc2d98bfe8d7718ac35d4435878227b40718d55105e10d2327c64d0c9e0092367cbf90266305a02ec05d02b90a264d185ff0c7a0a2465846cd8cde18ac54e4269923a232413488e08563036c158451d89d614721dec355077a02b411742b181ba116c470893b12c222bc15889468d1b1a3447245cd8ee21732364c70f08811b1e50489428d8b0c044ea46bb896a125a297c90f076a240a25fc3e512dd10f6206818e87c305f42d386dd01660c3421e860308ee10342078eef004e019c25f83e10a5e100a357c4eb0c5638b2356ca2d11290e9e1d388e48d0723942be894a8cb310cc72745fb938e03dc4bb451d8cda125a175c3550cb100b601682ea889b050c226436b82821472076c0ed06d507fe05581fe829313540a4431f84b20c7a2cec6490b3903fe07f810a85d70c8c175444f8286113a181c4df06050bee1be82fa8bdb17b44a045bf8bfa16fc2db88e28413130410445778516074a251c1450d0506f61bc81bd094506fe0df84a2895312a438545498dbe152225fc5770af20092213c9ed079a03f400d407980f20322101c2031c9d0f3623083cc81f30dfc07c86df027227d41c743a7818a252a1cfc50f14490dae2fd829681930e7c0648526841312fc104411982322af2177c2ff05dd07fe0ff8e4e820313b41ac8649028204044cf8427074d0c7601e8e0482c30dac0b0414d863a0972061c4c9160d0176061805d0299032e18980ca8d23003408345a38b461824308460586a61d1a2abc461056912862068026879718344d84391881e006a118c6050731088e30483ca839b0574360870d133504f638684a11569011e1ac84dd1da2011a070c6fb0d2207dc118409f866e1dac1c881cc801704f4271833706c6191c21589e50e1e16dc11184e3066e131c1b1842b12e60a7408b870d013e0384360800b02bd0ee62288d2884630d5c1184187818a0ee20c2c185030e059a22fc5b707b50916122870c84ef102c2db827688971144270844a84c7138c09e864708be09ca0d6c19b19fe155c0d684fc8143131c2cb80a104c62ea41d846a9825a19d2352c4f519411a8624a849908ce37c44d6466186ae168c29b86608d3f0d5c2d18622889b07f41bc844c855f3404157469b822218ac13c4695827e0d5427f4693822209e20adc30102b50e1e19983868d1f05ec0aa468d84da259a32cc13f0cb213fa14fc2ff10b108c6118829f0cc11a2e1d088fa888f0d3c223468985fa2f3213fc28b05fe204a0adc37704fe056a341c2030c71197e19988fc8cb30a44173813903750b0e19183150585195e2db871c8a970d842a54655999624d210cc59704de0862252c2630d1e225a22fc45f0949190619a8333117118de269863708250c2e2da847a84330cd437f830b043118fe1b1899a8c772bac490463986f2)))) (q (q (q (ReplayFast.packedGroup 6 0x262a066c0cf0d6e24b40468889019603344e6417982f2277a0bfc13b019e1adc4ed8993019a272a0bcc13b019e1adc4e780cd132d04ee0b9892c819f1afc3bd86b519a224b404688890cf619f468289dd13be05cc4cb8ea513b103360f480cc811b24b40ba808c819b0eac480408d8066244a02ec461161500ce0fc893300ba24c449780331a5e02341af805d019a25ec1c6870f0ee222245cc86b7032e026c42d80f1100a24b406782171251033e046835f125e00cc697805d019a25ec1c6870f0ee22224402858f173217fc35b885b01e2065c04d8d050e6205fc4d383f5139103364968171114a24bc0198d2f060e1c34360808d175e249a046c8d7006704ec49680cf0066082c0468361033e033458381790222016c24e870d12521b0413c8da10c56240209dc0cf125a19dc49840cf83f224ca046c1f9126622944968e37033e01740468032814b0504273864b133e046c09083cd07210236292893080bb19dc496403383f224cc01988a5125a017433b88bf12620ce440e8695050a24b433b8931033e1c3c37d8771076a249418680b301e224a428088ed0c022a5202ec92d0cee222419b803300ba1c3c49884c9117e22940fe8361071a099c15988ed19fe066c04d80cf0d790176444893100661eb4452819f124e0824270836100ba11ca019c23b03f224b40a088bf126605c4325819f0cee22244bd89310276191451688ed19e61714480828506ba0074386870f02ce1adc3b8819710b60ed44028033011a164451580a4842f163c2ff84f515be364a104c6c10559079617f81e483430d8c39d870d19a2138c12081a1053907e60cf836303f22224215870d19a2332c49341f9925a05c445281e9120207e41f788d683f329a4271836306f208340d981f90e1a1b046688a4502ba090419187d883f3207452c83351341068e271836f0d82334450086690343044430e818584f2016a0bfc931006e067a0bcc361067233b41c6414b878e087a08fc3811d9d02f605e8008820b11fc4a3400982f205fc0048679020a0d1c449800906ea05044b1814b01e225440fc81a1030a068c29383a3000a13f42d78131023e0be20c2c1a1112600240828963029603c44a881f9033e06140d1c3a3058a183c10f4185830a0e941d1800509fa232461285950da61b3a0d0c893001204144b1814b01e225440fc83a5068e192c1ba8209119208fc49d81a10346085c229821f0a4e063c02d421f8cda0a3c0a84217828226e44c78585136e0a3430c42098b8a0a9400241f989de192c0cf8375028207e40cd834705021c1c1a383a3057d07e647083450c8a0d1c09d88c903f209ac3988595047e1dbc3bb893b0dce085c0c8818512160d940b3805b050a08244cf4185868e1a220a5c963112606144a8819d00b6047e296892c820b224c47b8105145a258a082c67900130414470814b1216016c004897e82330e9447085730d890416449814b1216254408288f701ee25940cf823b0b72016c1ba897f0022037417083a3075d04164b28239033e0504145834705fa04141ec87810dca0464110896282330bf41a3828b0c9227fc3068225058207dc10f88c9068209ac302410582320bf41a3828b11c2047c01c867f0946041400d414b92ca08e40cf88930c3e0da433487810f0a1adc37d87710d32016c4968951029617fc15c8b9911ee18344b1414b88c2251c2db84ed047226c449d84c7047a102c2288963089213541eb847d033203c4184814a852328244a341d98992076211cc4df128d074e04b832e829b1ae415c40e18c7a32a202bcb151632137432d827b01c101061c08151029900261d28379060206cc0e9831306460a4412e81790b3208e42b2866d01a604e45068041031a19fc68e85cb1a4a161c04281eb009e15fc0258d370012015a0e9c5990602074a175c64f0a450b6e64285e119590b3664885d919250136013804c845b0c142ed404d89b2013458640e9893603a46614159868a08b40ac400b87de002a0acc4e30c8e131c2c9834508be056215dcdff057632cc2f18cac857737fc15d85dd19550aee2ec8dfe8543305409a8b9c84c316941e18e0e84870df4354423386221cf2116c4e30485089e64e8ca308322eea0ecc593076608f20e0c54303c505860628c7d02c102be19480ae833f254c4b0819f116205cc48f81d9038225a402d8227121a187c58184df129107664b0819f116205cc48f833703b1089e4b0819f116205c444a8173123e07044b4812304f218744a4842b09be2b3a0e0c9610382089a0ecc171112907060e0891f033e22c44b08171112a12bc4a981d9121a016c177829912d21c3c21541d992c2067c45881c1123e05c444a895308821c3c14c805a8383067c0e088b0833f016c0cf81d912ce08b448f823312c109262308469021908ce0ba86ac845b258427281d912ce067c1b0822d121a1cec386895308c209cc4b4862b04f20444108422d833e07644b38115042318040df41ef86f20f9a0ecc95312c2016c27281d9123e067c23081ef04c225a20f7c67712c1076633e8960833f23e40cf896903d2243410681ee833f067c2ff896103b222540ba891f042206fc113c67712cd06fe19c8283053a06fc387421192c2044408a890d00b618ac13c895283b3258474b867b123d067e0cf81d9123d067e47c89611d2e22540cf805a83df) (ReplayFast.packedGroup 6 0x1442b785cf01be00140108547009e37d4000824d1c5e0fa4028875101b215bc03d840d0b02162477f843b1a9611a44bf8481015209d4112817681bf00140108547009e37d412680510ade01ec1ea85cf1dfe01ce2308d4a80a30364000804f049a151c039813307aa037c0098463000a37d401080510cee2c2a06fce2f07d2070c0e281c9000a037c0cf41338ade01ec2198423085e080c002817f003501ce002819f0002151c02781c9049a070c71781b3026615bc03d81a9076e37d4010816907aa352c2308eff0986172c22784090cf619dc28e814b0222049c0b8814700e614cc4878a2d110905a671781c903860364099825704a601ec0b4800108b227d42a4827482d315bc03d8d4b0042151c0278df50002093471781c90386071406c813304ae094c0e3816904ea0aa40b784c3090e00ea0b7c40d081e172c1c7867b02ed05a60ff8481071e146421281ab02ed01ce48a8917124201cc443414791f623c4441807311dd015602a80c682670fa407740d99c5e0fa40e181c902f2096406c80ef833e05a42b58133059903662b78ea901b238cc217817904a20954000804f049a07142a3856f038e051c0c384b102de03bc0d382290aa103be14682a901dd061e21784230002130c233849f04ea0aa401d417f9a96008428c417981b238cc0e28001009e09342b785470ea205e409d817f0846061c24280db09da0fc42618517034d061e2b78ea882ff151c71780d91c6605e409d83e90ade3aa43a8856f00f639d40bec4a9094e10ec24b840d0a3d05e63a8856f02f204747544179809e093406c8e33000238bc1f4856f00f6006c047813b1d723aa40a3c487091a04ba09dc4cd0009036609d847102ce0004027824d1c5e0fa40e285470392036412c825504a20aa40d3814702df093403d801b012a001401084c2828f03942b182bb033d036603d8001009e09340b3813b08ee07140e480d90ade01ec6a58095090a0a2209dc1c50ade071c01d8001009e09342b7816700f6058c0a3813a82cf132c002415b84520ba209dc47d1ca204ea0a3c4611d5104ee6b5846e826715ac2ee85e3192900862b7807b004104662df85fd0b76239a082ccad1942178464241018b7a3bca01dc03b026604d45c840f98c0612f2070c4070065037e06882db0d49034606f80d11905037e2f485df1949034e20d841c81a3177464340cf9b3207041e840cd899e001205ece9f1d52096a048c171000900760b9801c810310140194047844e2edc20b8bb880730504261809502d900262008032800b001400e8684800b001401c82ff003a05f40048039000a0a2c04886e313c50076004801d12ca05bc4578039000a011c10688e0808f002400e804712c900764a88039000a002409f8351156e07dc17e828b0a02040c13f86a701362f344b185ff0336064400e88c90686086a02bc555076900160408951003a001448e890b06ba02044b18339001200e44a8838b0e1e1dc4280809b1522131449d843111920b4447080390012015c0be40058746067c004816f115e020401c89510a02040c00288e1003a251c06d85bb018a15f45f08bdf1192186c0c98146803b067c4b18039001216540ce8431119100160408963003a067c01c8005119216541a18009074a135c081850102de22bc485811506ce0ddc325813f128e13840ae86c30ee20fec329893b0bfe0b0c06f805b0ce211847108d42803b259400e800902de22bc0f4890a80af03e402d401d92ca067c48e80570102258c48e801d12150206004803900b60bc44a840578e1a3344148403992a200e4343803902fa00e43428039123a251c05e890b06ba23dc1438009060a067c0408355066604fc1f083831276116c228879916322c54386870f02ce07dc02d8215019a015c00885f4819b192409f82f5194e1b3407040bd833e016c01c891d11ee0ccc1ca8d0b12c9022604a8420810323dc01c891d066602044b2823913ca251c2db819e810300e40be88c900722474040826f033d020627780890702232401c891d11ee067c05e8963075a1c4c3b0805b128e03340b6897f02220204485893b0b8211441e940cd80b6022400480bd12c6034c068803312a2019c08081d705be323205ec19f119223dc3008595007224742218db68113232401c88e104d2251c0cf8039123a23dc2cd870d19a20db44b287130ec21ba41c98569053622bc49d896300b60206004810112a1011e0b78105115d00e60cf8951001205bc45780bd11ee251c01c893b08a202044b282b106de16dc752827704761e043c280c10ee21d8452a89630c92022446480470b2e04642f54081807224ec004816f115e251c27088f7017a19e44b18a550ede1b0439a818702b6238201cc05b074a251c004816f115e02f401c88e101b603142dd830117b22f8413580dd1192151435740398746002405e837102de22bc1a5803901021aac4b2408188c2135c09f847b056a15d4207832f0d5e04942d08de5010102361a8868e8103019c04040338066244c4968173125a19f4066808d1112033c5148930819f23b445280cf125a0234444867b02760b1c499413b925a19f449840cf819e240445281e91265033e33d892c819b24b433e80cf0d7e1dec35a8cd1125a04ec33d817902fe065c0668932832f0234444867b131a26644ca8731130e26440e58ccb0c6a)) (q (ReplayFast.packedGroup 6 0x1a0466f84ff0192156c07985a9021a0f041ad401f801205a4182803f04f601fc0fe801f19be0972037c00509ca134409f832d02e6130a01fc05b000a0024044835503fa05c4268813f09ca033c01f8249092a125c0378ed50baa09ec1178d0d000228342618d6b04bd033e13d800506aa2c440b884d113760c342728009011207f409f825f04b62f3c18d832107021754261806f08ce1df424c4089800a0d540fe8171025603ac417827b09ca038c6cb8b1104be096c190815280ff0014004835502e2134409f8649083e01fc02d84e504f601c4075882f00d6130c0718b111bca2f3c12f4071800a107c33b805b04f6139423c80710bf23ac43504071800a11e4041808916420fb41ee807081130014272864909a2022203fc005019e00240b48305083e0d5433b817109a204fc02d84e500fe1984173827b03d603a40a3849b08c2157c3188a4101f21da40f18127002e037a0a3c00509ca0d546fc8b110456184451d851281d3001427281470076330c086407f800a139432484d1027e070c03f849b1642057c00b8ce0819f00240b48305019e2ac401140cf801205a418280cf0ac2008a067c033083e0b9c02d8071800a192426884e507be01c4044c21d089e11d2038c00509ca1924268813f0b46118407c82bd098600942088066804709ec0f94009837a11341bc813f03fa085420f83550046299c17381bb04f61a7c0388009043a01fc23a802500d201d42ae81c28013001422682e70376299c20f827b06aa19dc324813f03fa0de40118089017a35ec17b80e9019e0d5400440e983be157425f4009800a01a400440cf800a0d541de81df03ba002627a8005001210140674071800a0d540388c13031a11d400980e88387100c0194193832600120dec13f03fa0de41aa802302d20034533873302a21a02027c04f000905ee1fc800481130014272808882f306a42bd417583fe0e3a0b9c0751ad505666cd843d0909025604a808f1a89051e234832c822b05fc252805881cf09b444040c78352349204ec19f00db0164030801d01aa22a2030c34507f61dbc39a8cd108163a9422885b709be0764181836d00da112404e8061018e3a1c75b40d586de056202cc00501aa245402c867b128101660b988a701ce24fc02c81e91205016602c88ef01aa24540b4888b02e60b1c45340e781aa06fc48a40d581ce03540e6888a81cf250402d80e7023224fa073c0d511160cdc0b988a7103a1c3c0028299126d035602c88ef027e05cc4538115128207a44818175127e192406a870d103a0cd44608cf3033e0fbc46c40d580b223bc08a894102ea24fc3248173114e07a4481828b00b6138c1a8813f0d82334450088311d921bbc08880c10c3a16d41188179094618e40de820501ce07bc0bd80d50eb2051a0bcc115128205cc45386c1038620c20bac173114e00141418179126d045602c88ef000a0d44268813f02e6229c32584e7022a240c145837d00b624dc230805080b305d448a8173114e001402c888b126e071c4a08115120619dc49f82110d36016a02cc937000a05cc4538175122a0d8402c893f09f21c340d18119128105d60028175111628b433e893e837f19f40024173800a05cc0b88915111606fc48181d71282074c33b893e83af00140b8888b02e624540e6c42b0e1a33441b18655033d06fe0028173122a06fc4a0817111160cdc4f88934837f073449b411580b6046449f8005126e04540df82110bfe07c447741d3945a23bc0cf852503ca23020e6c119127e00140b8888b00b6001433d891505320e5438784411205072e1b081cc80bf10ec25484390966103402f832c82ff071445e805b0396233c4628461000a19dc3f588cd02fe226c141870d0d82230c35984e111760a7423d81110a3905fe0028171072a05fc43f86c91175072e0e288bd000a072c44d81d3119a0a0c0bc88c483a7072c44d81c5117a016c00288c503461c340e9881c8397071445e805b03962334462819f1186137c2db89e503a7190417881a68397071445e8363000a016c19c838b118a05fc38741c782f229620e2c005038e2314002805b038a00140e5800502ea032c43f41cb8cf6233a0e3c67d119907160b9889a818b241406288d2838724d406288d882c304540b040d386be1eea028c0d300a1070632584ef098506ae2668eb8835315e4019406581c210e469e858300c9034e0e984c2808f089c0698046834f0cdc19a887e8193145460185c280f301e41cd80c8833b02a40bb4197881a0192075c0eb105d064e27a80e0832302cc0bb40898996118466180890985001e3368006831313d4002418789ca267a0bfc171053221fa0bcc1a30e1905be002867d12d505a60ba8004820b11640bb40ef84f603ba068c0d1020902f66b280bc815f0cac057416189c205820adc4eb0d75052e33185be81d31394074402d864a00b207cc4d501f1051e0668188823319dc00240ef87020c7a06fc5a70b39036604a8636802b193c00a401980321a4203dc3a7116501ce08c819e80a3179c261404f89ea0202010c56f0a8e013c0e4824d0386000471783e901be03bc03d80d9000a37d401080510ea2051c1ea80730b0600946a584130526189404b86070966056c0d3407380e6130a0a3cdf51a9604cc012840d0a32006c10386590b1904ce14986251b4a12cc20784b481bf) (ReplayFast.packedGroup 6 0x5dc02d805f000601c400c80050c5600c4010803507ba046423d864b027e004c25c840f081a056c01185cf078a00040428064802700b409d80ff035e130c2338012806b00b43158031027601c408c847b0c963a0c0bb851901fe06bc0f280991bf500c6092872a8043017c001805b00320084015c11d03390086016805f0006016c09d801908f6192c003851903390016315800518961cac6f24019872a2462002c02d0276046423d80d701b609640028151031600d4099400580e20f0c076800500c9000e03b805b037e00841d183a50312000c1ce8169003a0064018804b019600aa025c20d017500c623083a5074605a40df801d116621f407a8087018e06e40274019803a22ac00e802107560064015c20d034500661458221041a03da001c02d02d2008409d819f0bb600cc1e089ed136200641cf81bb02f6000c2e580d1072e0fcc50a8e2d03b604cc018814b00962ef46528c87193e2e841e78c4c804305bc01681691132016c0808371145a00ac4ab88fd010e11841a3828b079a0bf40c980c7028a1d2402784b500420a7a02fc1ed00be01dc0198101837e05a44b5889901ea255a02fc05b03da248c01981191242017c048888701ea246202fc02d03da248c325803300e21b2c0bb8919078226c409580e9133e27b408085f1032a053c02f41ed833e07b448b85b709be23fc1b4866b0f021adc0f780330122221c33186811232016c1e58149067a23aa0f7c1ed11fe07a445141ed803a07bc0f6803300e204aa0f7c01d00b60e8c1d281ed02be07bc04381b883df0074331805b03da06240f783c11362040452041ef80b603a40f6c90703d222aa0b6c40f010502de26f82dd0cc901ae324834c80d301a4035816c809300b40248e21016d04ae21a812a808701ac021405f8276017a07ac07101e9034e19980d283d7059c2ab41c1828207020f2c07109b5078e0b38f0683bf04ec667414980e205220eec1dd06de0d8449141dd91460d8c45a41b188860ed20bdc15f01be038c30a8397144e0f2203fc37f00fe050413281b1062a0cac028408d8be62262011c023011903de44c80bb8bde21f2012c0251dfe035460e8c1b0bae3062044c8dd04da2462041c0850106006a022c0bb15ce0224022877308c205ec213854107ba03da0ecc40b03d9025623d809502a105f609d8eb9087612d40be862d096501160228af30169075e232815283a702cc0e341d1800205da002c00519b107362d38680839302244fc83df0c9e18a20e3c13b004a127c59841c38a2205da009c53f002506f61ff80328377145453d419388c2031c0c941af827610ea07bc64f0289035607b80d5035e04644a641af837603540d780f7037622a406a805b037e05e40de818505e223c20dec0f7128506ee02c80f701aa00740bc81bb129a070c47881bd098e016c4a181170c1a03c406741c386c608d40dec091111906ee08c80d4835f06fc0bb40f78376016206ac0f700b206ec0de819f129622a444681af01aa05e403b894c837b067c07b80590376252c45481af02d205e20d7c3b50ef61a7414140f78122067c00e817900b206ec4a5888d0b2608640e881af11861c3c07b844111e2079448241bb88a2067a0b6c07f02d906de071804b003503f60b380fd06e5027645a88b3013a21f20d3c1a713c906d619b89e483670a4c01240438276353c02180e30035021e0448167010d06ae136889c800f022425c84b30b0e001c24a41a3895625aa0d0ceff0b19051609d81451a1105e602c819f08a2245a02ec08900b9031e0448179018e17920c6c46102a5061e0af821301d102560448aba80bb059c02e4005812a00120c2c1c70009017e02f800482e306ac002406580ca00120afcb210009054e5e08004828f061c00240a5814a0012093c1a30009047e0d08004821b0fac00240ff9a7a0012077ced700090136026800481db098400240cb81960012075c1e3000903a613c800481bf126c00240d989b20012067cb0d000903267078004815b3514002408989ca001203fc4e9000901de33d800480e3115c002403f89e60012016c4f10009008e26880048013047c0024001800206d4173835503fa04fc0168009097212ec1978255013211a402d4009800a000400481b302e205a413d81b500461b64326863309ca1454268803f092a3554093830d089d00fe0048001036618cc0b4827b005a0c140da8355092201dc0c486810baa01c424781c901c1008e0028305004604ac6aa812709ca124c03b803f0d0101de010827d156207d201fc0050c920c3427284d103020874227402380460012016c005001200040d981b7036a09ec1aa81fd02e20c6c19380ed00ee00b42ad8ed5030a03fa016c00506aa2c4405682950c62008e02d84e5092d0026002800103660d540b8813f0c960e0427f80ed00ee0024588801f005a008c0378d5280470014273864b02a5007e00284e70c96054c6cd4009800a002409f835509fe0e0427386770c9600040da827b036607f42ad8ed5015a1b546cd4009800a04fc1aa84ff09ce00040d980ef061a3b546cd4001800a00240b48305007e01fc1aa81fd02e2134409f827b00020c3401d812b025a337c2a780d904b500060c48005001205a4182803f0046007c13d81eb000206a4173835502e239c4686800502d205c4268807f1ce200241aa81fd027e))) (q (q (ReplayFast.packedGroup 6 0x8431584b3024600aa010c9070006067c003817f04de0c1c38686c112860d743598021003702444554011805a00cc00183850d9600d40388119000e0024032809b00b606f4070817f0c9604ec2c7853515360b440ac88dc8013016c01a80330232001c001838500120f741ef8011019202b42c783a9032a103c4d8801b02ee00841ae89070c56048c25940218006001c0cf817f0042030c4474021806a04644aa401b833e000c003803502fe09bc08c87eb0122008c4558dd115821c3c3b8865312a9004601983df033e000c003803502fe09bc1c2803d002212e4207815b016a020c04880fb060e22ac38689430d821acc4834011805a1b2c325813b0986146424380a902ee0c740c140098066000c1c2805b0d9600d40388119000e05fc1fe8009013600442c78093075214d409882d103ce07540f5804111b90046016843f03be124c0d4818e801303240cb80ac800f00cc02d802d001200d43258003070a11844f68145000e18ac1ca803100ce05da003c02d001201c44d889ed08c20f040018385000e05dc738812b0a0210e40518496800f00b40018385006a002403889b113da0adc32586cb133e11840a283c10232082c20a819f02ae0e0c008804b0cda001c010853d05e6006c0528e6f008606dc30980291c3a08ec0278b9b00a62e5a027c04f176e2f7404580550d62379a027c05307762f245d6871901163a0402a404b88c2149c29881e30a6e0aea008c46101fa038c28883970a3a028c15d4009806a000c1c280090096016c325847b009e01a4337811902ee0044376822c80d3149c0bb404f8012050c01a830d06aa01f407284fe8097002401a8003070a19b402580b30386016a025c02d006a192c08c80090cda19cc025807101da071c414856707fa013c254849300b5013e01680350c9604ec211851900b5012e70e846b0dda16ca004c003006a0e14038804b0012013c034843901da36cc05f8e1d0a520742034c04f00060e140c8404f806a0024339804b00e2013c03c81bd00d201d4058850a80eb05b4056404f80e202440a08035001219cc336804b0232000c1c28021003610e405680bf000e387409185290459006e05880ab003604a4395402181da1a8c05880ab02720e3a004c02d009601c401a864b009e051400480210a4e01d429880ed0b4a02c403d8129085901d60388079010606f2004c4b700e200d405980ed001201f429886950ae20b22027c04b00e200d425c843f01fe16940598074809700d41e18081009e012c03ac0750a4e0082025c0810096108c01a813b03820082027c003006a02040258423070a04ec02781c102ed013e1e18035009e0544233805a809f00d4336804b0846167c09d85cf1c3a159c0278d7701b6126423681c0810300b4025859f078600d4325813f01220c340978d9100ea002429485cf01b6159c0274009806a002403ec003012222ac0cf88dd04da0c1c38686c1175e250a03ac5310bed012e01683c3006a012c03a802101660c346c8807d0cea14c402d407d833608ca03dc01b0902023c0b84075805a0f0c01a804b096e090c08c864b00060e140a080910a4e376429885f71a7e38841fa822c80970f141e18071006a04ec336804b0a2a14342c381c703a602ac00d8075004207043bf846c80eb0f0c03881c701560f1409d83ed1562072402d404b806a19cc1e280710096159c2e7807b00fa05cc03a8de5035d01f60258035078a19cc2b385cf03fa12041ef827b017901ee03c813902e9012e01680350ce619b41e280710c96013c025813902c6173c70e8499105211b404081450105013e01a8673078a01c40ff8481010600b404088290b9e07f413d83f68097000c1c280db049e07f40824035806600d402781410096016c1e080710c9226c424584a1028d013e0108003070a0774027894d116a138403d819f0006012c21888cf04de138405c891104fe04b203dc13f0006067c47e807b04de09b4467800111cd01ee016800300960e141c3870d00b61b042308da102ba24440888e2d0c5a1894340864904460b640a3404f8096000c0cf804f00be0cd417188a9023e23c202fc07b000201cc02f407b8c82226c08f88b8809f000c218817f033e18fc171870d024e22a2025c04b12ae000c0cf817f05c6250a025c04f0006012c1c28177083e1a02027c0030096255c1c2807b02ee02cc039805f0dbe013c40a807d033d01ee025819f0006255c039807b00fb22a40d583be80f7067c00184e313860fbc0da89e511020ce4086807a80bf067c02f84e307de279419988d080bf22a444f833304e1013e4ab80030096016c039804f01da01c41c281cd02f9013e45080c51385012e048800312ae067c4a18a090b6e137c3c489e5036a069c34e833106660ce44418307112e09b42d3819b12de220201ac5ab0005008674980028033024444740138122225a002c4e1033e072c0888361066a1174479854b026e241a001c05b00be000c00988a300660014491891708fe23540cf8cd5018201f43408019110e27d448c83c100ce060200cc05f0006004c4518005124600cc48b847f11aa067c53488bd041a23ac19d8ea50f021adc0a48918802700b402f8003000a248c0cf8141024625fc06089170b6e1a04324801301d2267c0af861d08120f5c05b401380be000c48c40058066017c001805b0032) (ReplayFast.packedGroup 6 0x340038957000a241c324800f0006067c02c8011111e016c263800b0856045c455870d0a0e05044bf86e900d633cc06081f704962372008c00d000e255c00289070c92067c09f809111560fbc46e8cf30001003e0068007000a000c0cf838500b2099c137817f0ba6003c32489070112255c679836311e6000411a888e801f16ac006c007000a241c0cf80070232003c137817f070a000c0cf800d0111003e0038003033e0164004c1b112a9001e02d802d000a11840078011092618b431389110026002400388a0802700b400784610022124c31683850d96004a008c3dd0065003e1c286cb0022003c009c005033e000c487852f0eee1cbc02c84c50b2601741c280d5120a0ee41db818d01b20adc009400f80060e1400880d500ba11840b386810c9611ec31581eb0d5e0df41ca85b5179e161c26980df0826173c0078097002a005c0018059031233d402340178312363200ac02d0222000c06a819f00b2083c16a825b00a2099c198810f129605544594011805a192423081670006067c0088015028212b41bd897f0246130c312803909a612542098eed01aa14142c58189002e03640c38ab109ee04d401240178c92062432e82d705420f8c15d4015870a05dc016838500220464324846102ce04fc1ac82f10986005407586030c12009c2c58eff005a0e140ee84610006067c02c801700be266c3ae870d04e622a200bc02d027e118445a88fd129a0ccc06984e1053a239c088837905d638b403782e504c90056230858303c613ec0d94011800a001c450800902322442004c003000a01640cf800b030a221417888e8800f00140cf80910232221448883371a162412002c00300b20b2c1ae8005000e00240088119002a024400b80190c620f9408989ff0c3e023411a88fc803300b4165805b0012001c00881190006118401980170032033400a80af01aa19240a084c306ae14341ee8a81092631a43be807f00e600b408d81210282192417682cf0c1a033c0c482a71949006601684611c5a25e424a4017805a004400380cd0006016c00484610232005405780d5012219240a084c306ae143c28a860301f2347c026844f0826033c08380170732154c1bf807303120bb40c381cf174d00561c2805b000e0024008811905963a4c178800101ba046417883050002000c06a807303123292008c02d02fe0044001838500b6002423080070c92033400282cb1d2604fc17884c3060a0354009858303c616b2009c189194500460cf800300b20d744cd870d19a20864003809102322264504888c8013001c0cf80091156024444784410e1a046466886c712ad002600381e90041001e001819f00b2001c02b8954800f000c003819f00b2024402b805b000a0d74001819f00b2225c26381a5088223ec38780290e1206341db8008800f0e14003817f002605da003c35d033e09bc4cd80110e1a001c45940138006016c09f805d033e016402b88b30026333438680078d82001a009c3550d1a14e40004005800601640cf8593000a131c0098897012222cc0f480148027000c02c8005098e12740cf859702fe163c1ae82cb06ae03ac08c85ff002627fc00f801b0122226404680191105007e0f4865f0a95006e1ae88b5113e187c00ccec906660b4a009c00300b2046400284c712ae223c0f4801a800b000c02c819f0b2e05fc2c9858f06ba00540f4861f000a0d3c00980eb13fe17fc4558091111e1104386871119a21a5c5238666802707a445980910a3627c44a54005800600540f48059033e164c1ae800511f622cc11a8012800b000c00a81e900b2067c2cb817f0b1e0d741ab80eb000a23cc4558235003100162ff82cb070a0c140f4805b000a000400f887d029a227a00fc60306d60a5c50c80f303ae061c01d4005833e000c1ae8059000a0244011823501ce007a011c19f1106027c468401f86ba000c02c8333046a0a1c1838245110100160f48004802b000c02c819f0b2e05fc1ae8015003e046447e82351132000404888e7116a09b409e401f800601640cf859702fe164c1ae88fb046a225c00080910d1a239409e88b2802b000c02c819f0b2e05fc2c9858f00b60d3c00f802312aa25ac00a86270c4200a4067818d0c1e018c0a88445098213fc13d88b680532554001802900b1005600f800300b2067c2cb817f0b26163c02d895512d6239400a802981e2040c44b82af0881005601686210c4e192c2308167069e000c02c819f019e06343078063040203544a5840b0b760584459814101220e0c0d0801500920aaa00fc00300b2067c2c9858f00b60d74011895512d6059c230801f112e120c04d802d000601640cf859702fe0d3c2c7819b015e08da00fc05b000601640cf859312aa11842cb817f0a02024400f88b30d1a0e9c084402393fe008608c89568023000c0cf803700b100261dc894a800f1acc4a54005833e22740d585d10ed5000e01a8033023200241e08955033e001c019817f000a024400483c1000614944474005806600241e0819f0006001c0bf88ab0022250c2be800511b900460018007006a00cc08c87eb033e05fc1378ac10e1a1b041b08009078200841e1894b0d06042c088809500b5002601a803300e20464003800900ca016c00889ed029e0112008c03300b601c400481bd07be00d408c800700ca000c1c2801101de)) (q (ReplayFast.packedGroup 4 0x1840508921117a19241ab800b015e00343c087850d6e1a641d081d911d60f5c223849511fe05940cc828500a10036016800b000a001c00488a30002067c68a8a1d0c3a3c1447f400b800e001423089188013000426f819f0b6e000c02c8007000a3a9432b878502221a640ec83d702be2462003c02d0006016400e81690012131c00380010cc6067c0df809d03d2243c02d894b0346102c0508263038a1ad431a868a8013001c0df8896800f000c000866300b2067c328859300da131404e8007005e0f6c2db888c800f067c00080030cc6194404e806d03d222141d586b70ee2045431a80f68003000c02c819f0002001c0df896b0b2605a41d183a511321c14516809b0bda06b447e400780ee0006002892300b6000c02c80050232248448b840b02f2067c000888703c205ac1db800501e2063448c4001800a24640018059000a046449084c5033e164c48b84610122228c2708007048e000404d80a70762056c3968ab511fd0006002800300b2067c280800103f62352003c0050122228c230800300b2046449084c5033e164c48b88bd0c760d0c22587750eee1bf439783b10772026c1db850101b2054c47585ff01e20a8c618830f11fe0c2c2b64005800601640cf8007001e002400680070006067c02c8957000a05fc3ae8942800b) (ReplayFast.packedGroup 1 0x5b005a001c3658003007e00040028059033e245c2db84df0012228c0488887098e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27904 : (runProg 6 (evenMask 217) (s27904,get4 s27904 0) p27904).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h28 h44 h60 h64 h72 h76 h80 h84 h103 h120 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u43 := (R u60 (R u44 (R u12 Z2252 12) 44) 60)
  have u42 := (R u60 (R u44 (R u12 Z2258 12) 44) 60)
  have u48 := (R u60 (R u44 (R u12 Z2261 12) 44) 60)
  have u36 := (R u60 (R u44 (R u12 Z2262 12) 44) 60)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s27904 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4186,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1077 93),Z5994,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1867,Z7284,Z1867,Z1867⟩,(R u60 Z2959 60)⟩,⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),(R (R Z4754 u8 8) u72 72),(R (R (R Z164 u8 8) u20 20) u36 36),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨(R u84 Z1238 84),Z6214,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2187,(R Z7634 u28 28),Z2187,Z2187⟩,(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩,⟨⟨Z503,(R (R (R Z4839 u8 8) u36 36) u72 72),Z503,Z503⟩,⟨(R u84 Z1444 84),Z6476,(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u49 Z2505 49),Z3574⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5174 u42 42) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1594 93),Z6680,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2708 113),Z3882⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4340 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1133,Z6054,Z1133,Z1133⟩,⟨Z1948,Z7489,Z1948,Z1948⟩,Z3037⟩,⟨⟨Z267,(R (R Z4772 u8 8) u72 72),Z267,Z267⟩,⟨(R Z1330 u28 28),Z6350,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u45 Z2304 45),(R Z7706 u28 28),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3352⟩,⟨⟨Z556,(R (R Z4857 u8 8) u72 72),Z556,Z556⟩,⟨(R u93 Z1492 93),(R Z6514 u28 28),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2523 49),Z3641⟩,⟨⟨(R u84 Z923 84),(R Z5433 u36 36),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u128 Z1650 128),(R Z6835 u28 28),(R u128 Z1650 128),(R u128 Z1650 128)⟩,Z2777,(R (R Z3998 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4454 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1158,Z6118,Z1158,Z1158⟩,⟨Z1983,Z7510,Z1983,Z1983⟩,(R u60 (R u44 Z3066 44) 60)⟩,⟨⟨Z300,(R (R Z4804 u8 8) u72 72),Z300,Z300⟩,⟨Z1355,Z6394,Z1355,Z1355⟩,⟨(R u109 Z2326 109),Z7808,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3460⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4875 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1508 29),Z6558,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2555 113),Z3733⟩,⟨⟨Z988,(R Z5555 u120 120),Z988,Z988⟩,⟨Z1749,Z7039,Z1749,Z1749⟩,Z2809,(R (R (R Z4022 u8 8) u42 42) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4616,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1198,Z6160,Z1198,Z1198⟩,⟨(R u109 Z2110 109),Z7535,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3209⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4821 u8 8) u48 48) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1396,Z6436,Z1396,Z1396⟩,(R u45 Z2397 45),Z3524⟩,⟨⟨Z750,(R (R (R (R Z4894 u8 8) u48 48) u72 72) u120 120),Z750,Z750⟩,⟨(R u29 Z1556 29),Z6608,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2604 113),Z3829⟩,⟨⟨(R u84 Z1031 84),(R (R Z5792 u103 103) u120 120),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1801,(R Z7124 u28 28),Z1801,Z1801⟩,Z2850,(R (R Z4046 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4202,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1091,Z6010,Z1091,Z1091⟩,⟨Z1871,Z7308,Z1871,Z1871⟩,Z2989⟩,⟨⟨Z194,(R (R (R Z4758 u8 8) u36 36) u72 72),Z194,Z194⟩,⟨(R u29 Z1267 29),Z6238,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2231,(R Z7641 u28 28),Z2231,Z2231⟩,Z3317⟩,⟨⟨(R Z507 u76 76),(R (R (R Z4843 u8 8) u43 43) u72 72),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1469 29),Z6484,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u113 Z2509 113),Z3594⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5216 u43 43),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1628 u28 28) u64 64),Z6692,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R u113 Z2720 113),Z3886⟩⟩,⟨⟨⟨Z35,(R Z4356 u120 120),Z35,Z35⟩,⟨Z1139,Z6066,Z1139,Z1139⟩,⟨Z1962,Z7493,Z1962,Z1962⟩,Z3043⟩,⟨⟨Z282,(R (R (R Z4776 u8 8) u72 72) u103 103),Z282,Z282⟩,⟨Z1341,(R Z6360 u28 28),Z1341,Z1341⟩,⟨(R u109 Z2314 109),(R Z7710 u28 28),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3372⟩,⟨⟨(R Z560 u76 76),(R (R (R (R Z4861 u8 8) u36 36) u42 42) u72 72),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1496 93),(R Z6522 u28 28),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2527 49),Z3649⟩,⟨⟨Z936,(R (R Z5466 u36 36) u42 42),Z936,Z936⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6876,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2781 u120 120),(R (R Z4006 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4510,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1167,(R Z6128 u28 28),Z1167,Z1167⟩,⟨Z1998,(R Z7516 u28 28),Z1998,Z1998⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z322 u8 8),(R (R (R Z4808 u8 8) u48 48) u72 72),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1359,(R Z6408 u28 28),Z1359,Z1359⟩,⟨(R u45 Z2339 45),Z7844,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3465⟩,⟨⟨(R Z692 u16 16),(R (R (R (R Z4879 u8 8) u72 72) u103 103) u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1528 93),Z6570,(R u93 Z1528 93),(R u93 Z1528 93)⟩,Z2575,Z3765⟩,⟨⟨(R u84 Z1019 84),(R Z5608 u36 36),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1753,(R Z7084 u28 28),Z1753,Z1753⟩,Z2831,(R (R (R Z4026 u8 8) u43 43) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4644 u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1203,Z6182,Z1203,Z1203⟩,⟨(R u109 Z2122 109),Z7541,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z446 65),(R (R Z4826 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1403,Z6444,Z1403,Z1403⟩,(R u109 Z2412 109),Z3536⟩,⟨⟨(R u80 Z759 80),(R (R (R Z4900 u8 8) u72 72) u120 120),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1566 29),Z6616,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2614 113),Z3861⟩,⟨⟨(R u84 Z1035 84),Z5935,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1845,Z7203,Z1845,Z1845⟩,Z2859,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4250,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1108,Z6022,Z1108,Z1108⟩,⟨(R u109 Z1917 109),Z7312,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R Z2993 u124 124)⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4762 u8 8) u43 43) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1292 93),Z6254,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2235,Z7673,Z2235,Z2235⟩,Z3321⟩,⟨⟨Z512,(R (R Z4848 u8 8) u72 72),Z512,Z512⟩,⟨(R u93 Z1484 93),(R Z6498 u28 28),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2513 113),Z3616⟩,⟨⟨Z883,(R (R Z5269 u36 36) u103 103),Z883,Z883⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z6753 u28 28),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,Z2736,(R (R Z3982 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4388,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1143,Z6082,Z1143,Z1143⟩,⟨Z1968,Z7499,Z1968,Z1968⟩,(R Z3047 u124 124)⟩,⟨⟨Z292,(R (R (R Z4780 u8 8) u72 72) u120 120),Z292,Z292⟩,⟨Z1346,Z6370,Z1346,Z1346⟩,⟨(R u109 Z2318 109),(R Z7721 u28 28),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3382⟩,⟨⟨(R u12 Z567 12),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1500,Z6534,Z1500,Z1500⟩,(R u49 Z2531 49),Z3675⟩,⟨⟨(R Z960 u20 20),(R (R Z5482 u43 43) u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6953,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2785,(R (R (R Z4011 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z87,Z4546,Z87,Z87⟩,⟨Z1186,Z6136,Z1186,Z1186⟩,⟨Z2033,(R Z7520 u28 28),Z2033,Z2033⟩,Z3158⟩,⟨⟨Z340,(R (R Z4813 u8 8) u72 72),Z340,Z340⟩,⟨(R Z1382 u28 28),Z6416,(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u109 Z2359 109),Z3495⟩,⟨⟨(R u80 Z709 80),(R (R (R (R Z4884 u8 8) u42 42) u48 48) u72 72),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1532 93),Z6582,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2579 49),Z3800⟩,⟨⟨(R u84 Z1023 84),(R (R Z5628 u103 103) u120 120),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1761,Z7089,Z1761,Z1761⟩,(R (R Z2837 u103 103) u120 120),(R (R (R Z4031 u8 8) u48 48) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4678 u43 43) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1222 u8 8) u20 20),Z6188,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2171,Z7553,Z2171,Z2171⟩,(R u128 Z3245 128)⟩,⟨⟨Z459,(R (R (R Z4830 u8 8) u72 72) u103 103),Z459,Z459⟩,⟨Z1407,Z6456,Z1407,Z1407⟩,(R u128 (R u80 Z2471 80) 128),Z3545⟩,⟨⟨(R u80 Z807 80),(R Z5092 u36 36),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1580 93),Z6658,(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2626,Z3874⟩,⟨⟨(R u84 Z1039 84),Z5966,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1851,Z7209,Z1851,Z1851⟩,(R u113 Z2921 113),(R Z4152 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4322,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1119,Z6046,Z1119,Z1119⟩,⟨Z1937,Z7371,Z1937,Z1937⟩,Z2997⟩,⟨⟨Z244,(R (R Z4767 u8 8) u72 72),Z244,Z244⟩,⟨Z1307,Z6272,Z1307,Z1307⟩,⟨(R Z2239 u108 108),Z7683,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3335⟩,⟨⟨Z550,(R (R (R Z4852 u8 8) u42 42) u72 72),Z550,Z550⟩,⟨(R u93 Z1488 93),(R Z6503 u28 28),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2517 113),Z3632⟩,⟨⟨(R Z907 u20 20),(R Z5276 u36 36),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u128 Z1645 128),Z6798,(R u128 Z1645 128),(R u128 Z1645 128)⟩,Z2754,(R (R Z3992 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4422,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1147,Z6090,Z1147,Z1147⟩,⟨Z1973,Z7504,Z1973,Z1973⟩,Z3051⟩,⟨⟨(R Z296 u72 72),(R (R Z4800 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1350,Z6384,Z1350,Z1350⟩,⟨(R u109 Z2322 109),Z7761,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3454⟩,⟨⟨Z618,(R (R (R Z4870 u8 8) u43 43) u72 72),Z618,Z618⟩,⟨(R u29 Z1504 29),Z6548,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2551 113),Z3688⟩,⟨⟨(R u84 Z970 84),(R (R Z5543 u36 36) u103 103),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R Z1733 u36 36) u42 42),(R Z6984 u28 28),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,Z2796,(R (R Z4015 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4590 u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1193,Z6150,Z1193,Z1193⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z7528,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,Z3183⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4817 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1392,Z6428,Z1392,Z1392⟩,(R u109 Z2363 109),Z3501⟩,⟨⟨(R Z745 u16 16),(R (R (R (R Z4889 u8 8) u43 43) u48 48) u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1536 93),Z6590,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u49 Z2590 49),Z3821⟩,⟨⟨(R u84 Z1027 84),(R (R Z5766 u36 36) u103 103),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1788 u36 36),(R Z7107 u28 28),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2843,(R (R (R Z4036 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4730,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1227 u8 8) u20 20),Z6198,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R Z2183 u108 108),(R Z7567 u28 28),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u128 Z3294 128)⟩,⟨⟨Z491,(R (R (R Z4834 u8 8) u72 72) u120 120),Z491,Z491⟩,⟨Z1411,Z6464,Z1411,Z1411⟩,(R u49 Z2491 49),Z3563⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z5150 u36 36) u42 42),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1590 93),Z6668,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u84 Z2670 84),Z3878⟩,⟨⟨(R u29 Z1044 29),Z5982,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1860,(R Z7243 u28 28),Z1860,Z1860⟩,(R u113 Z2934 113),(R Z4163 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4187,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1082 93),Z5998,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1868 u108 108),Z7285,(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2978⟩,⟨⟨(R u84 Z177 84),(R (R Z4755 u8 8) u72 72),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R Z1251 u72 72) u120 120),Z6218,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R Z2188 u108 108),(R Z7635 u28 28),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u128 (R Z3314 u120 120) 128)⟩,⟨⟨Z504,(R (R Z4840 u8 8) u72 72),Z504,Z504⟩,⟨(R u84 Z1450 84),Z6478,(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u113 Z2506 113),Z3575⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5183 u48 48) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1595 93),Z6682,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2713 113),Z3883⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4342 u42 42),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1134,Z6056,Z1134,Z1134⟩,⟨Z1956,(R Z7490 u28 28),Z1956,Z1956⟩,Z3038⟩,⟨⟨(R Z268 u8 8),(R (R Z4773 u8 8) u72 72),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R Z1333 u28 28),Z6354,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u45 Z2305 45),(R Z7707 u28 28),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3353⟩,⟨⟨Z557,(R (R Z4858 u8 8) u72 72),Z557,Z557⟩,⟨(R u93 Z1493 93),(R Z6516 u28 28),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2524 49),Z3642⟩,⟨⟨(R u84 Z924 84),Z5434,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z6857,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,Z2778,(R (R Z3999 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4467,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1160,Z6120,Z1160,Z1160⟩,⟨Z1984,(R Z7512 u28 28),Z1984,Z1984⟩,(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,⟨⟨Z315,(R (R (R Z4805 u8 8) u72 72) u103 103),Z315,Z315⟩,⟨Z1356,Z6402,Z1356,Z1356⟩,⟨(R u109 Z2328 109),Z7810,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3462⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R (R Z4876 u8 8) u42 42) u72 72) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1509 29),Z6560,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2556 113),Z3735⟩,⟨⟨(R u84 Z1016 84),(R (R Z5559 u42 42) u103 103),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1750,Z7054,Z1750,Z1750⟩,Z2810,(R (R (R Z4023 u8 8) u42 42) u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4632 u48 48) u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1199,Z6162,Z1199,Z1199⟩,⟨(R u109 Z2115 109),Z7536,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3211⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4822 u8 8) u72 72) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1400,Z6438,Z1400,Z1400⟩,(R u45 Z2398 45),Z3527⟩,⟨⟨(R u80 Z755 80),(R (R (R Z4896 u8 8) u48 48) u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1557 29),Z6610,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2605 113),Z3830⟩,⟨⟨(R u84 Z1032 84),(R (R (R Z5838 u42 42) u43 43) u48 48),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1814 u103 103),Z7148,(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2852,(R (R Z4047 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4206,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1095,Z6014,Z1095,Z1095⟩,⟨(R u45 Z1873 45),(R Z7309 u28 28),(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2990⟩,⟨⟨(R u1 Z195 1),(R (R Z4759 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1281 93),Z6242,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2232,Z7661,Z2232,Z2232⟩,Z3318⟩,⟨⟨(R Z508 u76 76),(R (R (R Z4844 u8 8) u48 48) u72 72),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1474 29),Z6486,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2510 113),Z3613⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5225 u36 36),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z6694,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,(R u113 Z2726 113),(R (R Z3978 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4362,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1140,Z6070,Z1140,Z1140⟩,⟨Z1963,Z7495,Z1963,Z1963⟩,Z3044⟩,⟨⟨Z283,(R (R (R Z4777 u8 8) u42 42) u72 72),Z283,Z283⟩,⟨Z1342,Z6362,Z1342,Z1342⟩,⟨(R u109 Z2315 109),(R Z7718 u28 28),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3373⟩,⟨⟨(R Z561 u76 76),(R (R (R (R Z4862 u8 8) u36 36) u43 43) u72 72),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1497 93),(R Z6524 u28 28),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2528 49),Z3651⟩,⟨⟨(R Z957 u20 20),(R Z5471 u36 36),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6905,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2782 u120 120),(R (R Z4007 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4511,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1172,Z6130,Z1172,Z1172⟩,⟨Z2001,(R Z7517 u28 28),Z2001,Z2001⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z323 u8 8),(R (R (R Z4809 u8 8) u72 72) u120 120),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1360,Z6410,Z1360,Z1360⟩,⟨(R u109 Z2356 109),Z7846,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3488⟩,⟨⟨(R Z694 u16 16),(R (R (R Z4881 u8 8) u72 72) u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1529 93),Z6572,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2576 49),Z3793⟩,⟨⟨(R u84 Z1020 84),(R (R Z5610 u36 36) u42 42),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1755,Z7085,Z1755,Z1755⟩,(R (R Z2834 u103 103) u120 120),(R (R (R Z4027 u8 8) u43 43) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4647 u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1205,Z6184,Z1205,Z1205⟩,⟨(R u109 Z2128 109),Z7542,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u65 Z447 65),(R (R Z4827 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1404,(R Z6450 u28 28),Z1404,Z1404⟩,(R u109 Z2420 109),Z3540⟩,⟨⟨(R u80 Z760 80),(R (R Z4903 u8 8) u72 72),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u29 Z1567 29),Z6620,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2615 113),Z3866⟩,⟨⟨(R u84 Z1036 84),Z5939,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1847,(R Z7204 u28 28),Z1847,Z1847⟩,(R Z2861 u64 64),Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4314,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1111,Z6030,Z1111,Z1111⟩,⟨(R Z1920 u103 103),Z7314,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R Z2994 u124 124)⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4763 u8 8) u48 48) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1293 93),Z6258,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2236 u108 108),Z7674,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3327⟩,⟨⟨(R u12 Z513 12),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1485 93),(R Z6500 u28 28),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2514 113),Z3617⟩,⟨⟨(R Z904 u20 20),(R (R Z5270 u36 36) u42 42),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u80 Z1638 80),Z6761,(R u80 Z1638 80),(R u80 Z1638 80)⟩,Z2748,(R (R Z3983 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4392 u103 103),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1144,Z6084,Z1144,Z1144⟩,⟨Z1969,(R Z7501 u28 28),Z1969,Z1969⟩,(R Z3048 u124 124)⟩,⟨⟨Z293,(R (R Z4782 u8 8) u72 72),Z293,Z293⟩,⟨Z1347,Z6372,Z1347,Z1347⟩,⟨(R u109 Z2319 109),(R Z7723 u28 28),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3385⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u29 Z1501 29),Z6536,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2532 49),Z3677⟩,⟨⟨(R u84 Z967 84),(R (R Z5484 u103 103) u120 120),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6956,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2786 u120 120),(R (R (R Z4012 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z88,(R (R Z4558 u36 36) u103 103),Z88,Z88⟩,⟨Z1187,Z6138,Z1187,Z1187⟩,⟨(R (R Z2053 u8 8) u36 36),Z7523,(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,(R Z3180 u64 64)⟩,⟨⟨Z343,(R (R Z4814 u8 8) u72 72),Z343,Z343⟩,⟨(R Z1383 u28 28),Z6418,(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u109 Z2360 109),Z3496⟩,⟨⟨(R u80 Z712 80),(R (R (R (R Z4885 u8 8) u42 42) u72 72) u120 120),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1533 93),Z6584,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2587 49),Z3813⟩,⟨⟨(R u84 Z1024 84),(R Z5736 u42 42),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1762,Z7091,Z1762,Z1762⟩,(R (R Z2838 u103 103) u120 120),(R (R (R Z4032 u8 8) u48 48) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4686 u43 43),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1223 u20 20),(R Z6190 u28 28),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2179,Z7554,Z2179,Z2179⟩,(R u128 Z3246 128)⟩,⟨⟨(R u12 Z460 12),(R (R (R Z4831 u8 8) u42 42) u72 72),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1408,Z6458,Z1408,Z1408⟩,(R u128 (R u80 Z2477 80) 128),Z3546⟩,⟨⟨(R u80 Z813 80),Z5093,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1581 93),Z6660,(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2628,Z3875⟩,⟨⟨(R u84 Z1040 84),Z5974,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1854,Z7212,Z1854,Z1854⟩,(R u113 Z2927 113),(R Z4158 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4334,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1120,Z6048,Z1120,Z1120⟩,⟨Z1940,Z7372,Z1940,Z1940⟩,(R Z2998 u124 124)⟩,⟨⟨Z247,(R (R Z4769 u8 8) u72 72),Z247,Z247⟩,⟨Z1316,Z6274,Z1316,Z1316⟩,⟨(R Z2240 u108 108),(R Z7689 u28 28),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3337⟩,⟨⟨Z551,(R (R (R Z4853 u8 8) u43 43) u72 72),Z551,Z551⟩,⟨(R u93 Z1489 93),(R Z6504 u28 28),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2519 113),Z3633⟩,⟨⟨(R u84 Z920 84),(R Z5421 u36 36),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u80 Z1646 80),(R Z6829 u28 28),(R u80 Z1646 80),(R u80 Z1646 80)⟩,Z2757,(R (R Z3994 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4426,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1148,Z6094,Z1148,Z1148⟩,⟨Z1974,Z7506,Z1974,Z1974⟩,(R u60 Z3054 60)⟩,⟨⟨(R Z297 u72 72),(R (R Z4801 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1352,Z6386,Z1352,Z1352⟩,⟨(R u109 Z2323 109),Z7789,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3455⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4871 u8 8) u48 48) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1505 29),Z6550,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2552 113),Z3689⟩,⟨⟨(R u84 Z972 84),(R (R Z5545 u36 36) u43 43),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z6987 u28 28),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,Z2797,(R (R Z4016 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4604 u48 48),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1195,Z6154,Z1195,Z1195⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z7529,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,(R u128 Z3195 128)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R (R Z4818 u8 8) u72 72) u103 103),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1393,Z6430,Z1393,Z1393⟩,(R u109 Z2364 109),Z3505⟩,⟨⟨(R Z746 u16 16),(R (R (R (R Z4890 u8 8) u43 43) u72 72) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1552,Z6592,Z1552,Z1552⟩,(R u49 Z2591 49),Z3825⟩,⟨⟨(R u84 Z1028 84),(R (R Z5773 u36 36) u42 42),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R (R Z1789 u36 36) u43 43),Z7108,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,Z2844,(R (R Z4042 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4732,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1228 84),Z6202,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R Z2184 u108 108),Z7599,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u128 Z3300 128)⟩,⟨⟨Z492,(R (R Z4836 u8 8) u72 72),Z492,Z492⟩,⟨Z1412,Z6470,Z1412,Z1412⟩,(R u49 Z2493 49),Z3564⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R Z5155 u36 36),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1591 93),Z6674,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R (R Z2675 u120 120) u124 124),Z3879⟩,⟨⟨Z1065,(R Z5986 u28 28),Z1065,Z1065⟩,⟨Z1863,(R Z7244 u28 28),Z1863,Z1863⟩,(R u113 Z2939 113),(R Z4167 u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4194,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u93 Z1083 93),Z6006,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1869 u108 108),Z7290,(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2979⟩,⟨⟨(R u84 Z183 84),(R (R Z4756 u8 8) u72 72),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1254,Z6220,Z1254,Z1254⟩,⟨Z2229,(R Z7637 u28 28),Z2229,Z2229⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩,⟨⟨Z505,(R (R (R Z4841 u8 8) u72 72) u103 103),Z505,Z505⟩,⟨(R (R Z1462 u76 76) u124 124),Z6480,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,(R u113 Z2507 113),Z3589⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5208,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1606,Z6684,Z1606,Z1606⟩,(R u113 Z2714 113),Z3884⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4346 u43 43),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1137,(R Z6058 u28 28),Z1137,Z1137⟩,⟨Z1957,Z7491,Z1957,Z1957⟩,Z3041⟩,⟨⟨(R Z270 u8 8),(R (R (R Z4774 u8 8) u36 36) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1335,Z6356,Z1335,Z1335⟩,⟨(R u45 Z2312 45),(R Z7708 u28 28),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3357⟩,⟨⟨Z558,(R (R (R Z4859 u8 8) u36 36) u72 72),Z558,Z558⟩,⟨(R u93 Z1494 93),(R Z6518 u28 28),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2525 49),Z3644⟩,⟨⟨Z926,(R Z5436 u42 42),Z926,Z926⟩,⟨(R u128 (R u80 Z1652 80) 128),Z6858,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,Z2779,(R (R Z4002 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4498 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1161,Z6122,Z1161,Z1161⟩,⟨Z1987,(R Z7513 u28 28),Z1987,Z1987⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z320,(R (R (R Z4806 u8 8) u42 42) u72 72),Z320,Z320⟩,⟨Z1357,Z6404,Z1357,Z1357⟩,⟨(R u45 Z2337 45),Z7833,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3463⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R (R Z4877 u8 8) u43 43) u72 72) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1510 29),Z6562,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2557 113),Z3756⟩,⟨⟨(R u84 Z1017 84),(R (R Z5560 u43 43) u103 103),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1751,Z7082,Z1751,Z1751⟩,Z2812,(R (R (R Z4024 u8 8) u42 42) u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4636 u103 103) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1200,Z6170,Z1200,Z1200⟩,⟨(R u109 Z2116 109),Z7537,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u65 Z440 65),(R (R Z4824 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1401,Z6440,Z1401,Z1401⟩,(R u109 Z2409 109),Z3528⟩,⟨⟨(R u80 Z756 80),(R (R (R Z4897 u8 8) u48 48) u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1564 29),Z6612,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2612 113),Z3854⟩,⟨⟨(R u84 Z1033 84),Z5875,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1815,Z7165,Z1815,Z1815⟩,Z2853,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4214 u36 36),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1101,Z6018,Z1101,Z1101⟩,⟨(R u109 Z1905 109),Z7310,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2991⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4760 u8 8) u72 72) u103 103),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1286 93),Z6246,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2233,Z7662,Z2233,Z2233⟩,Z3319⟩,⟨⟨(R Z509 u76 76),(R (R (R Z4845 u8 8) u72 72) u120 120),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1477 29),(R Z6494 u28 28),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2511 113),Z3614⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5237 u36 36),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6696,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,Z2731,(R (R Z3979 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4382 u36 36),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1141,Z6078,Z1141,Z1141⟩,⟨Z1966,Z7497,Z1966,Z1966⟩,Z3045⟩,⟨⟨Z290,(R (R (R Z4778 u8 8) u43 43) u72 72),Z290,Z290⟩,⟨Z1343,Z6366,Z1343,Z1343⟩,⟨(R u109 Z2316 109),(R Z7719 u28 28),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3375⟩,⟨⟨(R Z562 u76 76),(R (R (R (R Z4863 u8 8) u36 36) u48 48) u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1498 93),(R Z6526 u28 28),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u49 Z2529 49),Z3671⟩,⟨⟨(R Z958 u20 20),(R Z5474 u42 42),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6948 u28 28),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2783 u120 120),(R (R (R Z4009 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4527 u42 42),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1180,Z6132,Z1180,Z1180⟩,⟨Z2003,(R Z7518 u28 28),Z2003,Z2003⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z324 u8 8),(R (R Z4811 u8 8) u72 72),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1380,Z6412,Z1380,Z1380⟩,(R u109 Z2357 109),Z3489⟩,⟨⟨(R Z695 u16 16),(R (R (R Z4882 u8 8) u72 72) u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1530 93),Z6578,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u49 Z2577 49),Z3794⟩,⟨⟨(R u84 Z1021 84),(R (R Z5611 u36 36) u43 43),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1756,Z7086,Z1756,Z1756⟩,(R Z2835 u120 120),(R (R (R Z4028 u8 8) u43 43) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4658 u42 42) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1210,Z6186,Z1210,Z1210⟩,⟨Z2133,Z7543,Z2133,Z2133⟩,(R u128 Z3242 128)⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1405,(R Z6452 u28 28),Z1405,Z1405⟩,(R u109 Z2421 109),Z3542⟩,⟨⟨Z776,(R Z5069 u120 120),Z776,Z776⟩,⟨(R u29 Z1568 29),Z6624,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2616 113),Z3868⟩,⟨⟨(R u84 Z1037 84),Z5954,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1848,Z7206,Z1848,Z1848⟩,(R Z2864 u64 64),Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4316,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1114,Z6034,Z1114,Z1114⟩,⟨Z1924,(R Z7345 u28 28),Z1924,Z1924⟩,(R Z2995 u124 124)⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4764 u8 8) u72 72) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1299 93),Z6262,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2237 u108 108),Z7678,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3328⟩,⟨⟨(R u12 Z518 12),(R (R Z4850 u8 8) u72 72),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1486 93),(R Z6501 u28 28),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2515 113),Z3619⟩,⟨⟨(R Z905 u20 20),(R (R Z5273 u36 36) u120 120),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u80 Z1640 80),(R Z6768 u28 28),(R u80 Z1640 80),(R u80 Z1640 80)⟩,Z2749,(R (R Z3990 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4408 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1145,Z6086,Z1145,Z1145⟩,⟨Z1971,Z7502,Z1971,Z1971⟩,(R Z3049 u124 124)⟩,⟨⟨(R Z294 u72 72),(R (R Z4783 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1348,Z6378,Z1348,Z1348⟩,⟨(R u109 Z2320 109),(R Z7725 u28 28),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3451⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R (R (R Z4868 u8 8) u72 72) u103 103),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u29 Z1502 29),Z6538,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2549 113),Z3680⟩,⟨⟨(R u84 Z968 84),(R Z5497 u43 43),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6979,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2787,(R (R Z4013 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4584 u36 36),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1191,Z6146,Z1191,Z1191⟩,⟨(R (R (R Z2055 u8 8) u36 36) u48 48),Z7525,(R (R (R Z2055 u8 8) u36 36) u48 48),(R (R (R Z2055 u8 8) u36 36) u48 48)⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z347 u72 72),(R (R Z4815 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1389,Z6420,Z1389,Z1389⟩,(R u109 Z2361 109),Z3498⟩,⟨⟨Z722,(R (R (R Z4887 u8 8) u42 42) u72 72),Z722,Z722⟩,⟨(R u93 Z1534 93),Z6586,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2588 49),Z3816⟩,⟨⟨(R u84 Z1025 84),(R (R Z5754 u36 36) u42 42),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1763,Z7092,Z1763,Z1763⟩,(R Z2839 u103 103),(R (R (R Z4034 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4714 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z6192 u28 28),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2180,Z7555,Z2180,Z2180⟩,Z3263⟩,⟨⟨Z465,(R (R (R Z4832 u8 8) u43 43) u72 72),Z465,Z465⟩,⟨Z1409,Z6460,Z1409,Z1409⟩,(R u128 (R u80 Z2481 80) 128),Z3547⟩,⟨⟨(R u80 Z819 80),(R Z5095 u42 42),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1582 93),Z6662,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R (R Z2651 u20 20) u36 36),Z3876⟩,⟨⟨(R u84 Z1041 84),Z5978,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1856,Z7224,Z1856,Z1856⟩,(R u113 Z2928 113),(R Z4159 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4336,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1124,Z6050,Z1124,Z1124⟩,⟨Z1943,Z7373,Z1943,Z1943⟩,Z2999⟩,⟨⟨Z256,(R (R Z4770 u8 8) u72 72),Z256,Z256⟩,⟨Z1327,Z6278,Z1327,Z1327⟩,⟨(R u45 Z2297 45),(R Z7692 u28 28),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3339⟩,⟨⟨Z554,(R (R (R Z4854 u8 8) u48 48) u72 72),Z554,Z554⟩,⟨(R u93 Z1490 93),(R Z6510 u28 28),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2521 113),Z3635⟩,⟨⟨(R u84 Z921 84),Z5422,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u128 (R u80 Z1648 80) 128),(R Z6831 u28 28),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,Z2769,(R (R Z3995 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4434,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1154,Z6106,Z1154,Z1154⟩,⟨Z1975,Z7508,Z1975,Z1975⟩,(R u60 (R u44 Z3055 44) 60)⟩,⟨⟨Z298,(R (R Z4802 u8 8) u72 72),Z298,Z298⟩,⟨Z1353,Z6390,Z1353,Z1353⟩,⟨(R u109 Z2324 109),Z7803,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3456⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4872 u8 8) u72 72) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1506 29),Z6554,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2553 113),Z3690⟩,⟨⟨Z979,(R (R Z5547 u36 36) u120 120),Z979,Z979⟩,⟨(R Z1735 u36 36),(R Z6988 u28 28),(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2804,(R (R (R Z4018 u8 8) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4606 u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1196,Z6156,Z1196,Z1196⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z7531,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,(R u128 Z3197 128)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R (R Z4819 u8 8) u42 42) u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1394,Z6432,Z1394,Z1394⟩,(R u109 Z2365 109),Z3506⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4892 u8 8) u43 43) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1554 29),Z6594,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2602 113),Z3826⟩,⟨⟨(R u84 Z1029 84),(R (R Z5784 u36 36) u120 120),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1799,(R Z7118 u28 28),Z1799,Z1799⟩,Z2846,(R (R Z4043 u8 8) u72 72)⟩⟩,⟨⟨⟨Z139,(R (R Z4751 u8 8) u72 72),Z139,Z139⟩,⟨Z1229,Z6210,Z1229,Z1229⟩,⟨(R Z2185 u108 108),Z7625,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u128 Z3306 128)⟩,⟨⟨Z495,(R (R Z4837 u8 8) u72 72),Z495,Z495⟩,⟨Z1440,Z6472,Z1440,Z1440⟩,(R u49 Z2494 49),Z3566⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z5161 u120 120),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1592 93),Z6676,(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2681,Z3880⟩,⟨⟨(R u93 Z1070 93),(R Z5988 u28 28),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1865 u108 108),(R Z7245 u28 28),(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2942,(R Z4175 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4196,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u93 Z1088 93),Z6008,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1870 u108 108),Z7307,(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2982⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4757 u8 8) u72 72),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u29 Z1255 29),Z6226,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2230,(R Z7639 u28 28),Z2230,Z2230⟩,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩,⟨⟨(R Z506 u76 76),(R (R (R Z4842 u8 8) u42 42) u72 72),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1468 29),Z6482,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2508 113),Z3591⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5212 u36 36),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1627 u16 16) u28 28),Z6690,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,(R u113 Z2719 113),Z3885⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4354 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1138,Z6062,Z1138,Z1138⟩,⟨Z1960,Z7492,Z1960,Z1960⟩,Z3042⟩,⟨⟨Z281,(R (R Z4775 u8 8) u72 72),Z281,Z281⟩,⟨Z1336,(R Z6358 u28 28),Z1336,Z1336⟩,⟨(R u109 Z2313 109),(R Z7709 u28 28),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3359⟩,⟨⟨(R Z559 u76 76),(R (R (R (R Z4860 u8 8) u36 36) u72 72) u103 103),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1495 93),(R Z6520 u28 28),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2526 49),Z3645⟩,⟨⟨Z934,(R Z5464 u36 36),Z934,Z934⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6859,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2780,(R (R Z4003 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4506,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1165,(R Z6126 u28 28),Z1165,Z1165⟩,⟨Z1996,(R Z7514 u28 28),Z1996,Z1996⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z321 u8 8),(R (R (R Z4807 u8 8) u43 43) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1358,(R Z6406 u28 28),Z1358,Z1358⟩,⟨(R u45 Z2338 45),Z7835,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3464⟩,⟨⟨Z671,(R (R (R (R Z4878 u8 8) u48 48) u72 72) u103 103),Z671,Z671⟩,⟨(R u93 Z1527 93),Z6564,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2558 113),Z3763⟩,⟨⟨(R u84 Z1018 84),(R Z5601 u42 42),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1752,Z7083,Z1752,Z1752⟩,Z2828,(R (R (R Z4025 u8 8) u43 43) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4642 u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1201,Z6178,Z1201,Z1201⟩,⟨(R u109 Z2121 109),Z7540,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u65 Z441 65),(R (R Z4825 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1402,Z6442,Z1402,Z1402⟩,(R u109 Z2411 109),Z3531⟩,⟨⟨(R u80 Z757 80),(R (R (R Z4899 u8 8) u72 72) u120 120),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1565 29),Z6614,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2613 113),Z3860⟩,⟨⟨(R u84 Z1034 84),Z5907,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1817 u103 103),(R Z7177 u28 28),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2856,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4246,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1107,Z6020,Z1107,Z1107⟩,⟨(R u109 Z1906 109),Z7311,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2992⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4761 u8 8) u42 42) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1287 93),(R Z6252 u28 28),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2234,Z7663,Z2234,Z2234⟩,Z3320⟩,⟨⟨(R Z511 u76 76),(R (R Z4847 u8 8) u72 72),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1483 29),(R Z6496 u28 28),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2512 113),Z3615⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5248 u36 36),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z6704,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,Z2734,(R (R Z3980 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4386,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1142,Z6080,Z1142,Z1142⟩,⟨Z1967,Z7498,Z1967,Z1967⟩,(R Z3046 u124 124)⟩,⟨⟨Z291,(R (R (R Z4779 u8 8) u48 48) u72 72),Z291,Z291⟩,⟨Z1345,Z6368,Z1345,Z1345⟩,⟨(R u109 Z2317 109),(R Z7720 u28 28),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3378⟩,⟨⟨(R Z563 u76 76),(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1499 93),(R Z6528 u28 28),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2530 49),Z3672⟩,⟨⟨(R Z959 u20 20),(R Z5477 u120 120),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6951,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2784 u120 120),(R (R (R Z4010 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4531 u43 43),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1184,Z6134,Z1184,Z1184⟩,⟨Z2030,(R Z7519 u28 28),Z2030,Z2030⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z325 u8 8),(R (R Z4812 u8 8) u72 72),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R Z1381 u28 28),Z6414,(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u109 Z2358 109),Z3491⟩,⟨⟨(R u80 Z708 80),(R (R (R (R Z4883 u8 8) u42 42) u43 43) u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1531 93),Z6580,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2578 49),Z3799⟩,⟨⟨(R u84 Z1022 84),(R Z5615 u36 36),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1759,Z7087,Z1759,Z1759⟩,(R (R Z2836 u103 103) u120 120),(R (R (R Z4030 u8 8) u48 48) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4666 u42 42),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1216,Z6187,Z1216,Z1216⟩,⟨Z2170,Z7544,Z2170,Z2170⟩,(R u128 Z3244 128)⟩,⟨⟨Z455,(R (R Z4829 u8 8) u72 72),Z455,Z455⟩,⟨Z1406,Z6454,Z1406,Z1406⟩,(R u109 Z2424 109),Z3543⟩,⟨⟨(R u80 Z806 80),Z5088,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1569 29),Z6654,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2617 113),Z3873⟩,⟨⟨(R u84 Z1038 84),Z5958,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1850,Z7207,Z1850,Z1850⟩,(R Z2865 u64 64),Z4147⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4318,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1117,Z6038,Z1117,Z1117⟩,⟨Z1936,(R Z7348 u28 28),Z1936,Z1936⟩,(R Z2996 u124 124)⟩,⟨⟨(R u65 Z239 65),(R (R Z4766 u8 8) u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1304,Z6270,Z1304,Z1304⟩,⟨(R Z2238 u108 108),Z7680,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3333⟩,⟨⟨Z524,(R (R (R Z4851 u8 8) u72 72) u103 103),Z524,Z524⟩,⟨(R u93 Z1487 93),(R Z6502 u28 28),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2516 113),Z3620⟩,⟨⟨(R Z906 u20 20),(R Z5275 u36 36),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z6795 u28 28),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,Z2750,(R (R Z3991 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4420,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1146,Z6088,Z1146,Z1146⟩,⟨Z1972,Z7503,Z1972,Z1972⟩,(R Z3050 u124 124)⟩,⟨⟨(R Z295 u72 72),(R (R Z4799 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1349,Z6382,Z1349,Z1349⟩,⟨(R u109 Z2321 109),(R Z7730 u28 28),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3452⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R (R (R Z4869 u8 8) u42 42) u72 72),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u29 Z1503 29),Z6546,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2550 113),Z3684⟩,⟨⟨(R u84 Z969 84),(R Z5526 u43 43),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1712,(R Z6982 u28 28),Z1712,Z1712⟩,Z2795,(R (R Z4014 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4586 u36 36),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1192,Z6148,Z1192,Z1192⟩,⟨Z2067,Z7526,Z2067,Z2067⟩,(R Z3182 u64 64)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R (R Z4816 u8 8) u36 36) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1390,Z6426,Z1390,Z1390⟩,(R u109 Z2362 109),Z3500⟩,⟨⟨Z724,(R (R (R Z4888 u8 8) u42 42) u72 72),Z724,Z724⟩,⟨(R u93 Z1535 93),Z6588,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2589 49),Z3818⟩,⟨⟨(R u84 Z1026 84),(R (R (R Z5761 u36 36) u42 42) u103 103),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1765,Z7093,Z1765,Z1765⟩,Z2841,(R (R (R Z4035 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4716 u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1226 u8 8) u20 20),Z6194,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2182,Z7559,Z2182,Z2182⟩,(R u128 Z3293 128)⟩,⟨⟨(R u12 Z471 12),(R (R (R Z4833 u8 8) u48 48) u72 72),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1410,Z6462,Z1410,Z1410⟩,(R u49 Z2490 49),Z3550⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R Z5141 u42 42),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1583 93),Z6666,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u84 Z2664 84),Z3877⟩,⟨⟨Z1042,Z5980,Z1042,Z1042⟩,⟨Z1857,Z7235,Z1857,Z1857⟩,(R u113 Z2933 113),(R Z4162 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4338 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1128,Z6052,Z1128,Z1128⟩,⟨Z1945,Z7390,Z1945,Z1945⟩,(R u60 Z3006 60)⟩,⟨⟨Z265,(R (R Z4771 u8 8) u72 72),Z265,Z265⟩,⟨(R Z1329 u28 28),Z6280,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u45 Z2301 45),(R Z7693 u28 28),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3351⟩,⟨⟨Z555,(R (R (R Z4855 u8 8) u72 72) u120 120),Z555,Z555⟩,⟨(R u93 Z1491 93),(R Z6512 u28 28),(R u93 Z1491 93),(R u93 Z1491 93)⟩,Z2522,Z3639⟩,⟨⟨(R u84 Z922 84),(R Z5423 u103 103),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u80 Z1649 80),(R Z6834 u28 28),(R u80 Z1649 80),(R u80 Z1649 80)⟩,Z2770,(R (R Z3996 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4442 u42 42),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1155,Z6114,Z1155,Z1155⟩,⟨Z1976,Z7509,Z1976,Z1976⟩,(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨(R Z299 u72 72),(R (R (R Z4803 u8 8) u36 36) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1354,Z6392,Z1354,Z1354⟩,⟨(R u109 Z2325 109),Z7804,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3458⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4874 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1507 29),Z6556,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2554 113),Z3691⟩,⟨⟨Z980,(R Z5550 u36 36),Z980,Z980⟩,⟨(R (R Z1736 u36 36) u42 42),Z7029,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,Z2807,(R (R (R Z4019 u8 8) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4614,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1197,Z6158,Z1197,Z1197⟩,⟨Z2083,Z7533,Z2083,Z2083⟩,(R u128 Z3198 128)⟩,⟨⟨(R Z352 u103 103),(R (R (R Z4820 u8 8) u43 43) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1395,Z6434,Z1395,Z1395⟩,(R u45 Z2396 45),Z3517⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4893 u8 8) u43 43) u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1555 29),Z6606,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2603 113),Z3827⟩,⟨⟨(R u84 Z1030 84),(R Z5788 u36 36),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1800,(R Z7123 u28 28),Z1800,Z1800⟩,Z2847,(R (R Z4044 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,(R (R Z4753 u8 8) u72 72),Z141,Z141⟩,⟨(R u84 Z1232 84),Z6212,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R Z2186 u108 108),(R Z7633 u28 28),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩,⟨⟨Z502,(R (R Z4838 u8 8) u72 72),Z502,Z502⟩,⟨(R u84 Z1441 84),Z6474,(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u49 Z2497 49),Z3572⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z5168 u103 103) u120 120),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1593 93),Z6678,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2682 49),Z3881⟩,⟨⟨(R u93 Z1076 93),Z5990,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1866 u108 108),Z7254,(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2946,(R Z4176 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27904 ok27904)
