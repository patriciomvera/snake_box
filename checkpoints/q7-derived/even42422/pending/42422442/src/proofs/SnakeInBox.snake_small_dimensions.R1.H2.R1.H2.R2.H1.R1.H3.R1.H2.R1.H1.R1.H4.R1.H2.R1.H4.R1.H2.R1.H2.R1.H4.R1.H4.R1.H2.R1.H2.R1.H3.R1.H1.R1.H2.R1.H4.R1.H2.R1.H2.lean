import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s34562 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195157) (lf 8781397866791225835556) (lf 57349)) (node (lf 11068532865973856059404) (lf 963886874261880899) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729259987013) (lf 8264961095818015064110) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117020816129425608) (lf 1062958374113345606) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 9887797121271134789642) (lf 3260741) (lf 9003083055948826001446) (lf 9887797121271134789642)) (node (lf 134702591025331) (lf 123156845821996) (lf 134702591025331) (lf 134702591025331)) (node (lf 7718215763) (lf 8265096220299510841420) (lf 7718215763) (lf 7718215763)) (node (lf 1657385143260479568) (lf 17179983880) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 237595) (lf 3375485) (lf 9076861061328427384936) (lf 237595)) (node (lf 106115288719541) (lf 138553498501216) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056413) (lf 107762541953038) (lf 2056413) (lf 2056413)) (node (lf 113039213253971786519461942) (lf 1108015258624950280) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 56628540203047) (lf 1008895937332641822) (lf 56628540203047) (lf 56628540203047)) (node (lf 8523341871) (lf 9371864810638310735902) (lf 8523341871) (lf 8523341871)) (node (lf 1990887) (lf 1130534359360454692) (lf 1990887) (lf 1990887)) (node (lf 141304224719085) (lf 140749836845070) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1335443) (lf 3473695) (lf 891802891542118436) (lf 1335443)) (node (lf 11142328842320922066958) (lf 94568469331996) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 57729796874249) (lf 9150404814656219037748) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742765) (lf 17181139024) (lf 7315742765) (lf 7315742765))) (node (node (lf 12013707411) (lf 3178841) (lf 1153030368606601272) (lf 12013707411)) (node (lf 9002857884217955877012) (lf 105565196386356) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135043605) (lf 137999715434504) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 828752495148040200) (lf 2007157) (lf 2007157))) (node (node (lf 10551960982613777399830) (lf 10469531676) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 516139) (lf 9150359765465805717532) (lf 516139) (lf 516139)) (node (lf 6510321693) (lf 747682760227078164) (lf 6510321693) (lf 6510321693)) (node (lf 140204310192311) (lf 891794094777597964) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8486285992611741450374) (lf 954857689941966892) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 175926223028284) (lf 8264925063722461151272) (lf 175926223028284) (lf 175926223028284)) (node (lf 7852564549) (lf 1044926383417786406) (lf 7852564549) (lf 7852564549)) (node (lf 141304358887647) (lf 140753461166094) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 107763146588293) (lf 3244331) (lf 1153051257985663012) (lf 107763146588293)) (node (lf 12953428137) (lf 98966650126366) (lf 12953428137) (lf 12953428137)) (node (lf 51132727140365) (lf 9298059833138968330294) (lf 51132727140365) (lf 51132727140365)) (node (lf 139104127393965) (lf 1108015261108060268) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117110136283283) (lf 3162467) (lf 9076870042139403075640) (lf 117110136283283)) (node (lf 101717107957911) (lf 138550679928886) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116164807) (lf 130852286480392) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641320629) (lf 1071947978161569800) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 319523) (lf 12885450816) (lf 319523) (lf 319523)) (node (lf 1400987) (lf 9298113862040845713436) (lf 1400987) (lf 1400987)) (node (lf 6510338135) (lf 747682760361295894) (lf 6510338135) (lf 6510338135)) (node (lf 8121131065) (lf 127550328799244) (lf 8121131065) (lf 8121131065))) (node (node (lf 11342766245) (lf 1116991674574110772) (lf 11342766245) (lf 11342766245)) (node (lf 1630403) (lf 9150485872852442087464) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 101165472284728) (lf 7047274567) (lf 7047274567)) (node (lf 9482770506747171569856) (lf 7305739396888977145876) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1188972292462395396) (lf 3309881) (lf 891803991053746214) (lf 1188972292462395396)) (node (lf 31339638579237) (lf 109962437656616) (lf 31339638579237) (lf 31339638579237)) (node (lf 6376005647) (lf 9298122889031309770816) (lf 6376005647) (lf 6376005647)) (node (lf 8523735147) (lf 81365202731016) (lf 8523735147) (lf 8523735147))) (node (node (lf 10256632915856606773254) (lf 3391859) (lf 1071965570347958342) (lf 10256632915856606773254)) (node (lf 9076653868811560468630) (lf 116561923440716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510256201) (lf 127553751547916) (lf 6510256201) (lf 6510256201)) (node (lf 9298276040563618382004) (lf 1098986069003108360) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 125905692598437) (lf 16912769148) (lf 125905692598437) (lf 125905692598437)) (node (lf 16980123837) (lf 8264925058224903012382) (lf 16980123837) (lf 16980123837)) (node (lf 17248821471) (lf 140754333909014) (lf 17248821471) (lf 17248821471)) (node (lf 1121531563521933496) (lf 891802890870751246) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 90068884478223274941366282) (lf 1144019869408149568) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8412634141899923931268) (lf 9150404810258172526636) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781927) (lf 140754334187576) (lf 16577781927) (lf 16577781927)) (node (lf 3482023) (lf 1153012774138593302) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 155655) (lf 3211543) (lf 7231952429390097743908) (lf 155655)) (node (lf 12684992677) (lf 1117010366271782998) (lf 12684992677) (lf 12684992677)) (node (lf 44535120453641) (lf 7896107279136445759534) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117020816129196200) (lf 1130537660177088582) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 3154239499) (lf 3211591) (lf 7305793459875714990136) (lf 3154239499)) (node (lf 103916265447573) (lf 98967723868206) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916691) (lf 9372081019704308629600) (lf 14295916691) (lf 14295916691)) (node (lf 202317388120144) (lf 882786895388639240) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 1269907) (lf 3473789) (lf 1153052362329145452) (lf 1269907)) (node (lf 136901614297257) (lf 139654889193596) (lf 136901614297257) (lf 136901614297257)) (node (lf 2056415) (lf 16844980238) (lf 2056415) (lf 2056415)) (node (lf 136905775538391) (lf 140753461166088) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 88859811120682653817520134) (lf 819747502097350696) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 17114341567) (lf 9298122870339612098590) (lf 17114341567) (lf 17114341567)) (node (lf 1925315) (lf 1130538757407031332) (lf 1925315) (lf 1925315)) (node (lf 9445872513900345131228) (lf 1071965570347876366) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1409359877) (lf 3195173) (lf 9076689887159191650340) (lf 1409359877)) (node (lf 16040452267) (lf 105563585773596) (lf 16040452267) (lf 16040452267)) (node (lf 13490503876) (lf 7896107282434980642868) (lf 13490503876) (lf 13490503876)) (node (lf 8389501005) (lf 1071984265065775208) (lf 8389501005) (lf 8389501005))) (node (node (lf 7748434236364146507923) (lf 3342681) (lf 1098979471933440056) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 117659824472116) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098999269653364932) (lf 101163324604424) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 68727597867093) (lf 1044925280483049480) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 999903581552459926) (lf 11543085091) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564861) (lf 7896026204447548293148) (lf 1564861) (lf 1564861)) (node (lf 6241755165) (lf 1130512368053829652) (lf 6241755165) (lf 6241755165)) (node (lf 9150697582724241866934) (lf 90165322481676) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 31338833174565) (lf 1135001675037114412) (lf 31338833174565) (lf 31338833174565)) (node (lf 17248559295) (lf 7379517376979811090472) (lf 17248559295) (lf 17248559295)) (node (lf 16443580645) (lf 1071947981182058534) (lf 16443580645) (lf 16443580645)) (node (lf 9445881521099733975230) (lf 7231862348601457147924) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2617319431) (lf 3359023) (lf 7305739406784581795878) (lf 2617319431)) (node (lf 105564794618024) (lf 112160789856286) (lf 105564794618024) (lf 105564794618024)) (node (lf 100344827939109294114947084) (lf 9371909859828724056118) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413930401964) (lf 140754334613612) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 117110136283269) (lf 3178857) (lf 891820483728162884) (lf 117110136283269)) (node (lf 135802102669463) (lf 116561118134336) (lf 135802102669463) (lf 135802102669463)) (node (lf 122609976533143) (lf 135250333057032) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104933028069) (lf 882806686598234120) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1368227) (lf 13691543628) (lf 1368227) (lf 1368227)) (node (lf 1548349) (lf 9298275991627431346204) (lf 1548349) (lf 1548349)) (node (lf 8523604055) (lf 1130511268676403222) (lf 8523604055) (lf 8523604055)) (node (lf 136905775554793) (lf 1108015258624950284) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 128105521160359) (lf 963870381587324982) (lf 128105521160359) (lf 128105521160359)) (node (lf 97926090784102505085681668) (lf 8265060171711282511912) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449927719) (lf 1062950677531951160) (lf 7449927719) (lf 7449927719)) (node (lf 3162371) (lf 9076626827968315326484) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1188989886728839174) (lf 3522875) (lf 9002902911963730853926) (lf 1188989886728839174)) (node (lf 64324987412501) (lf 123156577386536) (lf 64324987412501) (lf 64324987412501)) (node (lf 12322920488879407054862) (lf 9371864833728054919240) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 140203773485231) (lf 5368807432) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 118209782145171) (lf 3309941) (lf 1153049061244076102) (lf 118209782145171)) (node (lf 66524279136309) (lf 138552156323916) (lf 66524279136309) (lf 66524279136309)) (node (lf 1549304248285167688) (lf 138004682096652) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 2023543) (lf 1062958370958917640) (lf 2023543) (lf 2023543))) (node (node (lf 125906229502117) (lf 17046683715) (lf 125906229502117) (lf 125906229502117)) (node (lf 12684992669) (lf 7896026205547059920926) (lf 12684992669) (lf 12684992669)) (node (lf 827459) (lf 1130504672546062372) (lf 827459) (lf 827459)) (node (lf 1024123) (lf 1098968476816801806) (lf 1024123) (lf 1024123))) (node (node (lf 11745452171) (lf 963880277192015939) (lf 11745452171) (lf 11745452171)) (node (lf 5839069255) (lf 7527172396562072010796) (lf 5839069255) (lf 5839069255)) (node (lf 8121032807) (lf 1130531062973005892) (lf 8121032807) (lf 8121032807)) (node (lf 3211529) (lf 1153029266813255702) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204357) (lf 3391773) (lf 8707691955289546227748) (lf 1204357)) (node (lf 1433647) (lf 1144031961552699427) (lf 1433647) (lf 1433647)) (node (lf 5436416069) (lf 9298077843139431333934) (lf 5436416069) (lf 5436416069)) (node (lf 7315742763) (lf 140754334302278) (lf 7315742763) (lf 7315742763))) (node (node (lf 3154370575) (lf 3391821) (lf 9076680890955053170744) (lf 3154370575)) (node (lf 134702591025301) (lf 112161863598126) (lf 134702591025301) (lf 134702591025301)) (node (lf 8929188018558074372242) (lf 10401972232) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986896979) (lf 1107966880112607240) (lf 7986896979) (lf 7986896979))) (node (node (lf 10478020865789331144716) (lf 3383707) (lf 1153055660998295662) (lf 10478020865789331144716)) (node (lf 864792845495992488) (lf 9150296715071022415900) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1728667) (lf 130852286480398) (lf 1728667) (lf 1728667)) (node (lf 140204444672183) (lf 91262015356940) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 100616656707719) (lf 918826693899681832) (lf 100616656707719) (lf 100616656707719)) (node (lf 12819226783) (lf 9298275992726942973982) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 828753599156125734) (lf 1876069) (lf 1876069)) (node (lf 9335178535360133824700) (lf 129749620490254) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2483134469) (lf 3326245) (lf 1071946878650286116) (lf 2483134469)) (node (lf 131403384971431) (lf 117658213859356) (lf 131403384971431) (lf 131403384971431)) (node (lf 15570903236) (lf 9150539922645040398388) (lf 15570903236) (lf 15570903236)) (node (lf 68726792233005) (lf 1108013062084804712) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 29139004465157) (lf 3539291) (lf 8781695115361749106744) (lf 29139004465157)) (node (lf 65424633258007) (lf 139650057355316) (lf 65424633258007) (lf 65424633258007)) (node (lf 9003002017000365523092) (lf 108862053597192) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329169461) (lf 1107975676205760520) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1581215) (lf 11678277678) (lf 1581215) (lf 1581215)) (node (lf 2056381) (lf 9371810766343270563868) (lf 2056381) (lf 2056381)) (node (lf 16980386013) (lf 1062934734143586324) (lf 16980386013) (lf 16980386013)) (node (lf 66528440393833) (lf 891803990382395404) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 57728185999399) (lf 900815587817930787) (lf 57728185999399) (lf 57728185999399)) (node (lf 17248559289) (lf 9150404808059149271080) (lf 17248559289) (lf 17248559289)) (node (lf 15906676933) (lf 1130538757541249062) (lf 15906676933) (lf 15906676933)) (node (lf 141304359002337) (lf 9002749779680795328532) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 4764852231) (lf 3522863) (lf 8781478932684030279718) (lf 4764852231)) (node (lf 12282405043) (lf 136350046027806) (lf 12282405043) (lf 12282405043)) (node (lf 120960038027460) (lf 7822320312737077985344) (lf 120960038027460) (lf 120960038027460)) (node (lf 8523735147) (lf 1130538762373087342) (lf 8523735147) (lf 8523735147))) (node (node (lf 954862087049461892) (lf 3342697) (lf 1153049061109858372) (lf 954862087049461892)) (node (lf 105015642742935) (lf 138551351017536) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568553951382) (lf 85222083428364) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905641205941) (lf 1062950674377408520) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 29140078370853) (lf 14362632278) (lf 29140078370853) (lf 29140078370853)) (node (lf 8389140541) (lf 7379454321087469649950) (lf 8389140541) (lf 8389140541)) (node (lf 8523603999) (lf 1130531059885998102) (lf 8523603999) (lf 8523603999)) (node (lf 136905775456441) (lf 1044916484389896206) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15637881001) (lf 1144014371850010678) (lf 15637881001) (lf 15637881001)) (node (lf 117111747322053) (lf 7896161319033439420456) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040927463) (lf 1130534360702631992) (lf 16040927463) (lf 16040927463)) (node (lf 3227907) (lf 140747421122580) (lf 3227907) (lf 3227907)))) (node (node (node (lf 111062084173963) (lf 3440961) (lf 1071947978161913894) (lf 111062084173963)) (node (lf 64325255864341) (lf 95669054717996) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223433) (lf 9150548940839411433544) (lf 6510223433) (lf 6510223433)) (node (lf 131407344877742) (lf 91262015356936) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118209782145159) (lf 3252619) (lf 1071984262045827152) (lf 118209782145159)) (node (lf 35737953542185) (lf 136353669906516) (lf 35737953542185) (lf 35737953542185)) (node (lf 761931) (lf 17181925388) (lf 761931) (lf 761931)) (node (lf 69827109511223) (lf 140750776483848) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 8412526037914533249156) (lf 963856087935901724) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362592311) (lf 7896071241543333707806) (lf 4362592311) (lf 4362592311)) (node (lf 942187) (lf 1130512369127571492) (lf 942187) (lf 942187)) (node (lf 2089211) (lf 91264834125838) (lf 2089211) (lf 2089211))) (node (node (lf 1417261) (lf 1144024264971190339) (lf 1417261) (lf 1417261)) (node (lf 127008023044231) (lf 8265060173910305767468) (lf 127008023044231) (lf 127008023044231)) (node (lf 8121032777) (lf 1130534361507938372) (lf 8121032777) (lf 8121032777)) (node (lf 3326217) (lf 9076861016248450646038) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204359) (lf 3522845) (lf 1153022670682914852) (lf 1204359)) (node (lf 61027123585063) (lf 1144050655733727352) (lf 61027123585063) (lf 61027123585063)) (node (lf 4899512329) (lf 9298167915131978907694) (lf 4899512329) (lf 4899512329)) (node (lf 16040943787) (lf 138004547862608) (lf 16040943787) (lf 16040943787))) (node (node (lf 5570207763) (lf 3457359) (lf 8707755016679445807160) (lf 5570207763)) (node (lf 6936804533563976614036) (lf 136351119769646) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6241820741) (lf 85222083428360) (lf 6241820741) (lf 6241820741)) (node (lf 16577880275) (lf 891795194289242120) (lf 16577880275) (lf 16577880275))) (node (node (lf 990895282651873428) (lf 3506559) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1116998273120764072) (lf 8264898035527627112476) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1810525) (lf 17181138958) (lf 1810525) (lf 1810525)) (node (lf 140204310421719) (lf 130849265795084) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 127005875364007) (lf 1144006675268616232) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581121) (lf 7895981175048344272936) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 891803996086911014) (lf 7047258149) (lf 7047258149)) (node (lf 14093884496544365527102) (lf 1071984262045827086) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4630814725) (lf 3309863) (lf 8707908128071660404772) (lf 4630814725)) (node (lf 1433773) (lf 139648446742556) (lf 1433773) (lf 1433773)) (node (lf 1679437) (lf 7896071254737473241142) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 1130534364192292972) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10182981059645083369476) (lf 3473761) (lf 9003074058645175894072) (lf 10182981059645083369476)) (node (lf 93696104730989123407855654) (lf 116560447045686) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7986667591) (lf 127553751547912) (lf 7986667591) (lf 7986667591)) (node (lf 112434528969722038816768052) (lf 891803990382395400) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1843393) (lf 12215148598) (lf 1843393) (lf 1843393)) (node (lf 2056383) (lf 7822338307344378200092) (lf 2056383) (lf 2056383)) (node (lf 16980353229) (lf 1130538756333289492) (lf 16980353229) (lf 16980353229)) (node (lf 66528440295481) (lf 108857020432396) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 57727112224777) (lf 918833285130903604) (lf 57727112224777) (lf 57727112224777)) (node (lf 581699) (lf 7527172394363048755240) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 1130511270958104632) (lf 15369543845) (lf 15369543845)) (node (lf 141304224751841) (lf 7305658332095684329492) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 11208417415) (lf 3424567) (lf 7305793449980110340134) (lf 11208417415)) (node (lf 16308953267) (lf 95668786282536) (lf 16308953267) (lf 16308953267)) (node (lf 129757137707204) (lf 9371846814931498893376) (lf 129757137707204) (lf 129757137707204)) (node (lf 7449927727) (lf 140754334679156) (lf 7449927727) (lf 7449927727))) (node (node (lf 30238650327059) (lf 3408241) (lf 9003083072441500418116) (lf 30238650327059)) (node (lf 9076653869361651925158) (lf 123158724870216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510272597) (lf 138001057775628) (lf 6510272597) (lf 6510272597)) (node (lf 139104664330421) (lf 140749836845064) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 88255274378863047984037892) (lf 15033172035) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4094009373) (lf 7379472335485979164702) (lf 4094009373) (lf 4094009373)) (node (lf 14967038111) (lf 1098963531296833558) (lf 14967038111) (lf 14967038111)) (node (lf 141303956185273) (lf 1071939182068416526) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3020251147) (lf 954868679756505152) (lf 3020251147) (lf 3020251147)) (node (lf 125908377247941) (lf 9298167911833444024360) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577847527) (lf 1107986671658254392) (lf 16577847527) (lf 16577847527)) (node (lf 3318163) (lf 738672807629848598) (lf 3318163) (lf 3318163)))) (node (node (node (lf 42334217805837) (lf 3547567) (lf 8781695105466144456742) (lf 42334217805837)) (node (lf 93091568025198314593337364) (lf 109962706092076) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223437) (lf 9371954905720602493000) (lf 6510223437) (lf 6510223437)) (node (lf 7449976937) (lf 5368823816) (lf 7449976937) (lf 7449976937))) (node (node (lf 963870385950048390) (lf 3424633) (lf 1108015258624950352) (lf 963870385950048390)) (node (lf 11511056563710617616424) (lf 136353804124246) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 104576584825608356753915930) (lf 90170355646478) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 65428660084791) (lf 17180524552) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 25841275035655) (lf 783715955963707422) (lf 25841275035655) (lf 25841275035655)) (node (lf 4228309039) (lf 9150485867354883948574) (lf 4228309039) (lf 4228309039)) (node (lf 1990885) (lf 1130531060825522212) (lf 1990885) (lf 1990885)) (node (lf 14020088513050675347516) (lf 140748628738062) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 59926403915789) (lf 1144026466477916236) (lf 59926403915789) (lf 59926403915789)) (node (lf 8486466154191170060422) (lf 9298167914032467279916) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835915977) (lf 140754334285892) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293453) (lf 7305658340891777351716) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 90117) (lf 3277077) (lf 9002758795676143108132) (lf 90117)) (node (lf 11068532865973856010252) (lf 1117009266760155220) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 40136939708425) (lf 7379562416274619760686) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117020816129425576) (lf 1130533262130511942) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 9887797121271134789636) (lf 3293509) (lf 9076870032243798425638) (lf 9887797121271134789636)) (node (lf 99517816152213) (lf 136350985551916) (lf 99517816152213) (lf 99517816152213)) (node (lf 102158438002440724053245970) (lf 9298167931624653324364) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 202317522370664) (lf 738671705165299720) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 253979) (lf 3391869) (lf 1153051262549065832) (lf 253979)) (node (lf 101717107974313) (lf 139653010145376) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810587) (lf 138001863180302) (lf 1810587) (lf 1810587)) (node (lf 113038991888536552793096246) (lf 140753326931976) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 56628003266567) (lf 1144003926154002462) (lf 56628003266567) (lf 56628003266567)) (node (lf 8523341855) (lf 7896161313535881281566) (lf 8523341855) (lf 8523341855)) (node (lf 1892547) (lf 1098968479434702884) (lf 1892547) (lf 1892547)) (node (lf 141304224719037) (lf 1044942872669356046) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 7158066364012550996100) (lf 3490079) (lf 8560181053094384680996) (lf 7158066364012550996100)) (node (lf 11142328850567594852366) (lf 95667980976156) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7047028745) (lf 7379562419573154644020) (lf 7047028745) (lf 7047028745)) (node (lf 68726792478765) (lf 17181925456) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14161191059) (lf 3211609) (lf 1044936275599687736) (lf 14161191059)) (node (lf 9002857885867424645268) (lf 109963242962996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 117112149942421) (lf 91269867290632) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727597867123) (lf 882795691481792520) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10551960982613777399822) (lf 10940039198) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 417835) (lf 9297933718055750565916) (lf 417835) (lf 417835)) (node (lf 8389369941) (lf 1130494775867523092) (lf 8389369941) (lf 8389369941)) (node (lf 9372063017957968363734) (lf 747687700647411724) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 8486322021408760414342) (lf 963864884028997667) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 175926223028280) (lf 9371729708147047514152) (lf 175926223028280) (lf 175926223028280)) (node (lf 7852564517) (lf 1130531060959739942) (lf 7852564517) (lf 7852564517)) (node (lf 141304358887615) (lf 675621313334919188) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1105927) (lf 3375405) (lf 9003083054849314373668) (lf 1105927)) (node (lf 1417385) (lf 100066161770526) (lf 1417385) (lf 1417385)) (node (lf 59928820162573) (lf 9371846809433940754486) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413930598604) (lf 1108015258960576620) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 99516339626117) (lf 3195235) (lf 1153052358839484472) (lf 99516339626117)) (node (lf 105015777091751) (lf 139650191573046) (lf 105015777091751) (lf 105015777091751)) (node (lf 118211661586583) (lf 138004682096648) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664576213) (lf 1098969576328445960) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 352291) (lf 13422362691) (lf 352291) (lf 352291)) (node (lf 2056363) (lf 9298122869240100470812) (lf 2056363) (lf 2056363)) (node (lf 794719) (lf 1130494776001740822) (lf 794719) (lf 794719)) (node (lf 8121032761) (lf 130849266335756) (lf 8121032761) (lf 8121032761))) (node (node (lf 128104447402149) (lf 900819991971561526) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663171) (lf 9298059825442386935848) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 138001057972280) (lf 7047274535) (lf 7047274535)) (node (lf 1157564759124213952) (lf 828743700665794580) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 1188989884648439812) (lf 3359035) (lf 8560181054193896308774) (lf 1188989884648439812)) (node (lf 64325255864371) (lf 112161460944936) (lf 64325255864371) (lf 64325255864371)) (node (lf 7449747471) (lf 9371909865326282195008) (lf 7449747471) (lf 7449747471)) (node (lf 69826438324271) (lf 90162369495048) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10256777044238822162438) (lf 3178869) (lf 140750776565830) (lf 10256777044238822162438)) (node (lf 1515577) (lf 117661435084876) (lf 1515577) (lf 1515577)) (node (lf 8120967253) (lf 138004279394316) (lf 8120967253) (lf 8120967253)) (node (lf 9150688575524852891828) (lf 140750642249736) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 125906229469349) (lf 16912449603) (lf 125906229469349) (lf 125906229469349)) (node (lf 12685058221) (lf 9297942726354516951070) (lf 12685058221) (lf 12685058221)) (node (lf 140752589668572) (lf 747687708499165220) (lf 140752589668572) (lf 140752589668572)) (node (lf 1153058410315186360) (lf 90165322481678) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 11745468587) (lf 918844288233209928) (lf 11745468587) (lf 11745468587)) (node (lf 8412670170696942895236) (lf 7379562415175108132908) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15503777959) (lf 1130512371275055172) (lf 15503777959) (lf 15503777959)) (node (lf 3514795) (lf 7305739397988488773654) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548871) (lf 3277079) (lf 7305739405685070168100) (lf 548871)) (node (lf 15906218149) (lf 1117010363385823299) (lf 15906218149) (lf 15906218149)) (node (lf 7047028807) (lf 8265042160611307880494) (lf 7047028807) (lf 7047028807)) (node (lf 1117020815994978472) (lf 1107994370387132486) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 25840603750407) (lf 3260743) (lf 882806687403638840) (lf 25840603750407)) (node (lf 134702859493557) (lf 100067235512366) (lf 134702859493557) (lf 134702859493557)) (node (lf 16309215443) (lf 138001057775643) (lf 16309215443) (lf 16309215443)) (node (lf 1990771) (lf 891794094777597960) (lf 1990771) (lf 1990771))) (node (node (lf 1269899) (lf 3506557) (lf 9076897092324469669996) (lf 1269899)) (node (lf 136902151184565) (lf 6420178592157042720796) (lf 136902151184565) (lf 136902151184565)) (node (lf 1826971) (lf 127553751547918) (lf 1826971) (lf 1826971)) (node (lf 136905775538359) (lf 1108019656671526920) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 88859811120685952352403462) (lf 864783498371137576) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819292335) (lf 9371909846634584522782) (lf 12819292335) (lf 12819292335)) (node (lf 1925283) (lf 140748495478820) (lf 1925283) (lf 1925283)) (node (lf 9445872513900345131196) (lf 1107994367903711246) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2483101701) (lf 3227941) (lf 1153030367264423972) (lf 2483101701)) (node (lf 12819226791) (lf 109961632350236) (lf 12819226791) (lf 12819226791)) (node (lf 127556839325892) (lf 9150485879449511854132) (lf 127556839325892) (lf 127556839325892)) (node (lf 8389500973) (lf 1130534363923857512) (lf 8389500973) (lf 8389500973))) (node (node (lf 1220629) (lf 3359067) (lf 1107986671322398776) (lf 1220629)) (node (lf 65424767508519) (lf 123157382692916) (lf 65424767508519) (lf 65424767508519)) (node (lf 990909030104334484) (lf 138001057775624) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 68727597867061) (lf 1062939679260966920) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1302685) (lf 11544059948) (lf 1302685) (lf 1302685)) (node (lf 1548467) (lf 7379562406379015110684) (lf 1548467) (lf 1548467)) (node (lf 8389369885) (lf 137998642053140) (lf 8389369885) (lf 8389369885)) (node (lf 9372063017957162926262) (lf 1044925280483049484) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 22542605918217) (lf 1144008874291871788) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953559225) (lf 7527091329569755938856) (lf 12953559225) (lf 12953559225)) (node (lf 15638241477) (lf 1130534359494672422) (lf 15638241477) (lf 15638241477)) (node (lf 9445881521099197104318) (lf 7305649324896429572116) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4764803079) (lf 3408175) (lf 828753596270444582) (lf 4764803079)) (node (lf 1466419) (lf 116558836432926) (lf 1466419) (lf 1466419)) (node (lf 130305886871749) (lf 9371954895824997842998) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298226494919463764140) (lf 1099009161364930670) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 810733704834072708) (lf 3211625) (lf 1153030369411907652) (lf 810733704834072708)) (node (lf 100617327796375) (lf 117660629778496) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 138005219033096) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104933028053) (lf 891813885987192840) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1400995) (lf 13690830915) (lf 1400995) (lf 1400995)) (node (lf 4362575925) (lf 6420223629252828135454) (lf 4362575925) (lf 4362575925)) (node (lf 6376054815) (lf 891797948437413910) (lf 6376054815) (lf 6376054815)) (node (lf 136905775554745) (lf 140753461166092) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12416524453) (lf 963877534855512118) (lf 12416524453) (lf 12416524453)) (node (lf 97926681079912863791333380) (lf 9150503887250951602216) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798663) (lf 1130533261190987832) (lf 7986798663) (lf 7986798663)) (node (lf 3187075) (lf 1153022669609173012) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1188989886728839172) (lf 3350935) (lf 9076689888258703278118) (lf 1188989886728839172)) (node (lf 33538930286629) (lf 136350717116456) (lf 33538930286629) (lf 33538930286629)) (node (lf 12322920488879004368910) (lf 7896161336625625464904) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 140203773452463) (lf 127550328242184) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 100615985488007) (lf 3342709) (lf 9076861042636729712710) (lf 100615985488007)) (node (lf 35737953558569) (lf 139651667968076) (lf 35737953558569) (lf 35737953558569)) (node (lf 1549304248956272712) (lf 134150821412876) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 69827109511283) (lf 1071965570347876360) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 125906229436549) (lf 756694358065217564) (lf 125906229436549) (lf 125906229436549)) (node (lf 16980091053) (lf 8264961087021922041886) (lf 16980091053) (lf 16980091053)) (node (lf 827427) (lf 882795697320525860) (lf 827427) (lf 827427)) (node (lf 1040507) (lf 140748494503950) (lf 1040507) (lf 1040507))) (node (node (lf 15772016811) (lf 963880284506996808) (lf 15772016811) (lf 15772016811)) (node (lf 98531217821732469624815622) (lf 7896107278036934131756) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274537) (lf 1062957274601717828) (lf 7047274537) (lf 7047274537)) (node (lf 3227913) (lf 8781541974282720559126) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335429) (lf 3440925) (lf 8781478931584518651940) (lf 1335429)) (node (lf 25841409253391) (lf 1144031964036055126) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729796874309) (lf 8265096203806836424750) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040960235) (lf 127553751547984) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961448981879698046982) (lf 3457357) (lf 1153029269094957112) (lf 9961448981879698046982)) (node (lf 103915996881045) (lf 116559910174766) (lf 103915996881045) (lf 103915996881045)) (node (lf 1744981) (lf 16844423176) (lf 1744981) (lf 1744981)) (node (lf 111830139851395719213236274) (lf 140747420631048) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10478164998020038606868) (lf 3408255) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1116998273120780468) (lf 9297870667660967264284) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 2056395) (lf 138004682096654) (lf 2056395) (lf 2056395)) (node (lf 136905775440087) (lf 108856348885004) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 127005875314855) (lf 918841537642201128) (lf 127005875314855) (lf 127005875314855)) (node (lf 17114325167) (lf 9372080983420424912926) (lf 17114325167) (lf 17114325167)) (node (lf 7315726437) (lf 1130504672680280102) (lf 7315726437) (lf 7315726437)) (node (lf 2089087) (lf 130849266335758) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630618117) (lf 3162407) (lf 1098968476817162276) (lf 4630618117)) (node (lf 1071961176664260774) (lf 123155772080156) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 630859) (lf 9298113875234985246772) (lf 630859) (lf 630859)) (node (lf 110016824868412175078228012) (lf 1130538761970434152) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 46731190509573) (lf 3318163) (lf 9076843020541638803512) (lf 46731190509573)) (node (lf 65425170161703) (lf 105565330604086) (lf 65425170161703) (lf 65425170161703)) (node (lf 1098999269653250196) (lf 138001997414408) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 112434676557187077582389332) (lf 140748494503944) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1843359) (lf 11677491246) (lf 1843359) (lf 1843359)) (node (lf 1564851) (lf 8265042150715703230492) (lf 1564851) (lf 1564851)) (node (lf 14832804045) (lf 1071941933398343700) (lf 14832804045) (lf 14832804045)) (node (lf 8121147509) (lf 1044926379994693644) (lf 8121147509) (lf 8121147509))) (node (node (lf 57727112241161) (lf 1144009973803499566) (lf 57727112241161) (lf 57727112241161)) (node (lf 17248559289) (lf 7379562412976084877352) (lf 17248559289) (lf 17248559289)) (node (lf 15906676901) (lf 140748629696550) (lf 15906676901) (lf 15906676901)) (node (lf 141304359002305) (lf 1153011674492731412) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 2617434119) (lf 3391797) (lf 9002839861568947552294) (lf 2617434119)) (node (lf 12148170899) (lf 138549069316126) (lf 12148170899) (lf 12148170899)) (node (lf 129756131049668) (lf 7896107289032050409536) (lf 129756131049668) (lf 129756131049668)) (node (lf 909419) (lf 140753461534830) (lf 909419) (lf 909419))) (node (node (lf 7822230220957683957892) (lf 3244397) (lf 9003074065242245660740) (lf 7822230220957683957892)) (node (lf 135802505322663) (lf 139650862661696) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108003719927611542) (lf 137998641561612) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905641074869) (lf 1071957873766367240) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 29139809902597) (lf 14362001475) (lf 29139809902597) (lf 29139809902597)) (node (lf 4094074925) (lf 8264898036627138740254) (lf 4094074925) (lf 4094074925)) (node (lf 15101321431) (lf 1062934734277804054) (lf 15101321431) (lf 15101321431)) (node (lf 141303956283625) (lf 738672804676943886) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1044936279962468516) (lf 900825483422728227) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 125907840344261) (lf 9298113868637915480104) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577798375) (lf 1098979474550980664) (lf 16577798375) (lf 16577798375)) (node (lf 3260675) (lf 9076861015148939018260) (lf 3260675) (lf 3260675)))) (node (node (node (lf 24740957888523) (lf 3473729) (lf 1098969576328790054) (lf 24740957888523)) (node (lf 64324987297813) (lf 98967589650476) (lf 64324987297813) (lf 64324987297813)) (node (lf 663625) (lf 9298122893429356281928) (lf 663625) (lf 663625)) (node (lf 139654017663150) (lf 101158827966472) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 819742003734659206) (lf 3277175) (lf 1099005860212703312) (lf 819742003734659206)) (node (lf 66524816023605) (lf 138552693194836) (lf 66524816023605) (lf 66524816023605)) (node (lf 1007709) (lf 85222083428366) (lf 1007709) (lf 1007709)) (node (lf 66528440279095) (lf 127550328799240) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 8412526040113556504708) (lf 1008892084880695324) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592303) (lf 8265006123018195828766) (lf 4362592303) (lf 4362592303)) (node (lf 106994141370981130044981282) (lf 90170356006948) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056435) (lf 1044926379994693646) (lf 2056435) (lf 2056435))) (node (node (lf 24741897609229) (lf 954875282128011340) (lf 24741897609229) (lf 24741897609229)) (node (lf 1035945575462789314) (lf 8265096202707324796972) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8121032745) (lf 1098986071620747332) (lf 8121032745) (lf 8121032745)) (node (lf 3178765) (lf 1153052356557783062) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1335431) (lf 3359007) (lf 882795692287361060) (lf 1335431)) (node (lf 61026049777679) (lf 1144052854756982908) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729259970569) (lf 9371954891426951331886) (lf 57729259970569) (lf 57729259970569)) (node (lf 9224444023324234301610) (lf 138004682096720) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5570224147) (lf 3539279) (lf 8781541992974418231352) (lf 5570224147)) (node (lf 9002857885867424759972) (lf 138550143057966) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7852433477) (lf 85222217662472) (lf 7852433477) (lf 7852433477)) (node (lf 16577880243) (lf 1098960780235292680) (lf 16577880243) (lf 16577880243))) (node (node (lf 1302559) (lf 3539327) (lf 1302559) (lf 1302559)) (node (lf 516157) (lf 7379472334386467536924) (lf 516157) (lf 516157)) (node (lf 6510321749) (lf 17181925390) (lf 6510321749) (lf 6510321749)) (node (lf 140204310421687) (lf 17179983884) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 127005875298439) (lf 810742501865848876) (lf 127005875298439) (lf 127005875298439)) (node (lf 1441187619047702584) (lf 8264916056523206393896) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852630117) (lf 1130512369261789222) (lf 7852630117) (lf 7852630117)) (node (lf 115457101795695841518534718) (lf 140753058463758) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11074183301) (lf 3326247) (lf 8781695104366632828964) (lf 11074183301)) (node (lf 12953444521) (lf 92369580261406) (lf 12953444521) (lf 12953444521)) (node (lf 44535388921869) (lf 8265006136212335362102) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104127590605) (lf 1099008061853302892) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10182981059645553156100) (lf 3490145) (lf 9076861034940148318264) (lf 10182981059645553156100)) (node (lf 93696104730989123407855638) (lf 117659958689846) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5839052823) (lf 138004279394312) (lf 5839052823) (lf 5839052823)) (node (lf 112434676557187076642734132) (lf 91264834125832) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 123158188507292) (lf 12214362166) (lf 123158188507292) (lf 123158188507292)) (node (lf 1466539) (lf 9150503880653881835548) (lf 1466539) (lf 1466539)) (node (lf 14832738461) (lf 140754333892628) (lf 14832738461) (lf 14832738461)) (node (lf 8121147449) (lf 1071965570347876364) (lf 8121147449) (lf 8121147449))) (node (node (lf 57728185999369) (lf 954862087988478004) (lf 57728185999369) (lf 57728185999369)) (node (lf 614467) (lf 7822320299542938452008) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 891813891691561016) (lf 1892455) (lf 1892455)) (node (lf 141304224751809) (lf 9002758786880050085908) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 13355901063) (lf 3178809) (lf 8781532975879558823974) (lf 13355901063)) (node (lf 16308920467) (lf 98967321215016) (lf 16308920467) (lf 16308920467)) (node (lf 7449747531) (lf 8265060184905422045248) (lf 7449747531) (lf 7449747531)) (node (lf 1040495) (lf 140753998405750) (lf 1040495) (lf 1040495))) (node (node (lf 47830836371475) (lf 3457393) (lf 1153055658179723332) (lf 47830836371475)) (node (lf 9076653869361651925142) (lf 136352864600136) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120885333) (lf 107762541953036) (lf 8120885333) (lf 8120885333)) (node (lf 134705544077493) (lf 891820483057057800) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 88255274414891845003001860) (lf 16644333688) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8389107757) (lf 7895981169550786134046) (lf 8389107757) (lf 8389107757)) (node (lf 17114587295) (lf 1130537656955863062) (lf 17114587295) (lf 17114587295)) (node (lf 1153058410315284712) (lf 747687700647411726) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 7181017131) (lf 1008911876090232867) (lf 7181017131) (lf 7181017131)) (node (lf 117111747289221) (lf 9371954888128416448552) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911047) (lf 1130538758749208632) (lf 16040911047) (lf 16040911047)) (node (lf 3326211) (lf 9002749780780306956310) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9887652997285959254020) (lf 3178821) (lf 1153049059096592422) (lf 9887652997285959254020)) (node (lf 93091568025198314593222676) (lf 112161729380396) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6510223433) (lf 9298276015816687157320) (lf 6510223433) (lf 6510223433)) (node (lf 7449976913) (lf 127550328258568) (lf 7449976913) (lf 7449976913))) (node (node (lf 963870386419851398) (lf 3449251) (lf 140753461166160) (lf 963870386419851398)) (node (lf 11511308765289750364200) (lf 138552827412566) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1827037) (lf 137999715434510) (lf 1827037) (lf 1827037)) (node (lf 69826975031351) (lf 1062977062656868360) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 56628003282983) (lf 819744752982736926) (lf 56628003282983) (lf 56628003282983)) (node (lf 4228309023) (lf 9298059819944828796958) (lf 4228309023) (lf 4228309023)) (node (lf 1876163) (lf 1062939682415673380) (lf 1876163) (lf 1876163)) (node (lf 14020088513050675216444) (lf 101160438923278) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 11068316684945203691532) (lf 1144026463994478659) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1035945575395639430) (lf 9371954890327439704108) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136904835915945) (lf 138001997496390) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162383) (lf 747687703466000420) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 155653) (lf 3326229) (lf 9076545771971115532324) (lf 155653)) (node (lf 11611234469) (lf 1117009263874179139) (lf 11611234469) (lf 11611234469)) (node (lf 5436416071) (lf 8265006131814288850990) (lf 5436416071) (lf 5436416071)) (node (lf 1049465172316979368) (lf 1071965573368102982) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 25840603750411) (lf 3342661) (lf 1153052357631524902) (lf 25840603750411)) (node (lf 134702322573477) (lf 138550008840236) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430150867) (lf 9298167936022699835476) (lf 14430150867) (lf 14430150867)) (node (lf 202317522370640) (lf 747678904554258440) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 1286299) (lf 3416479) (lf 1153052362060709992) (lf 1286299)) (node (lf 136901614297269) (lf 138555109113976) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827027) (lf 108862053597198) (lf 1827027) (lf 1827027)) (node (lf 113039213253971785714155574) (lf 1099009158747635720) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 88858040197222780681601030) (lf 774711505823563816) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953575607) (lf 8265096195010743402526) (lf 12953575607) (lf 12953575607)) (node (lf 1892515) (lf 1130537657895387172) (lf 1892515) (lf 1892515)) (node (lf 141304224653501) (lf 108857020432398) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1089541) (lf 3522847) (lf 8781541981979301953572) (lf 1089541)) (node (lf 11142328850567594819598) (lf 98966515908636) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128106595147973) (lf 7527172400960118521908) (lf 128106595147973) (lf 128106595147973)) (node (lf 8389501029) (lf 1062977065811017832) (lf 8389501029) (lf 8389501029))) (node (node (lf 12013723795) (lf 3277145) (lf 1062950674377605176) (lf 12013723795)) (node (lf 1499191) (lf 112162266251316) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 137999849668616) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528306159701) (lf 891802890870751240) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 86441664369572064459407374) (lf 10603749406) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1007667) (lf 9371720694350722990108) (lf 1007667) (lf 1007667)) (node (lf 6241820701) (lf 1130504671472320532) (lf 6241820701) (lf 6241820701)) (node (lf 9372063017957968363702) (lf 882795691481792524) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 8486322024707295297670) (lf 1008900880973791267) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 175926223011896) (lf 6715425583125804515368) (lf 175926223011896) (lf 175926223011896)) (node (lf 6778560549) (lf 1062940781927301158) (lf 6778560549) (lf 6778560549)) (node (lf 9445881521099734106334) (lf 6125057704176870785044) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1006706695) (lf 3391789) (lf 1153052357497307172) (lf 1006706695)) (node (lf 1581229) (lf 105563719991326) (lf 1581229) (lf 1581229)) (node (lf 59928551661581) (lf 8265060179407863906358) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930598572) (lf 1130538762238869612) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 117108525670533) (lf 3309923) (lf 9076897063737167347768) (lf 117108525670533)) (node (lf 101717107859607) (lf 109964048269376) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164759) (lf 134150821412872) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104664576181) (lf 1107976775717404680) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 417827) (lf 13423370312) (lf 417827) (lf 417827)) (node (lf 2056347) (lf 9298167905236374257692) (lf 2056347) (lf 2056347)) (node (lf 8523620447) (lf 1130504671606538262) (lf 8523620447) (lf 8523620447)) (node (lf 13872496543863466164280) (lf 17180524556) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12416524455) (lf 918834384642531382) (lf 12416524455) (lf 12416524455)) (node (lf 1728707) (lf 9371846801737359360040) (lf 1728707) (lf 1728707)) (node (lf 7986864231) (lf 1044936279022436408) (lf 7986864231) (lf 7986864231)) (node (lf 1157564758855778496) (lf 8707691946493453205524) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 9740205152082650513412) (lf 3391803) (lf 8707755006783841157158) (lf 9740205152082650513412)) (node (lf 29140480991253) (lf 116559507521576) (lf 29140480991253) (lf 29140480991253)) (node (lf 7449665551) (lf 9298167925027583557696) (lf 7449665551) (lf 7449665551)) (node (lf 8523735143) (lf 91262015340552) (lf 8523735143) (lf 8523735143))) (node (node (lf 100615985488019) (lf 3195253) (lf 8707908146763358076998) (lf 100615985488019)) (node (lf 35737953558581) (lf 123158993305676) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120967241) (lf 129752774836236) (lf 8120967241) (lf 8120967241)) (node (lf 9298262528114529304756) (lf 108857020432392) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 125905424130181) (lf 17046683683) (lf 125905424130181) (lf 125905424130181)) (node (lf 12685058205) (lf 9371729702649489375262) (lf 12685058205) (lf 12685058205)) (node (lf 843877) (lf 1130494776941264932) (lf 843877) (lf 843877)) (node (lf 1153058410180968632) (lf 1044925280483049486) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 11611234443) (lf 954873077803057219) (lf 11611234443) (lf 11611234443)) (node (lf 8412670172895966150788) (lf 8265006130714777223212) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870068535266164902) (lf 138001863278660) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3547567) (lf 8781478923887937257494) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326231) (lf 828752496758816804) (lf 77978150488493595035746308)) (node (lf 15906349229) (lf 1135024764781297750) (lf 15906349229) (lf 15906349229)) (node (lf 4899528713) (lf 9298059828740921819182) (lf 4899528713) (lf 4899528713)) (node (lf 1925227) (lf 1130538759688732742) (lf 1925227) (lf 1925227))) (node (node (lf 2080497671) (lf 3293511) (lf 8781532985775163473976) (lf 2080497671)) (node (lf 101716973625493) (lf 105564793733166) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 138004682096667) (lf 14430134419) (lf 14430134419)) (node (lf 7986913395) (lf 1071938082556772360) (lf 7986913395) (lf 7986913395))) (node (node (lf 1286173) (lf 3539325) (lf 1153055660864077932) (lf 1286173)) (node (lf 136901614280873) (lf 7895918118056491204636) (lf 136901614280873) (lf 136901614280873)) (node (lf 1728715) (lf 138004279394318) (lf 1728715) (lf 1728715)) (node (lf 140204444672231) (lf 140753863868424) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 100617059377319) (lf 900812295390167080) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819292319) (lf 9298167906335885885470) (lf 12819292319) (lf 12819292319)) (node (lf 1990819) (lf 140754334023716) (lf 1990819) (lf 1990819)) (node (lf 9445872513900345000124) (lf 140750776483854) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4630585349) (lf 3260709) (lf 1044925280483409956) (lf 4630585349)) (node (lf 16040452263) (lf 112160655638556) (lf 16040452263) (lf 16040452263)) (node (lf 127556839325892) (lf 9298059832039456702516) (lf 127556839325892) (lf 127556839325892)) (node (lf 7315497005) (lf 1099005862830047336) (lf 7315497005) (lf 7315497005))) (node (node (lf 29139004465171) (lf 3391835) (lf 140749837041720) (lf 29139004465171)) (node (lf 65424767508503) (lf 136351522422836) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098999269653364884) (lf 107762541953032) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 66528305913909) (lf 1071946878649925640) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12953313437) (lf 11543273516) (lf 12953313437) (lf 12953313437)) (node (lf 1548459) (lf 8265006121918684200988) (lf 1548459) (lf 1548459)) (node (lf 15101305045) (lf 1044920335634071572) (lf 15101305045) (lf 15101305045)) (node (lf 9372058511608756486326) (lf 1062939679260966924) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 57727112241189) (lf 819750800632234030) (lf 57727112241189) (lf 57727112241189)) (node (lf 1581245) (lf 7896026211044618059816) (lf 1581245) (lf 1581245)) (node (lf 15638241445) (lf 1098969578946330662) (lf 15638241445) (lf 15638241445)) (node (lf 9408965512754617893054) (lf 738671708118220820) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1543626759) (lf 3457327) (lf 8560118003799113007142) (lf 1543626759)) (node (lf 3691421747) (lf 117658348077086) (lf 3691421747) (lf 3691421747)) (node (lf 130306960629957) (lf 9298276005921082507318) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135037413527748780) (lf 1130537662861443182) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 954848892909928580) (lf 3260777) (lf 1044942872669454404) (lf 954848892909928580)) (node (lf 135801968418983) (lf 123158187999296) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553951430) (lf 17181138952) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104933028021) (lf 101160438923272) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1466531) (lf 14228414548) (lf 1466531) (lf 1466531)) (node (lf 4362575917) (lf 6715371534432717832222) (lf 4362575917) (lf 4362575917)) (node (lf 1040479) (lf 1130512368188047382) (lf 1040479) (lf 1040479)) (node (lf 141303956300009) (lf 738671705165299726) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 15637749925) (lf 1116992774085738550) (lf 15637749925) (lf 15637749925)) (node (lf 97926681115941660810297348) (lf 9298077839840896450600) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798631) (lf 1071957876786708536) (lf 7986798631) (lf 7986798631)) (node (lf 3195139) (lf 891794095449096212) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1006739467) (lf 3375425) (lf 1153030367398641702) (lf 1006739467)) (node (lf 31339638464533) (lf 138549740404776) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223437) (lf 9371900862525073948744) (lf 6510223437) (lf 6510223437)) (node (lf 139654017663206) (lf 81365202747400) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 118208171532423) (lf 3162487) (lf 1153052359779008582) (lf 118208171532423)) (node (lf 66524816023607) (lf 117661971955796) (lf 66524816023607) (lf 66524816023607)) (node (lf 1549304248956256328) (lf 138005084798988) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 66528440377399) (lf 1098987168514752520) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 8412526040113757855906) (lf 774708756574732316) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 16980091037) (lf 9150404802561591132190) (lf 16980091037) (lf 16980091037)) (node (lf 942183) (lf 1130511269615927332) (lf 942183) (lf 942183)) (node (lf 1007731) (lf 882796790993436686) (lf 1007731) (lf 1007731))) (node (node (lf 15771984011) (lf 1135017068199903304) (lf 15771984011) (lf 15771984011)) (node (lf 127008023060679) (lf 9298059827641410191404) (lf 127008023060679) (lf 127008023060679)) (node (lf 8121032805) (lf 1130533261996294212) (lf 8121032805) (lf 8121032805)) (node (lf 3260681) (lf 1098960780235767830) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1597573) (lf 3473693) (lf 9002839860469435924516) (lf 1597573)) (node (lf 61026049810471) (lf 1135030262339436640) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535120437257) (lf 9371900848231422787630) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726091) (lf 138004279394384) (lf 15906726091) (lf 15906726091))) (node (node (lf 1204243) (lf 3359055) (lf 891813886658396216) (lf 1204243)) (node (lf 134702859460773) (lf 117659421818926) (lf 134702859460773) (lf 134702859460773)) (node (lf 5704933445) (lf 10401988616) (lf 5704933445) (lf 5704933445)) (node (lf 16577896691) (lf 747680004065902600) (lf 16577896691) (lf 16577896691))) (node (node (lf 10478164998020038606860) (lf 3441023) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1116994424628740264) (lf 9371657643955939688476) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1663131) (lf 134150821412878) (lf 1663131) (lf 1663131)) (node (lf 136905775440055) (lf 5368823820) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 127004935774343) (lf 1008898686447255592) (lf 127004935774343) (lf 127004935774343)) (node (lf 17114325151) (lf 7379472340983537303592) (lf 17114325151) (lf 17114325151)) (node (lf 7852597349) (lf 882796796832153638) (lf 7852597349) (lf 7852597349)) (node (lf 14093884496544902529086) (lf 135247849717774) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 2483200005) (lf 3211559) (lf 1107975676206120996) (lf 2483200005)) (node (lf 11745468585) (lf 136349911810076) (lf 11745468585) (lf 11745468585)) (node (lf 15772262603) (lf 9371954894725486215220) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639757) (lf 140754334580840) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 46732801187861) (lf 3375457) (lf 1153049060304551992) (lf 46732801187861)) (node (lf 65424633159703) (lf 109963377180726) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761367) (lf 10402529288) (lf 1761367) (lf 1761367)) (node (lf 112434676557187077582389300) (lf 828753594659684360) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1581213) (lf 12080930868) (lf 1581213) (lf 1581213)) (node (lf 1564843) (lf 9298059818845317169180) (lf 1564843) (lf 1564843)) (node (lf 16980353237) (lf 1098963531162615828) (lf 16980353237) (lf 16980353237)) (node (lf 66528440393785) (lf 101160438923276) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 31338833158153) (lf 819754099167117364) (lf 31338833158153) (lf 31338833158153)) (node (lf 2105537) (lf 8265006128515753967656) (lf 2105537) (lf 2105537)) (node (lf 16443547845) (lf 140754334040102) (lf 16443547845) (lf 16443547845)) (node (lf 141304358969569) (lf 6789149498030877360148) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 4764917767) (lf 3424565) (lf 9076626837863919976486) (lf 4764917767)) (node (lf 16308936883) (lf 139648580960286) (lf 16308936883) (lf 16308936883)) (node (lf 129757137707210) (lf 8265042170506912530496) (lf 129757137707210) (lf 129757137707210)) (node (lf 7449960495) (lf 140754334629998) (lf 7449960495) (lf 7449960495))) (node (node (lf 954862087519248516) (lf 3285391) (lf 9076861041537218084932) (lf 954862087519248516)) (node (lf 135801968320663) (lf 116561655005256) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553853078) (lf 90170355646476) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104664461525) (lf 1098979471933243400) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 88253503491431971867082756) (lf 15033172003) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4094074909) (lf 9150341752166807830558) (lf 4094074909) (lf 4094074909)) (node (lf 17114603743) (lf 1130533258909286422) (lf 17114603743) (lf 17114603743)) (node (lf 141303956283577) (lf 891795194289242126) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1400875) (lf 900825483422752832) (lf 1400875) (lf 1400875)) (node (lf 112713432342661) (lf 8265105207707556298792) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638257863) (lf 1130537659237564472) (lf 15638257863) (lf 15638257863)) (node (lf 3285391) (lf 9076870022348193775636) (lf 3285391) (lf 3285391)))) (node (node (node (lf 24740957888517) (lf 3506497) (lf 140748629082150) (lf 24740957888517)) (node (lf 93089501971846011145191444) (lf 100067101294636) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 794705) (lf 9371909869724328706120) (lf 794705) (lf 794705)) (node (lf 139654017630382) (lf 107756703039496) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 963857191810515078) (lf 3309943) (lf 1108013059601662032) (lf 963857191810515078)) (node (lf 66524279119913) (lf 139652204838996) (lf 66524279119913) (lf 66524279119913)) (node (lf 761883) (lf 85222217662478) (lf 761883) (lf 761883)) (node (lf 66528440148023) (lf 130849266335752) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1368103) (lf 756694358199435294) (lf 1368103) (lf 1368103)) (node (lf 4362592287) (lf 9150449838557864919070) (lf 4362592287) (lf 4362592287)) (node (lf 1892581) (lf 137999715794980) (lf 1892581) (lf 1892581)) (node (lf 2056427) (lf 1071947978161569806) (lf 2056427) (lf 2056427))) (node (node (lf 59926403964965) (lf 1135019267223158860) (lf 59926403964965) (lf 59926403964965)) (node (lf 963880284776317062) (lf 8265105209906579554348) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047028777) (lf 1107993270875504708) (lf 7047028777) (lf 7047028777)) (node (lf 3195149) (lf 6789149506826970382372) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1597575) (lf 3408159) (lf 9002893903664964468772) (lf 1597575)) (node (lf 11142112669538808283150) (lf 86871887822876) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7047094345) (lf 9372062977818008420398) (lf 7047094345) (lf 7047094345)) (node (lf 1941613) (lf 138005084799056) (lf 1941613) (lf 1941613))) (node (node (lf 82814444134824463330082835) (lf 3293523) (lf 9002902921859335503928) (lf 82814444134824463330082835)) (node (lf 9002857885867424759956) (lf 139649654702126) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5704818709) (lf 137998775795720) (lf 5704818709) (lf 5704818709)) (node (lf 16309182643) (lf 140747554865160) (lf 16309182643) (lf 16309182643))) (node (node (lf 34636696838159) (lf 1335363) (lf 34636696838159) (lf 34636696838159)) (node (lf 499755) (lf 7895981168451274506268) (lf 499755) (lf 499755)) (node (lf 6510321741) (lf 698140415546802196) (lf 6510321741) (lf 6510321741)) (node (lf 140204310323415) (lf 738671705165299724) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 6715398561535624495238) (lf 819749701120606252) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1441187619047702584) (lf 7084333443002902364200) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693637) (lf 91269867634726) (lf 7315693637) (lf 7315693637)) (node (lf 141304358953199) (lf 1108015258624950286) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 13221666949) (lf 3457321) (lf 1153049058962374692) (lf 13221666949)) (node (lf 1433769) (lf 94568603549726) (lf 1433769) (lf 1433769)) (node (lf 59928820162629) (lf 7896107283534492270646) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590573) (lf 1130537662727225452) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 99516339626131) (lf 3514795) (lf 1153051259327840312) (lf 99516339626131)) (node (lf 93696104730988573316399126) (lf 123157516910646) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 7986667543) (lf 129752774836232) (lf 7986667543) (lf 7986667543)) (node (lf 139104933028083) (lf 1044926379994693640) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1335331) (lf 12885426211) (lf 1335331) (lf 1335331)) (node (lf 1466523) (lf 8265096193911231774748) (lf 1466523) (lf 1466523)) (node (lf 16980353181) (lf 738675561106538518) (lf 16980353181) (lf 16980353181)) (node (lf 8121131113) (lf 1098987168514752524) (lf 8121131113) (lf 8121131113))) (node (node (lf 10920940896786378440740) (lf 963869287243235380) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 680003) (lf 7896107275837910876200) (lf 680003) (lf 680003)) (node (lf 7449944167) (lf 891813889544077368) (lf 7449944167) (lf 7449944167)) (node (lf 141304224555201) (lf 9076545763175022510100) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13356032135) (lf 3211577) (lf 9002893904764476096550) (lf 13356032135)) (node (lf 8929043885775664726162) (lf 100066832859176) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7449747527) (lf 8265096213702441074752) (lf 7449747527) (lf 7449747527)) (node (lf 8523735087) (lf 140754334695542) (lf 8523735087) (lf 8523735087))) (node (node (lf 47830836371463) (lf 3482023) (lf 1044943972181082182) (lf 47830836371463)) (node (lf 9076626847213796245654) (lf 138551887888456) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510272585) (lf 138001863180300) (lf 6510272585) (lf 6510272585)) (node (lf 9298276040563618513108) (lf 107757508788232) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 88255274414894044026257412) (lf 16643981379) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8389107741) (lf 8264916051025648255006) (lf 8389107741) (lf 8389107741)) (node (lf 1843297) (lf 1107970730551590934) (lf 1843297) (lf 1843297)) (node (lf 9445854497302812360888) (lf 828752495148040206) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3154468875) (lf 1008911880586788928) (lf 3154468875) (lf 3154468875)) (node (lf 125907840311429) (lf 8264925065921484406828) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911015) (lf 140749837656120) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 9076536757075279380502) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9887797112474035109892) (lf 3195205) (lf 9076861025044543668262) (lf 9887797112474035109892)) (node (lf 101716973740197) (lf 116559775957036) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728595) (lf 9372062992111659581512) (lf 1728595) (lf 1728595)) (node (lf 7449944145) (lf 130849265795080) (lf 7449944145) (lf 7449944145))) (node (node (lf 7896026205551422750854) (lf 3187075) (lf 1108019656671526992) (lf 7896026205551422750854)) (node (lf 11511308769138242404392) (lf 139652339056726) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1810643) (lf 137999849668622) (lf 1810643) (lf 1810643)) (node (lf 113039213253971786519593046) (lf 1071984262045827080) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 30239321546759) (lf 864780749256523806) (lf 30239321546759) (lf 30239321546759)) (node (lf 8523341879) (lf 9371846796239801221150) (lf 8523341879) (lf 8523341879)) (node (lf 1876131) (lf 1130533259848810532) (lf 1876131) (lf 1876131)) (node (lf 14020088513050138345532) (lf 1044936275599491086) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 11068532865973856059428) (lf 1144026468625399884) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1646665) (lf 7379508373079091216430) (lf 1646665) (lf 1646665)) (node (lf 136904835899593) (lf 1044943975603830854) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424531) (lf 8560036937906308562980) (lf 3424531) (lf 3424531)))))) (node (node (node (node (node (lf 90119) (lf 3162391) (lf 1153012775078117412) (lf 90119)) (node (lf 15906218155) (lf 1144030862041055299) (lf 15906218155) (lf 15906218155)) (node (lf 57729796874311) (lf 9371810776238875213870) (lf 57729796874311) (lf 57729796874311)) (node (lf 9150634525732254580904) (lf 1130534361642156102) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 2080497675) (lf 3162439) (lf 9076897053841562697766) (lf 2080497675)) (node (lf 103916265447589) (lf 139649520484396) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309199059) (lf 9371954912317672259668) (lf 16309199059) (lf 16309199059)) (node (lf 202317522337872) (lf 828743699054886920) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 1302683) (lf 3441021) (lf 9076870070726705397868) (lf 1302683)) (node (lf 136902151184567) (lf 139654620758136) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827019) (lf 10402529294) (lf 1827019) (lf 1827019)) (node (lf 140204444672243) (lf 1108016358136594440) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 88859811084653856798556166) (lf 783718705078321192) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953575583) (lf 9298113863140357341214) (lf 12953575583) (lf 12953575583)) (node (lf 1990891) (lf 1107975678689460260) (lf 1990891) (lf 1990891)) (node (lf 141304224522429) (lf 1044943972181000206) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 872488965) (lf 3178789) (lf 9002902910864219226148) (lf 872488965)) (node (lf 11745452199) (lf 100066027552796) (lf 11745452199) (lf 11745452199)) (node (lf 127556839325892) (lf 7822320306140008218676) (lf 127556839325892) (lf 127556839325892)) (node (lf 7315693613) (lf 1130533264412213352) (lf 7315693613) (lf 7315693613))) (node (node (lf 14161207443) (lf 3293529) (lf 1071957873766563896) (lf 14161207443)) (node (lf 31339772796967) (lf 116560312827956) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470204565) (lf 101165472088072) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329415221) (lf 90165322481672) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12819095703) (lf 11275624488) (lf 12819095703) (lf 12819095703)) (node (lf 94905178124558540946620442) (lf 8264925057125391384604) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369933) (lf 882790749048438804) (lf 8389369933) (lf 8389369933)) (node (lf 9372063017957968232630) (lf 891802890870751244) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1384489) (lf 1008900885470511148) (lf 1384489) (lf 1384489)) (node (lf 1581247) (lf 7379508369780556333096) (lf 1581247) (lf 1581247)) (node (lf 15906709733) (lf 1130533259983028262) (lf 15906709733) (lf 15906709733)) (node (lf 9445881521099734106302) (lf 6789140490831622602772) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1543577607) (lf 3457325) (lf 9076897052742051069988) (lf 1543577607)) (node (lf 1581225) (lf 109961766567966) (lf 1581225) (lf 1581225)) (node (lf 100344827939109294114947140) (lf 9150548930943806783542) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1067481769849749676) (lf 140753327317100) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117110136348821) (lf 3342691) (lf 1153055657374416952) (lf 117110136348821)) (node (lf 135802102669479) (lf 112163071557696) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653068487) (lf 138005084798984) (lf 135804653068487) (lf 135804653068487)) (node (lf 134706483601589) (lf 140748628738056) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1351843) (lf 13690830883) (lf 1351843) (lf 1351843)) (node (lf 9224227824150015983770) (lf 9371954881531346681884) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510338079) (lf 882790749182656534) (lf 6510338079) (lf 6510338079)) (node (lf 141303956300021) (lf 1071984262045827084) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 15637749927) (lf 963870386754863158) (lf 15637749927) (lf 15637749927)) (node (lf 1613893) (lf 7822338313941447966760) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 1130531062167699512) (lf 7449927751) (lf 7449927751)) (node (lf 1157563659344150720) (lf 9002839851673342902292) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 9740205152082650513412) (lf 3440955) (lf 8781541983078813581350) (lf 9740205152082650513412)) (node (lf 64324987412517) (lf 117659019165736) (lf 64324987412517) (lf 64324987412517)) (node (lf 12322920488879407054918) (lf 7822338331533634011208) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 8523735087) (lf 108856348868616) (lf 8523735087) (lf 8523735087))) (node (node (lf 118208171532435) (lf 3277173) (lf 8781695123058330501190) (lf 118208171532435)) (node (lf 31339772813353) (lf 136353133035596) (lf 31339772813353) (lf 31339772813353)) (node (lf 12691900407449786155080) (lf 138004547862540) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 9298276040562678857908) (lf 1044943972181000200) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 99517413499013) (lf 17046986878) (lf 99517413499013) (lf 99517413499013)) (node (lf 16980091061) (lf 7084369466302363254814) (lf 16980091061) (lf 16980091061)) (node (lf 942181) (lf 828752501791981604) (lf 942181) (lf 942181)) (node (lf 2056315) (lf 1071946878649925646) (lf 2056315) (lf 2056315))) (node (node (lf 15772000427) (lf 963880277192015907) (lf 15772000427) (lf 15772000427)) (node (lf 1630279) (lf 9298023798844391161900) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 1044942876092203076) (lf 1908841) (lf 1908841)) (node (lf 3178761) (lf 1153022669743390742) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1106053) (lf 3375389) (lf 8560118002699601379364) (lf 1106053)) (node (lf 1062952877763674276) (lf 1135024762163740739) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 57729259986953) (lf 9371846805035894243374) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976939) (lf 140750777180230) (lf 7449976939) (lf 7449976939))) (node (node (lf 3154239495) (lf 3342663) (lf 9002893914660080746552) (lf 3154239495)) (node (lf 134702591025317) (lf 109962840309806) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309182611) (lf 138005084799003) (lf 16309182611) (lf 16309182611)) (node (lf 7852679251) (lf 1098959680723648520) (lf 7852679251) (lf 7852679251))) (node (node (lf 33537050976269) (lf 3359103) (lf 1153056760375722092) (lf 33537050976269)) (node (lf 136902151184553) (lf 8264852999531353325596) (lf 136902151184553) (lf 136902151184553)) (node (lf 2056403) (lf 129752774836238) (lf 2056403) (lf 2056403)) (node (lf 140204444672215) (lf 90162369511436) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 127005338443943) (lf 918826688060915747) (lf 127005338443943) (lf 127005338443943)) (node (lf 17114325175) (lf 9371954882630858309662) (lf 17114325175) (lf 17114325175)) (node (lf 8929278100447367282850) (lf 828753601303609382) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9445872513899808129212) (lf 127550328799246) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1409392645) (lf 3309861) (lf 1062939679261327396) (lf 1409392645)) (node (lf 16040583343) (lf 116558702215196) (lf 16040583343) (lf 16040583343)) (node (lf 15570903238) (lf 9371846808334429126708) (lf 15570903238) (lf 15570903238)) (node (lf 68726792429645) (lf 1130537662458789992) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 46731190509587) (lf 3490139) (lf 8707908139066776682552) (lf 46731190509587)) (node (lf 65424633258023) (lf 138550545711156) (lf 65424633258023) (lf 65424633258023)) (node (lf 1098995421161226388) (lf 138001863180296) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727329300533) (lf 1098968476816801800) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 15100797085) (lf 11677319203) (lf 15100797085) (lf 15100797085)) (node (lf 1548443) (lf 9298023790048298139676) (lf 1548443) (lf 1548443)) (node (lf 15101305037) (lf 1130531059751780372) (lf 15101305037) (lf 15101305037)) (node (lf 2039929) (lf 1071946878649925644) (lf 2039929) (lf 2039929))) (node (node (lf 31338833174537) (lf 864786796906020910) (lf 31338833174537) (lf 31338833174537)) (node (lf 1581241) (lf 8264961092519480180776) (lf 1581241) (lf 1581241)) (node (lf 16443613413) (lf 1130537658029604902) (lf 16443613413) (lf 16443613413)) (node (lf 141304359002361) (lf 8781388850795878055956) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 2617368583) (lf 3506479) (lf 8707691956389057855526) (lf 2617368583)) (node (lf 7717969971) (lf 123155906297886) (lf 7717969971) (lf 7717969971)) (node (lf 1062970472097464516) (lf 7527172407557188288576) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1957999) (lf 1108016360619688046) (lf 1957999) (lf 1957999))) (node (node (lf 954862087519248530) (lf 3309929) (lf 140750642348100) (lf 954862087519248530)) (node (lf 135801968418967) (lf 136352327729216) (lf 135801968418967) (lf 135801968418967)) (node (lf 999917328870719638) (lf 17181925384) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905641205973) (lf 1044936275599491080) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1351717) (lf 14227767363) (lf 1351717) (lf 1351717)) (node (lf 4362575901) (lf 7084306415907579953182) (lf 4362575901) (lf 4362575901)) (node (lf 778271) (lf 1044920335768289302) (lf 778271) (lf 778271)) (node (lf 141303956299961) (lf 747678904554258446) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 128105521160357) (lf 1135007172595253302) (lf 128105521160357) (lf 128105521160357)) (node (lf 97926681115943859833552900) (lf 9371864816135868874792) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6912794663) (lf 1071957874639224888) (lf 6912794663) (lf 6912794663)) (node (lf 3219847) (lf 1107966880113098772) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2885787659) (lf 3408193) (lf 1044926379995037734) (lf 2885787659)) (node (lf 64325255864357) (lf 139649252048936) (lf 64325255864357) (lf 64325255864357)) (node (lf 663629) (lf 8265105225299742343240) (lf 663629) (lf 663629)) (node (lf 1144045712696983726) (lf 90162369511432) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 118209782210711) (lf 3211639) (lf 1062977062656868432) (lf 118209782210711)) (node (lf 66524279136297) (lf 123159530176596) (lf 66524279136297) (lf 66524279136297)) (node (lf 778333) (lf 135250333057036) (lf 778333) (lf 778333)) (node (lf 69827109511255) (lf 1107994367903711240) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 8412490009117514285188) (lf 864780749122306076) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564735) (lf 7379562407478526738462) (lf 1564735) (lf 1564735)) (node (lf 843843) (lf 891802896575283236) (lf 843843) (lf 843843)) (node (lf 2072827) (lf 891803990382395406) (lf 2072827) (lf 2072827))) (node (node (lf 8633859947400709554314) (lf 1135017065582231619) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 118210990497927) (lf 9371846803936382615596) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258185) (lf 1071964473856475204) (lf 7047258185) (lf 7047258185)) (node (lf 3293449) (lf 140747555340310) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138823) (lf 3490077) (lf 9076626836764408348708) (lf 1138823)) (node (lf 34637770711055) (lf 1144037461594194016) (lf 34637770711055) (lf 34637770711055)) (node (lf 7047028805) (lf 9371909855430677545006) (lf 7047028805) (lf 7047028805)) (node (lf 16040943819) (lf 129752774836304) (lf 16040943819) (lf 16040943819))) (node (node (lf 1543675923) (lf 3408207) (lf 8560181064089500958776) (lf 1543675923)) (node (lf 134702322458773) (lf 123156980039726) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135158293) (lf 16844439560) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662515) (lf 828744798566531080) (lf 16443662515) (lf 16443662515))) (node (node (lf 12684861589) (lf 3473791) (lf 12684861589) (lf 12684861589)) (node (lf 1116998273120780456) (lf 7379454319987958022172) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 9224371956932425629850) (lf 135250333057038) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775308983) (lf 127550328258572) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 100617059360903) (lf 1116985077504344104) (lf 100617059360903) (lf 100617059360903)) (node (lf 9371810785588483047582) (lf 7822194198753371848744) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7047258181) (lf 1130511269750145062) (lf 7047258181) (lf 7047258181)) (node (lf 14093884496544902398014) (lf 17180524558) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4630683653) (lf 3260711) (lf 140748494864420) (lf 4630683653)) (node (lf 12953444525) (lf 138548935098396) (lf 12953444525) (lf 12953444525)) (node (lf 13758980235) (lf 7379562420672666271798) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639725) (lf 1071986464089030764) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10182981046450943836164) (lf 3408225) (lf 8781713129760258621496) (lf 10182981046450943836164)) (node (lf 93694038668630720082395158) (lf 112162400469046) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5839151175) (lf 16844980232) (lf 5839151175) (lf 5839151175)) (node (lf 112434676557187077582258228) (lf 882796790993436680) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1843357) (lf 12080144436) (lf 1843357) (lf 1843357)) (node (lf 1564827) (lf 9371846795140289593372) (lf 1564827) (lf 1564827)) (node (lf 14832803997) (lf 1107970730417373204) (lf 14832803997) (lf 14832803997)) (node (lf 8121147497) (lf 140749836845068) (lf 8121147497) (lf 8121147497))) (node (node (lf 57728185999397) (lf 900818892459933748) (lf 57728185999397) (lf 57728185999397)) (node (lf 565315) (lf 9371810772940340330536) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 882806692436803640) (lf 16443547813) (lf 16443547813)) (node (lf 141304358969537) (lf 7231871355800711905300) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 4765048839) (lf 3359031) (lf 1153022670817132582) (lf 4765048839)) (node (lf 12282388627) (lf 94569274638376) (lf 12282388627) (lf 12282388627)) (node (lf 1062970472097464516) (lf 9298059838636526469184) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8523735143) (lf 1130538762775740532) (lf 8523735143) (lf 8523735143))) (node (node (lf 1237015) (lf 3375473) (lf 1153051260133146692) (lf 1237015)) (node (lf 7010591510958326464662) (lf 117661166649416) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 137999849668620) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664461493) (lf 1107986671322202120) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 88255274414894044227608610) (lf 15033720928) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8389107765) (lf 9371702681051725103134) (lf 8389107765) (lf 8389107765)) (node (lf 17114587351) (lf 1130534358420930582) (lf 17114587351) (lf 17114587351)) (node (lf 136905641238713) (lf 82468740972558) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3154485291) (lf 918839882200670272) (lf 3154485291) (lf 3154485291)) (node (lf 117111478853765) (lf 9150593959243499175976) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257831) (lf 1107986673805738040) (lf 15638257831) (lf 15638257831)) (node (lf 3293443) (lf 7305649325995941199894) (lf 3293443) (lf 3293443)))) (node (node (node (lf 42333143932933) (lf 3522881) (lf 8707908129171172032550) (lf 42333143932933)) (node (lf 93091568025198314593337380) (lf 105564659515436) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436448841) (lf 9298167929425630068808) (lf 5436448841) (lf 5436448841)) (node (lf 1144045712696983726) (lf 108856348885000) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 963870386419851410) (lf 3342711) (lf 140753058463824) (lf 963870386419851410)) (node (lf 66524816023593) (lf 123159664394326) (lf 66524816023593) (lf 66524816023593)) (node (lf 778267) (lf 137998775795726) (lf 778267) (lf 778267)) (node (lf 69826975260727) (lf 134148203872264) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 30239724216359) (lf 774708756708950046) (lf 30239724216359) (lf 30239724216359)) (node (lf 8523358271) (lf 8265042151815214858270) (lf 8523358271) (lf 8523358271)) (node (lf 1925349) (lf 1044925283906158628) (lf 1925349) (lf 1925349)) (node (lf 2072701) (lf 1098969576328445966) (lf 2072701) (lf 2072701))) (node (node (lf 59926403964941) (lf 1135019264605519939) (lf 59926403964941) (lf 59926403964941)) (node (lf 1035937878814244998) (lf 9150593961442522431532) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 108807751456828358694338600) (lf 1130538759554515012) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3244301) (lf 7231871364596804927524) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204363) (lf 3440927) (lf 1153029267752779812) (lf 1204363)) (node (lf 11142328850567594852390) (lf 92369446043676) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 5436416009) (lf 7379517383576880857140) (lf 5436416009) (lf 5436416009)) (node (lf 8389501035) (lf 138005219033168) (lf 8389501035) (lf 8389501035))) (node (node (lf 10134659219) (lf 3342675) (lf 9076689898154307928120) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 100067638165556) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7852433429) (lf 90170355646472) (lf 7852433429) (lf 7852433429)) (node (lf 9224480056519836713138) (lf 747687700647411720) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10551816850382935736334) (lf 10940022812) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 516147) (lf 8264916049926136627228) (lf 516147) (lf 516147)) (node (lf 8389402717) (lf 738675560972320788) (lf 8389402717) (lf 8389402717)) (node (lf 140204310323383) (lf 747678904554258444) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 8486322024707362447522) (lf 864785697394393132) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1441187619047702584) (lf 7379481348182792060968) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693605) (lf 137999850012710) (lf 7315693605) (lf 7315693605)) (node (lf 141304358953151) (lf 1108016358136594446) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 13221798021) (lf 3162411) (lf 9076861023945032040484) (lf 13221798021)) (node (lf 1581231) (lf 95668115193886) (lf 1581231) (lf 1581231)) (node (lf 44535388872717) (lf 9150485880549023481910) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307497500845) (lf 1108015258624950299) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117108525670547) (lf 3539297) (lf 9003083065844430651448) (lf 117108525670547)) (node (lf 101717107957927) (lf 136351656640566) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426780905495) (lf 138004547862536) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905641320661) (lf 1062940778772611080) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 303139) (lf 12886237248) (lf 303139) (lf 303139)) (node (lf 2056371) (lf 9150539909450900865052) (lf 2056371) (lf 2056371)) (node (lf 1826911) (lf 1130493676490096662) (lf 1826911) (lf 1826911)) (node (lf 66528306077753) (lf 140750776483852) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10920940896786378424328) (lf 1008905283517022260) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1614019) (lf 8265042157312772997160) (lf 1614019) (lf 1614019)) (node (lf 7986815079) (lf 1130512370469748792) (lf 7986815079) (lf 7986815079)) (node (lf 1157564759124410560) (lf 7231952420594004721684) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 108862792450183) (lf 3277113) (lf 1153029267886997542) (lf 108862792450183)) (node (lf 1482805) (lf 105564391079976) (lf 1482805) (lf 1482805)) (node (lf 5436399631) (lf 9298113881832055013440) (lf 5436399631) (lf 5436399631)) (node (lf 909359) (lf 939622408) (lf 909359) (lf 909359))) (node (node (lf 47832447049751) (lf 3539313) (lf 1062958370958999622) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 139651399532616) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120967255) (lf 16844980236) (lf 8120967255) (lf 8120967255)) (node (lf 9298276040563618513076) (lf 1044942872669356040) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 99517413531813) (lf 16912449571) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953559221) (lf 7379481342685233922078) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457348688) (lf 1130538756467507222) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1153058410315284664) (lf 882795691481792526) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 7181033515) (lf 1135012670153392192) (lf 7181033515) (lf 7181033515)) (node (lf 8412670172896167502018) (lf 7379508371979579588652) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577781959) (lf 140749837393976) (lf 16577781959) (lf 16577781959)) (node (lf 3449251) (lf 7305658333195195957270) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9887797121270128132100) (lf 3227973) (lf 1153051258119880742) (lf 9887797121270128132100)) (node (lf 101716973740181) (lf 117659287601196) (lf 101716973740181) (lf 101716973740181)) (node (lf 5839167571) (lf 9372081006510169096264) (lf 5839167571) (lf 5839167571)) (node (lf 7315726417) (lf 134148203331592) (lf 7315726417) (lf 7315726417))) (node (node (lf 1269787) (lf 3219847) (lf 140753863868496) (lf 1269787)) (node (lf 11511308769138242388008) (lf 136354475212896) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1810635) (lf 101165472088078) (lf 1810635) (lf 1810635)) (node (lf 113039213253971786519593014) (lf 140753058463752) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 30239724199943) (lf 963857187447529502) (lf 30239724199943) (lf 30239724199943)) (node (lf 4228243487) (lf 9298077834343338311710) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 1071946881670430756) (lf 1925351) (lf 1925351)) (node (lf 114852565098911132447113276) (lf 1071957873766367246) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 11068532857727317475340) (lf 963886874261880867) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 4899528773) (lf 7896026214343152943150) (lf 4899528773) (lf 4899528773)) (node (lf 136904835899561) (lf 1130531063107223622) (lf 136904835899561) (lf 136904835899561)) (node (lf 3178773) (lf 8707610890496253411364) (lf 3178773) (lf 3178773)))))))
set_option maxRecDepth 524288 in
private def p34562 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fba16ec2dd06660b7a949c5a90eae181a948c04d00da003290ac13f24294a3e0a09288a51b004400780f2a51705040d78187247e019a944c5c300a60622943c6950e961ca2942c3c107e54a0e0a08097055206240719281906e0a8e46a880a853f0a8c195829ea2f701748bd40fb8a0213ec1c787a881ef03ec00c80f6a3bf1c448ef46e785e22ab417b8aa08dc3027c065464d8dce15e437046498c9a15dc324527f86620ca43d887aaa4fb14bc22c527b9212211e46e8846a4f317042fb52778e8e40da93ac1d7044549ce2dc8172a4e3128c28b526f8d2a16d436f526d87160b5a935c09f01e949a685190a70cf24292931c86b11a121169318844a4cf16c48b34159827e00c40fc8158a4cb027c06847c18ee21dbc3e0472b8d2a1b8a393c7270b021caa914c32724522402931c905122549860a4925f8bc20692434c32710f221a248ac91510b323ec42c525d8bb21e74392525b8e4a1c8c16a84cea4b3121c34f52579112239647f88e4a4ab052c0f28022a4a748d403452518e663312927c2ab0311493600d858e845f08bc3d1866ea4971cf43a190c4a4930ee402b83eaa48f20b4473c8d511cd49161288346a48700f40665241829217742c7523fa2621f9a91ec065105320a491dc8ff0fd148e689888c8a46f019491ac88711fa1f9a919c421080e32ca893c769224d1a662c787730d32145a918c13f006216640ae522f807a0f8a916c5d10c0548ae193886d245324444315227827e45cc0ae48f986e60e723efc7df11f148961a88778a4470edc1e5522191fa221a90fc5030a2a114290ec2ab1751486e09f81588ef31da43bc52198ed20d5c3bc5217876e165c20983ca90571fdc415521584da166401a815aa427165c20b85f6a4230bec41988fd10b5483e36c878ca41b027c066520b8ab60e543d552098a660f4422852078ee2155c39087a8a40b040c1bf8091024547261b991c8a4071b54361858ea4030d6c318877ca3ff157c1d091fd917622f443a51fb8ede14d43658790a3f3149c3149126a3ef0e243d551f58202127c089478f8a721e3a8f9c4750cb643ea8f8c76f0f1a1e3c34a85af0b1d033e067801101a91f3e00687cf0f9947ae02d91eaa3df1dc438387a90a0a1a7a8f6c55f0f3246a688f88b48017002c00091a8a3d70f0426585df07f547a61c987aca3cf052416281c9034547968d387eca3c716640ac51e18292071416281a2a3bf0e3c3d351dd8eaa1f128edc5d7034547660a485d7038e06828ebc49307c5475638185670bed474e2d48602a3a314cc22a51cf8da61d828e6c25105b1472e01e80d0a3930d441d051c7807a471625380d0a1eb43d48518737215543d63a1873b21e922968d8885c8fab1f5445284e8a387027c07c51c1869a446a3d6c7710f59217e46a885ea37f0efc0a3803f004546f62428516a3771094418516f8b6211341f24009801200048b751b991fe20023ecc7d911d134466898d110a2d46de8d888caa36b16e401f83e0a36722cc441516f817245bc27451b191fe20a28d7c4b509d146b612f8312906317548d147dd8fba20c2402c7dd100946ae0e381a280e3042c038422b8456089c1a351a989d245c41e651a791aa22928d2c3c107e9468e1e083f6a33f0f048cf5199850a16dc34b86e49037466440d512d8fc2208244cd12d113146863b881a50bba17843d6519f8bc60fda8cec5e10345466e04f80f2912b22548ccc9111169465e06280bf0045465629984aaa3270f041fd5191a2ea157a8c7c3c10bc60fea8c6c1490bc606928c5c64f0d09462630e8684a30f121425847f791e21fda8c2c9111129460e440880391aa200a469c8f111a546062978450a2df45bc400517f8ede1e3a8bec8ff10f945ee2f181a2a2f3204445b47e18fc222628bbc905108945d648188b6a2e7220c459882ea2e321f48b7c8ff1145204e42a88fb102544762b9911d10f51e9e3b887a6a2db21f447f88caa2d70ddc1c08c02a2d31aac1ab877aa2cf184c322516591ae1a12305c85511f6241a304c6090aea182a8b1c5810b0e19b28b0c5750aee19b28afc7e31215243e2ec872491af243c48888d6a2bb1a1446dc7e111b5450e1ac9142a2b7447c480514d86aa45328acc6ab1545455e170833b046545560a5814d068d454e3b5854d06ee196c8a9839ea2371dac88d5153902e1e6288dc65b223545463b7836b0c821e428a7c5f30d0d44d63b49134a29b1da429586ab0ef544de1b89136a29721bc408c905102120fe89c839c8f971f2c41f81e097db0d441a68beca29321bc429c90510a50f0e1e183c50a2d236646c8688a28f02ac35084aca28b016c1fb51438a5618ac3be514184a244fa59ac351069e2cd289fc1e306c60d1a89ec1010a56044a89dc76905e61aac1ce87792273240c4375137849a0aea89ac52b0ef544ce2da83e2a26323f44194675902e0e8a339c6730afe19d2897c91b10ef0e743f2c7e510ed21463f2885091831f2c4608572a25b237448b512b8446245c426c8dd109921264888848a253121425651278d0a1df446cc8d912072414481512590da448e488881aa2432464411c8bd1045447e488890ea23b23f4460511b86ee15343cc91198742205e487891110d91f8e3f18816874b11d42a1855e87470e9418d83a2a22f0404290834f02254456081854706ea0482889c65f0d0d) (ReplayFast.packedGroup 6 0xf2a970c4250c09181e30392e10c1f183c91752ad808e4c12395c5cb2559183e2d381a7035e3fec2eb86051ec601143959021084a183c80d52e18c0e169c0d392e1262b175430152fd90d623da970c60725c240d40d390210096172c97e85d70ba23fec81881af201a4b2c44688b310724afc0a082a52627062c10d8f62918723fc4618572a61722cc47a52fd8b4e069c30152e18b4e069c8f3c5d30c05220e0a481a28fb31f6444148ed91fa23b2303d1e70c0e23a67b180450c1e46ec80d460f805a018c3f488ff10fa4abc8198753206d181e8f385d5205e069c303901b005a4bf481a92e11ff601240d7900d0c1e180c2d490330e661a3424d92af110622cc47486b904be0c52307d0350b9a05041db82a50c0615dc2d490330e661a3495788831166231441c88f50ae6062c37f860f04221e4c3379030a5fb069c303901b005a4c2c7fd8049035e403497292fca6231fa4031530b8baa069c0a4930b0345181e2ea84250b56181a970cf63008a4b82985c2d51fb2011c970d2e10b5616a480d9033260b00b495792e58e0a018a8f3d02123ce1cac91751e7a04240bc0d391af201a479c7fd92e50b0215d42e885d32062183c81a85cf0282012c1dc92cb1112221c47f88fd11861f9c2b980630d1a00b4014903320363eb4980c4a705221b8a972c1a723ce3fec2e792bf054a012c9568fd9059240d4965888711fa1f9c031802d203616ac30152ad80960ee425d92ad07d5479e02583b90292175c8f381a31fb20a941639035253212fc956c887111623f446a87e710160016031800501c546be810872b835e4b947fd43cba05a0f2c982872b235e48be978900ca35f1cac39785a700d61fa43f887ef11fe21ac459887d115220e49808ffb028201248d790330e92493c81a51af8baa46bc212901b076e00b495651af87820fe48d78493245d4c06395806b0fd223fc43e85d50b4e071c3028425203600b481b83b7079a126c3a990328e571cac97bd00d235717542d393008e571cac81a806b0fde22cc41c91ab1ff64b9e0a08049249f173492751ab80d61cac81a873b0baa05248d592e6a5d7184c323406b80d2000403552e78baa169c3f487ef11fe22cc43e886105f6097c30092e7084a0edc80d52e78baa169c3008425203600b495783cd2066124c81b87810c991cae2ea83c125ce3fec02480690fd21fbc47f88b310fa20e4430872b201a4bf4975472ba5ee4c2c02481410baa169c17d818904be15bc395901b261f109430052e78baa0524973900d03924c3616381a2a5cf4b9c000804700d63f643f484cb05aa23fc43e92eca5cf17542d380690fd21fc447f886b10fa22a498592e725da12d427484930c02109480d802d255e40cc97f9036a5cf01a43f788b310c21fa447f887d054a0bec12f92e720360edc395530b8baa169c3a0903720664bfc3008493084a406c984c3b7005a0f32982c3cb205a408402593051ff605042e792d10ba601a43f788b31072061c10892e3260f184c3385305a05a4c14810804b00d21fc4435888f25964be2955c0690fe221ac447930703464aac3005307a59640d42eb83b90b4e0b547ec84bb07d6171c8188613245a06343385305a05a0f2c981c5d70b4e4b7a980c1d10c0546ae15291aaa5ff1a543c086dca5931ca416a8fd8879740b41e592c8a5fb0edc01683cd255e1274395903305223eb297dc5cd25f34b1c81a52f7854a0aa497692f589963f62979c141031206142e4821120621e7433952f18eb240da1e5c3cb205d48be24d849f203648bc7d652ef83d60d1a976c5d507820fe439484250d2a406c9749032879717541e083cb25d7406c91dc42507ed0f2e01683cb00d61c1691d887c8e031c142b68700a5d300b495743cb876e00b41e584451e514b9e2128ada8e5700b41e692af092640cc2d4872aa5934b2481652e5a3b24b8e26a9030a5c3175c96fc1c70c054b760a085cf03114b6e2eb91e6a5b3174433852d782820aa4967c189259e20ca96ac72f00960ee439d874100d240dc81a90330fe21fbc2e985a90d2a21ac459888f10724b4c7fd92d505aa3f6425d83eb0b8e40c43ce8603031a19ca96ac3b90e52497425a90310b8e0faa969c3b90282173c0c483eb054a12d439452d1a042494e025903524a64b2a967c8fd0fce01a2964d02125923fec2e7814100960ee403487e90fe21fbc47f886b11661f34447883907d6062425a84bb054a3f64810804b07723ca494e8f6300da003404a80f8a59b12ec2698a66a593408402580690fe221ac44792cb206a175c0a492c91fb20b548d552cb8772172c25c83eaa593408402580690fe221ac44783b909760fac2e3903123b308b48ec52c78e9a40da962c25f05f5038604b80e0a587074c53052b98366170c3978067206e1fbc45988390cf24ae481852c1a2fa222295fc3af062d4af64598838a577141c22752b9828206249508187054a40d410892b38bb21e74959925ca56f164c2fb52b58bb21cb4959c5870ced4ac691088c8a55f0edc2d092ad89360f32955c1c7085d13562328f6289a7134c28284d4a33f01748cf52a9890a1342953c6950b6a163a952c49d079944ce1df9132a547011c071800500cd4a8615a928ea53f1d0c39e900d052240ca94ec02b004e3ca294dc4bb15ad4a662e584bf07d54a5e93c804b252b233c03382df9166)) (q (ReplayFast.packedGroup 6 0x12f4991527790162282430c7ef116621843f8886b11a200142fb92b70b22165481790330d2a40dc3a387810e524b1436f5271894a49c291dc03d000a17dc95b85910b2a40bc8198695094e4a9c1f2863524ee1b72450cea7201a00142f39021085e48ec7ec88a1206a4c9496151d7828200142e087f10fde21ac45988d110724adc0c3902f04224cc2450c04b000a17043a192cb0972223444389eb116623f446787e7114217dc909806709d2164480d802523ad4c969929020a477408425d923aa6471ce4156932323ab16fc8ea43cd876e0f3299bc0451ec54cd60a08188a5ef05042e192f6a6670d9c1a353318cbe40c4997c5d9260d4cb63ce8722a6530fac44388fd0fce4ca291dc0050b820ee4753804b24760faa995c8fd0fce01aa994c04b264f4a740335325a5c601640a482d524bd4b8e11692e2a58b0a9496251d591a223dc8ea5321800a108c0a4917b25060a949908fd9264721ac3f8880d25454c8647b88d1000a0a9416390350b7e1cdc8ea4069808e4c3403492bea63f165439e9278a38f484c2fb901b0b2a40cc14891c6a5070524941531d829245ec1639035097a299a986c02900cd4c0625d83eaa5f7012497d81491ff54bee02480471ff63f64941c2c522f5498e34a85b5260145162f0930ca05b184c3ce866c901701748c743f3a4c61fc2002c80b000a0ff481685d50782451475383f3205a4c743a8903525060ad42e6814100a61d5c819868d0e5e12f438188f311aa20dc0c481a71016175400283fd0832406c2d58604a5f348fc03043f787820fda8a2d1451fb14bc61e0805b09960fe2941d02d101617541e0800507fa4bc47fd48f58a6612b21f9d2f91ff6403440583c1000a0ff48168ea7009206bc97d800f00b63f6415483f3206a173425e841911ea4a0c80d90331f5a16ac1f1c4a707c50fce97d801b001e4c74753902d101617541e0800507fa35d46b98419203616ac1f183e10a660fcc26084c70e12145c21a858e87e7202c1e0902d000a0ff41f943f787fa0fda98ecea7263a001481685ab0832406a98ec80b205a175400283fd0c0123d60d780490b9a1cd447a52fb901600141fe883120594be6816880b0baa0f0400283fd25e301741fb51ed8a8a47b296bc4e115e14ab6138873510c5202e810880b000948462d084a10d71218e0d782ab2422493a3fdc8fd0ff5202e2068ea68e572444431832680d3202c46a87ec800b40b403480430e56017402d8ffb1fb23a9c96b92ad0e5e1d443ab903520660ad42e684bd0d1a1c0c47988f711aa21ac3f6880d00094ab696b8ea700b63f642ea81d1255a180a96bc05d1ff63a9c02d8fd90086007480692d725f64bc21f9c5d507e54bce2ff858ea5e30aa40d781410baa0624419883711fa23543f3880b00ce4a8c01684b5203610941f952d79ff640340d78fd905524b5c2e690350796406c01680670fde22cc41c92f3206d0f2e2ea83caa5af06bc96b52c7812e127401b80b88e5740b4034872b25e24b1a96ac49f09d14b1e81692c700d14b4e1b182a0a58f1cac02181d1258e221c47e87e71d4e4b3e94e8062a58f408496590350ba64b3a395d00d20423a9c3958ffb035e4b7c81a92c7201a3a9c7fd81af25be40d42e9804325aa01ac53587f10fde08f443588b31ec62a64447883904364b4c98c90308e57403402c8fd9263a4084753872b25f14c762eb81c7259d4c6e34692f4a633161c338472b855a1caa956c5ab0b52406c9569032a5fb0aa496e406980d23a9a451c3b71145476e0a4917a91eb493c346870325fa20ea453c71705b912ce0a491da895f12bc27e84b29147127401b84e91146229c47f88b310fa23d41e685670e054b7e02b92dea62f025c24e931581c613a4406886b11514c4e38b84d2a61f0efc1f1530b8aee19c2982c50d0a0e1332403c8fd100d15ae2b5856525ef0aa40c452f5911a4c2c38152ed85920c5a13fc28904fe0d1a96fd2cb245e493e0a0924ea5a30aac15492f520694b3e30186090b5610a295fc09701c54af60e88608a4a70ee415a929925ba48be95e888ca35f012c03348e990fa23fc307c7e900cd0f2e2d5930e80d340b41e58069245e23a4307902e91d348bc034859b20661d5c80688e9235d48be03481a70b224c549298069245e3fec0d7900d034e408481a80490b2215ac2b286030ba240c4965888d116620e498982a5257d4b261488314a4a701a40d3859123cd48be03481a70b2246ae2eb860280d315ac2b28069235640d49298ffb245e012415592cea4a701a492990210bae16440e38605084a40dc80d87530b4240ca955c44b0a2d494e8d59252a47748d403551aba58e01a2303c7070b1d0b4e02592ca80d315ac2b28607247646ac81a82d31ff6012403487ef116620e40c482ab25ed46ae2b28607247615ac1698ffb009201a43f487ef11fe22cc43e883903120a948d592ed201a132c96b8fd885a748ec2ea92aa859b0b341698346a4774b2491d52ab8b224b7a17cc25f07320be291dd0210c0e164491d8ffb0096181c2b5856500d61fbc4598839030e0844983865f206148ee0a4902100964aaa303d02f0b3a406c1df86070baa48ea303d0210c0e4b262e992d08c0f012c817859b206601ac3f8886b111e4b2c81a86950ad215943f887ef10d622cc447883907d64b4c25a84bb25923fea1e5d02d0c0e) (ReplayFast.packedGroup 6 0x67e0a4819e8233041408c4173828e05ca0b8c14702e105b60a3816c82df051c0b7419d829206721f2c3bf07c9186e3ba861a8f171dbc3c647898ede1e2a248c76f0f110fe61e083f884bb053412e43c5878a1242094c10702511e463b7879091ef0d7489a43e1877e0f821efc3bf07bd01a602c806891a3177c97848a980b24b6a450c38f240d22363b8920a910f01748c6487d877e46d2430c53922a120ee19d833505b1203604987fb10f5045e20b81168313170c0a0809503112006957917109d91fbe0298141257e4a0494444c1882e13023e6c5df23451e1e01b84c08f07176c8d146ff8716450234ac86b107513560d892f68993176499644c38aae47a21fdc5d90c26163a08bc037242645b426040d583621ce49278095a47217da034c14905aa4672002c0051d4e01a40d381bb201a025402592fb204102560028ea700d206cc7fd8149037640340d385e71aea35cc1fd928300ba178c8bd8fd9059a068c1529035084612f439b84c31f5a025401e843123450256144811701aa032c24980952629130e03481a71d4e00140dd900d03663fec1fd805d059a40d439b92831fb212f421181490bc616fc8bd82a51ae635d40d192bf262e203480d886b115223dc96a84e90e0640cc249868b0b6a0a2c3728783206d0fee00290210b820ee4753840f07f612d41f5888711fa1f9c96743fb800a3a9c810806903663fec0a481bb201a069c1fd82c500b24b8c0ce43fb800a3a9c810840f0bce4c8c7ec43f582920b1c2f0819e834705240d181a1057e08aa06ac289022e03521f1c88711fa1f9c03142cd82924512034cea7000a108c03441a580ba468a034cea70dfe3fec02480050dfe3fec2e183f5078206941f18ea700d21a547d684d51fb2130c26482cd000a0fec90944d58d2a3eb475383e3034a0fd437f8ffb00d200142e19295203613542fb859520664a7403387ef116620e495090350e96498a34acea707c606941fa86ff1ff601a400285c3096a4c343f8886b1152234447b92d509d617dc819855d0ace1a547ec84cb206a1bf43c990370762477234acea707c606941fa86ff1ff601a400285c3261a1fc443588d10bee3ca40a085690fd223fc3e68029012e4a447b14069896a001439787370e7a40d4819903709961a547ec80691f5a4a7c931901b005a4ae481785af0f021b7a37fc3f5034a0f8c25a8ea7038a4c82034c695000a00a49868069012e1fa415288ff24ba21f440090310982406c37f8679205d1bfe2da92ff0f02124c937825f017113061db8597254908ee0168066834b3a9c99b900d07ea0f0475380050e860f8c11d81a50986132c26490350b7e4a54166d01b059a0fee46788b30fde4c9a166c03d000a35d46b985f7256e16442ca902f2066129c1f2916f2555069680683f5000a1d0c1f18ea70bce3f649629035034a0fbc02e8ffb03a64b445e08717175106961f18005201a1d0c1fa8ea71fb24b1481a83fb0bbe1304263823b078235d46b984d50dfe16f42e190311ff608b40d287170e4219bc30c8617059a145c81b83ad0f0e1efa37fc005252a48ec80d44d5a6623a9a1fdd00d000a179c0a48ffb03a64b444cb8717131108ee80683f51d4e00143a183e3096a3eb498687f10fde21ac45988a911a223dc41c92d509d640cc2ae83fb0996132402d90350b7e493c8ea85f7256e3fec1528567205e05248ed85e3034a1bfc11d91e9206e1e043e143fb87c612d4753900d000a3eb498687ef116620e41fa8fd9258a4bdc03490351ff60a940a491db00ba08f492f43f59d4e00141f184b520420ee42e0804b26510f8e753800510c2135498088a1206a16fc1fa809f07c6016c98e91c31ff60a940a08049031220ec43588d1238d0f8e1fa8005114240d42df930109aa218475385e7204210bc02592cb097222344f58c71177a22cc18488cf2386484c2fb931f001e406c2c883e320650fd64509035260221847538fad23ae408498e8ffb00924c0475388a1206a3eb48eb902100b60f0400285bf09aa218498692950fe2406c43588d10bee4adc2c88595205e40cc1fd83f50b0215fc81b87810eaa190c1e886dca63b071494151d780964b2c91a930c91434c0426a88611d4e0b244508fad2386010c02d805920423fec8eb93269143218498082c909aa3a9c00288a12042177c02d928723c240cc7fd85950b8601242fb83f326192286014800500964a5c986859523ae40cc4508ffaa6033f64430931d1ff61354753804726024c9a995d14b07354c8e217929aa60300142e187f10fde21ac45988d1107217dc9508595206a4c04819531d90c200142f381c5263a408421784bb177913564308ea7000a1cbc39b873d206a40cc81b869526463f64164928724ba177c81884d520414c8e0028737206a1cf481988a11ff601243979301261a019c7d6802d24c6406a980c00511423fec2e187f10fde21ac459888f10724a3c15292870bbe408493bc3b9260122862f082c7250d218675380050bce40343a188a1078249dc7fd81d30b860124430932b206a177c991532b9d4e01249278833a65620ca991c005252a406c9919331919e4c9645987ef00d54c8e493923aa52b00b494a921290c33a9c93b8ffb009200142e188a1201a1d0c7d6930d0fde22cc41c924f206a177c43046ff829208b430981a50cde0a943c986fea58b))) (q (q (ReplayFast.packedGroup 6 0x10ec220810f013221a423084f8898321b41d041cf9fa6073c88081a520fa3c04211845900521fa48be84c121aa4cf488783b1039e44040d2907d1f3a3c04022842308b200a43f4917d0982435416f88cf0b8606cc2fb872f0e7a442c2da934b266e40fa9a5c5c30fce44c499a82a50fd246c48d6d1ad02b54cf62c885990b2a40fc99b910aa653124c95cc5b92651073e0d2907d1e02073c81f81ab00523e74022806103a24b3c3f4917d1f3a4cf47808029257216442d5934aa573441c2e8922d0c0a1d5c212910b255e43520e7d1070b5a073c95c534ba4fe43529a4c82902b54d1e01d9320a5734ae491653459e0200b4249841907994d0e9a09315221d4d06212845f21d54b3601d85b7052e05c2955c5b9007e0f92722c1ef068d06960d29107045a17749859107045a17740d381a1001e067c7808e451c824b3488081bb037242ec81f82c3057e4aaa966c1a71e02441c7228e41245a4ae485d81b5207e05bc0b88209040a09441a3838f0ce5069688381a5220247640e3805d00b243ac9668ff087574c2c88341a5a20e17747ce8f0107564d041fe840f034a43aa9a0cf0126723d2299fc02b00cd0eae883822d0bba3e741d5903f0382068402e933da1d60fde22f90f88757441c2ee8599075642ec99e90eb00ba0fdc883822d1e0217742cc802b0fd246c40ad825f075642ec97e910b267a43ac443805d0fda469c88391930ce219cc25a85870aee22843a184e909261b8c3d786e4a67b0b7c4678f01081e1d0c93c533b8b0e15dc37143ab8fd246c4780802b116607c4883822d0bba391472081c5033e0b0c15f8671049218641d58346a673009c0228064a66f00fc996c1cb051e05c2994c03f261d4c9e01e9144a37746ec86a53238b560f82990c1cf0b5a4c7e1468170a62f01748dd52fd84de4bf298ac5a90ea61802980c05b10614bfe2d29222a5fb168c0ad52fb8b4a40da97bc65f030d186e21a861aa5e3175430252e384a20b6a452c8a505f54b761548ba8a5b717542129292a5a31724024821b00ca4b1691f8186a20f4b1488352cf9e02107c87c52c59f3a118c87c52bf887e43e21f0c42507c14ae63ac910ea55b178c0d052ab82e205bc14392a7840a0d1a952c7c9253f1fcc03f529b887e298a94cc05305524cd294bc5b702e14a5601c840102b646dc93c529184a20e2c16d528b89f61342944c57523454a062d6816ea4ff12741e65277914a0bfa939c5b902e1498e2dc816e8fab1f54445525f82b640fa92ec037076e025c7fd92c6a4b7170c0d9818688b301240d9930c88a7114c27f845889931e7426451e1806e47827eec4bb1fb9496602a9276a4a71af42c7523b823604ea451c73b1145485e34692af0e06227c440521584a20a62907c4a70535482e12c8d74a40f07ac2c75029894e0f927ebd0291fad475621c91d4a40b046c900c55d027547e68b0922ca3ef17448fac5a70c05478e21e9216a3c312741e451dd8ba61d2430151d7871e0d1a8e3d2cb0972471a8b1d1630e59475624983e4a38f222c8d384eaa387176c8c944d580a613528dac29109514686433880ea33b1364533518d855a12f455d517b8b2e1d0c0c440a9818202a28b8c5950e7e17da817c033205d45be2d083cc9fbb12e47ee51698956455e2868450a05312ec25e9028a2a301b43e75145894e44ca8a1c55b0251450621b8070a26f35bc6b88516a26b0e2c8ab5037887e488a81ac4df15ad40ce8918120a06348bc794502f887e485a264d1630991408622f901b88ba3d9a806c22d0bba06827fdc80300193f663a6869e9f5b1074202902287f3178c1fc4911810a1f3a482c52123e923fe2f0925a834707140d148fd80924a2a47dc40f252d23ce3b491f881ab170c06a48638092218a478c40d253523860a491a091bb102c98f48d580924ab22b5c0530ad5231e1df92a6918b015c92948bd87724a6245dc05725f91b9e1cc86e6916704fc8f148b18ed24802457c76f241d044e0808112823f040c08f41238206048a3bfc7690efd055e09f815682bb04fc0ae4155827e05520adc13f02b5045608081148223040408843c9876e0f221e7c3b7079d22b61729136824b040c0924121820604820c5c141031506160a0818487d70ee41f541878282061a3cac76b0f291e6e3b5879a8f2f1dac3cb48ab8ed2450a43cc76922d11dee3b4877a8efb1da43be47998ed61e623c3c4170f0d209643c8824903321e440c4865917a2192435c8bd11751f6e43587da8fe321ac3f847fd91661ff23ebc8b30fad1fe645987f891272374449483d91ba20f204ec8fb0139215647d88548d2724143494841920a21023e9c9050fa52246482889090cf244443348579222215a44fc8d511e5078647881e08feb23fc3fa47c991fa1f22349c8e10d2515ce4638572913b23142b944f9916213e2433c8ab09f1219645784f8908322b427c4483913e120a3fec89d09050c9e43383268fa7219419341e19082078204ec7fd013900363e9800c8fa31f4400647c98f9200323ebc7d700191f6e3ed800c9ec7161c3224f2980ae4b72169c40d05a53a9e0a392729aeb1dcc92c41598b3e05626b9c55524fd1e3e3b7878e93d7153c9024997836e48524c4c77123ed1eae02c91e081530424054469f8ee61a7a0f7c14b03dd1e963b887a48f531dc43d4478d8ee21eaa0d0c1490341) (ReplayFast.packedGroup 6 0x208c427535d82a207f413bc32304ed4d6e0eb89011212212442388db043e07f40d686829c871514721535983ae08029abc36d22fd22c629388b0889310cc22453558f724d4e366878aa5d716bc97550f986ee196c2a690f8a6a3065c936534f8fae22728d2c54923494d361bb8796a37315348dc534b86ae1ac43bd53458a9e0e0c8dc534385e20e729a0c25105394cf63659234a66f141c22a53338b624c3a992c86512154c8641f877aa6330e74970d1390ef94b3e32d90f8a57f12b492fc50d08a948d61b587b90a621e2a48ac9150f2d475621984468d03235c340460b86ae182c3bd481f90b2207a8e2c5dd033d46ee2379112a373196c3cc51a58dde1e5a8b7c5f30d11459624284cea2c71a8414e514582ee0ae2887c43308d1442e055829ea20f197487c510180b6466a87cd1650f3143ae8968468a1ab17648b150d38c5622ac85dd27b03f941f68908122a07f177c94248999132119a7f8c6670f31182e30582789fbf12142544fd38a461aa43bd4e958a9a3a527ced15b0ef53d2643289189e031bec3cb4e9586fa390e37887969c7f4584488c5d10c0923a62eb819e914b214444d484b91262052403c5b702d915a606b86e905b513b62d6816c8983016c8d244a5894a130402b80551d2913062528eb900a63a62252c0470092012c7ef4495809210342e78067246a0faa21dc49d09da469c01b888124fd0fce2d592e087574bf413788a4864f16a42d590d2862b00e497e9173255d0bfe2e7818684d71b8c36e82512665095e992882e8427170c024925b266a09341bc8212842f0de40eb82138fa6212c11141278aaa1ea2087c02d11d24aba070c73d25a90276250916e80f73c040d2907d00f602740d5810f007640fa04ec09d259e3c047ce804501c24354016806505be233c3f39131034a41f40939335054a084c88085970bee1cbc10b83af0625085e04e92cf1e023e7402280e121aa00b403287e9236201ec12f828d24bd084e0d2907d1e023e7402292cf01c2435401680650fce44c40939335054a02743f491b122fa01ec9a3821303a240fc18a85a504be056a093c09d259e3c047ce804501c2435401680650fd246c48be807b034a41f42b285c322024d1c81f815b04be049c10981d10629084e780802d0eae4abc88541278aca3c0407090d5005a4b3c7ce804500ca1fa48d8809d00f6069483e85c322024d1c81f921b03e216ec3f39131054a061410881d104920eac1838602813b4b3c7808f9d008a038486a802d00ca1f9c89887e9236245f41db807b0156069483e81411c7e390c85d812705fe0a9416e82d904ae4cd40c280d7049609442b28213042e0f3424980d1007612547a4903f00da056c135809c85ff10ec1f9807b259e3c047ce804501c2435401680650fd245f4957910b064e0bfc9a2812b019d11062e18743242510ee85d92cf1e023e7402280e121aa00b403287e722621fa48be81a520fa11047f84127a1764b3c7808f9d008a038486a802d00ca1f9c89887e922fa069483e8127054a4cd42b2843a824f12947f8812707e512969678f011f3a011407090d5005a01943f391310fd245f40d2907d088315ac21dd223257e3d221fbc5870dc50fce03d809f259e3c047ce804501c2435401680650fce48840d2907d01e603dc02d84b521d6173c1f542ff864e4b3c7808f9d008a038486a802d00ca1fa48d8807b04be0bfa193c0e121aa01ec2d28597207e44040e692cc813b0c9c04e87ce85ff056c14b903e81c303847a441cf8e56210c100410f80f6069483e8f01035606bc0d9903f21764c8488040e180f600f40d2907d1f3a3c0407091010366170c087914522161654211873d26720fcc2fb410f834a41f478080e12202170c7ce81b307fa4ce43f39131008a4cd416f88cf039e043c85d42a78b024c620e7c1a520fa170c78081b300f600f415487431fe217dc04f85990b2a40fc88582972389043e0d2907d1e023e7402280e12202170c0d993390fce44c499a82a505be233c03d933d075e17dc397873d06260a4488540e181c243ac1fb8f9c81c316ac03d91070ba200f4212930f094603842838831250a016c26840e180f616ac01e8425261e129422a83e080f7069483e8f011f3a01147e98029039e42ec0d780610fd203848be8ff100f615942e785c321d6440402d91bb017700a420c927e80f73e747808045034a41f47e98029039e42ec0d780610fd245f403d90d521f210548f0843f1e9101ee87c8fd3034a41f478080291f3a073c85d81af008a018403d9101017640fc3f491b1220e4bf488585d1268502ee2d591070ba20734302934121f101ee0d2907d039e42ec7808f9d008a3f4c01481af00c21f9c8989335054e061c10b821305be233c3f6885f0fd246c44cb903f0876435401f85b921f2108405d874305fe17dc12f856900f605ca05dcf9d1fa6073c85d81a520fa3c040d78045005201843f39131266a1fa48d88997207e10ec86a82e50b7200fc1538187042e084c8dc87f51c7e390c7a4806d0176043c39584c0817701f48ea80ba887743e40e790bb1e023f4c01481a520fa06bc7ce804500c21fa48be902f1e9103863f3880722621fa40a092990552025c2b781851222038203dcf011fa600a40d2907d039e42ec0d78f9d008a01843f487f5028238fc72181f11e9201b403f807b0f9e)) (q (ReplayFast.packedGroup 6 0x42e02381b91af6343c3c3810b1a3e00a41df84230a2a142c2818511038a44dc2e083e324b1042e1df842302921454084850b0a061444085803d038a008c89b80590b8234f425d92591116469c274842f266513a624984a709d21cf46c14787837235ec0d3850b0a2235ac3c38d1f27c6145428585030a22041c89b842d236a4e8c26788f11a791e1e0dc81a70a2a142c28185110f0e127443d88812442469c6988d87059a0fd402e822d226e37ac2328d069a63108c16987371ade13a498e84bd1a79343e6a98d311a1e3712698cca71a6232e26a9c1a70fee354c0d3800f201a37026a9cd531972328c0d88ca69b83372470b8e011b8206ec7094e179b9a06ec7144e0188c6342c0dd8cfe9b9332d464a84631981070e10585b3038619226b1cd63193e328c0d48ca69b6736a40d58d7e9b3b00140d58d9c9b17362c0d58db29a0b341465a4d7b9b9235ec65c47d98fb248426f5cd0b037233e26d2c5dd045a4c1a6c7cd4f037234f26b3c20b0c89354e6a98da49ac7359c0da81af1ac5359e6c781ab1acd37166e281b91acd343e0dd8d0e9b9337246d081ab1aed37260d981b91ac536966e281b31b1d35ee65181ad193d354e0dd81af1b4134c60db81bb193d343e65c81b51aed33962eb93da9397042408589c71396008a65ec75123cd2eae2d392f08ff7176433847f784164db2069c0d31c2d1fae39d87d487c301f4193c7f70fd5034e0698ce4838b0424085814900ba008a0c2d23d2435034e0698d0e81e706ac03240d3997a0f840c28dc901e6009c0848105083e07140d381c1038e4ce46bd8e250fd216648be91b102b64bec97e899704be37ac71d8d31007a129c06941c5845a4ab422f8e00830b03cc01381c5030a03cc71b867d1c4a0c9c2b7c8a90bae142c288805d27c10c9e2328e00834b0164162819c830b0714022841f0bba08b43d592ad07ea354c70093b5034903ce013804500da145428184551b4a05040798d53030a069c0d793ed035637246bd93470b5a34c404b83270f9e1fa43fd83e188c638da193c3b71c8237aa0c2c41f267248fc03680451b4a118c71b80f31aa6050401385150a06115419b833d26721fa43f382df22fa46c404988cf08be38042ed8e47266a4a3c2b785cd1c4a1f3c03d8097030a34c46e482d7064e35ec0e683f3175610fc6f543278a2a140c22a92fb25fa37ac193803d07c1391e10880270a2a140c22a82a50552060415a8dc900f60614712902f1bd639046bd85990bee391c39792b29c83140c28881cb007e16e49558565a65a05c414684ac830b176c0e8875107e6180c6f58591206d03ce6d28027008a061420f93390fd21f9c8be845f1c0215948989335054a03ca2b2c5650b8617347128e4111a2109481b8dea81e70424083845f1c02016c07941859b4a069c0d793ed035637246bd85ad03091fee2e8860507fa018a0c2c4631c6e48b43ac8e46812705043fd9131030e0614049856f01b21f229f7c55102454fb66d281b31c494fae295835d0ef94fa6892839e9a0b3414231845f1c094ab602e92aca7cf07f44238872a63314ac98c53e58a1614449f1c05d0bc64c749f0d193059a1342683cd7f037238a2682c5150a16140c2888d071a22117468253df803600742e893ca9ff73fec05c53dd8bb64c1a9e8c6130bba0cdc19e85a727a247dc920870b05b54f6e2d38604a5b3184c96c53d98f5e1e2a9ebc82902a94f566f793d31b9a02749cf8e4aa7a735fc6e693471a654f460a481c927954f3e082810702754f361368aa2a797169c19e85110c2647dc2c787570ea21a7a9e4d1fd074920ae415807e8af70cbc19e84ed0af600ec14e41c3865e0cf42eb81c30c0613b42bd88830d9a00ec182829ca78f00ac0138cd4852f00ec14b5237809648dc16953c58e9a33329e1c7e900c14f0625a80f4a05b176481653bf8f5219b29dec03d0dc10b2616480f2a777012c1f553b98c2649028dac109020a140c28880cd236a032a9dbc5bf0e6e17da9dac3e311794ece02593b1836a019a9d7c1af00cd4eb61f182d2974b0aac5d253ab8972125212bc25702b14ea69139222a74f362c3a98d82a74b32b401f8c9ea7470b14946457b8212042c0b781470af6008a9d0c375073d22be29a8367115d1f5625c87d525954e7e147816ca72301e408a484b88da147403c811510964e429cec5590e2e03bc268539b873e216642c8870a7331dd430b8516a72f039c0768022a72b15143b581010a4221029c9c48509550a5e14b9382a7231474224538f8d8a1b5c2c7538d8b0215d43714e4386fa390a8bcd1790abd4e2e99381188407143428384d083ff080c18e81fe870f0e1c1ca87c4a7134334779840321b94e1e20a84131dfd43468678ee3084243429c2c36d0f154d5e29e9356a0733aac81c81b31ffd4e0e2db8172a7030e4c9bfc70f26fb155c3d4535d88de43e2483c5550f6a0e4c3c648558d560d6c3158779120e242442a884726b94dee40b8796a257199c895879aa6f3053c0fe53778bc2067a9bac51f10f14dce1b0917e8447075c0488222a6e319749b7c3830aa21e6213dc35302a20bd413d536d8b6605ba9b5c52b0c564d6c3be48a58446229423451638156458a1fbc5af07ee191a9b4c5270ef9073e0eb81cea6cf1cac42181fca6cb1b3414d5363909e088a9b0c5b302d94d7e38887a8909f) (q (ReplayFast.packedGroup 6 0x142c19b810b0c2617448fb811d1ac61d649df411d8ba2184c2d3832f067a051c3fb820b007600540b6864527964e3c14e410b81fa03642d381a71b5236cc72781ab035e1fdc10580ff1b9a4f4c012816d1bde4e7c12f84191c964f5434687330fb103f606c81a70a2a140c67280fd059a042c08e805d084a15bc6e681b51afe11440e1410b834e0b3407e85a70bae180c06c86e9197a1d2408587f70416003c2bd411d81fa069c1668e0519ca1454281850b0a2234441fe80d9023a4f1c0e242cd8bae4034116801d00b24f440cf41c5808a4eb4727411d8b4e175c3018ce507fa145428585030a221fdc105803b01fe003c0b691d911060c146888e051c9e34cc6f78dcd008a12743f540fd834e03f43fb80ff001e487c0e140fd8b4e069c2eb860301b203f465e811d00ba476c38b9192823b145428585030a220f2a07ec0fd0b4e069c2eb860319ca145428585030a22047467c82cd1b0e171439783fd0bae0f0402e8425232607146b584b5004a485c9d3411d8a1603f42d381a70bae180c3978ce507fa03642888107036a00ac08e83c100ba10948c981c5096a13449d18dd71b6e171490b8dd30ea6377208ec1a701b206d42d385d70c0604743ac8e0f0b4e069c2eb860301b206d408e875908ca346207ec1a70bae03642d382a523b6220c0cf800f045a1fdc07e810b07c6345c2328e0a87c7169c06c85d7034e0a940cf822d1106003c3fb80fd0216142c28891db0a2a140c65e83cb823a06d467c82cd88ca44da08eccff08ca36ea085c1a71afe393c0da8cbd1b9903f60d382a523b6175c0cf822d1106003c3fb804319ca0ff406c85a701fa35fc70282d300560f8a07ec5d7034e0a94441805923b6180c07e82ad0216119467f87591a31042e6dd87591c1d03f667a84651a9503662d381a701b2175c301811d0b4e069c06c85d70c061cbc67283fd0a16144407e8c9b00b201a48ec88831992330415285c5021612d426683c1084a07146568025242e33143a98ccc821732542eb9193196212e48ec8cc10b8a1cbc65880512596222c44f8ccd0e061d4c3468cc481fb069c06c85d7192a03f48ed819f196208b42328cc081fb069c06b85a701b2175c3018337067a4f1416d40d98b4e069c19b8503067a144465180fd1936036464c810b194e358c16b81a905521fdc07f93a50956127455c410b9936326404b8ca300a605042f381a7020a142c19b833d0a22041c1718cbd09a20b8466482b5097a2ca407189c916d220241d78c39069e0dd41cd8873107a06fc64a8c91006a454206cc0fd1936328c2d381a70a160cdc19e85110592358c65e84d105c233242e682b5097a03644e593df19821eb432d8c4881b3069c2d38cbd1992009401e8cad01b20b3462392c924a103f665181a701fa042c6b182c980761fda085c5a7034e04242858511020e32f49a38cc9193e173416482a5021632b48da80d90072003c07a84b5099a175430182cd8e5e1d5c90b8cc482170a940d385a7197a33242e69347193e0424082803d021603340658cc524a2124c12f85a30d1a1ae447188ed060a1c0c1e584b919610b262858511020e466c07b805b099903f62d381a7065e140c19e8511193203f407f8d63193e32f4664810b0542494466284ad093e09cc618811d8eb23332085c1a70eae4b6c8fb8d0481ff00fc3fb40fd9932169c0d385030a2212ac65680d901fe042c6b187f7001e47746538ca302120cdc19e810705b2332407e82ab0b9a12d4451410b8b4e069c3ab86030b021b743c08ccc81ff036464c849d006e0edc65181410b4e069c66285a1255e21ec44088e701c232f466485cd24a21a3490886b3118209cc3bb860d1ace327a070c1a7065e0cf46b1829d041613b206cc1a707fa0ffc5d58cb08177034c0d38109020e343c085814f0b661fdc105803b273e003c012803f02da097c06c80bb274a32e464c8cc50b2e105c93f873d1102200c47392c72422326c34682c9199102ee07080ff1b4234b47168de70092168420c92e5017503fe08481070366108c6908dad1a823654974873d1102469c9e092d481c303846968e2d1bce168407f40e18366108c6908dad01c2365206cc0d3021616cc0d3820b02da097c687939f0fee00fc01d84af004a003c0a7850b066e144427482cd201a1eb42688787023a03646858cf31a2a340421180e181c24ba208ecd4f1a8e34746ae89ff1ab1036606c84bd1c6237d469b859701ff02ec070d183258d036607f8105020e03640a18145134625c44bf8a1106b204743b5936681b3036469b80e119dd036602284af020e32d46968d351a4e334421185bf0e6e4ba424d9217076e01b44428b8301b21f6a65ac0e119c233ac66d89ff88461cdc974868d0fb10386022806d24ba379c6f9842301c2479403147878a1614442688025274a32646488c9b192a33241db92c7093a025c036804d097a1ffc4ff87c88217069c6bd810b192a1e1c8068cc108c632d23c3cd7b021601746588c9508be32d2085c1a71a1e35ec2748d8f02161e1c02e8dfd1bd611946d28d068f0f069c6878d7b09d2363c0858d770056011c2858511059a38c426887870fce018c1fe840d07f237f23c3d22105a6463c6fe44e98212142c288810700b201a41629283099a03f2085c1b91af6343c0d3810b001e403468384e927ca35ba274c45d0009) (ReplayFast.packedGroup 6 0x4b3a2b4c5510706448c88f8568a6170e3c9af52ff853216dc14e52fb871a0b62978c05b01f135061288d40a5d3075c92d52db85360d1c0a781d503f94b3e06391288eff149c314877ea5930a6c2d98dc8a257153489552c79c260802959c5b322cd4a9e1bb83a0a52b06040bf934e9c970e04725528f8ab204a2941c71105b549fe89c88f6a4db10f467952638ab203bc094525d8bbe1c9292dc65f1b592e3e1bf8381171d494675a8e9f036e3af2908c5d1242147b624f87449bdf053c8f643c38ede268c446855b0bb20f0a2c4cdef1599160e2c185890cd947668ec8abca49b0d8c36b863d0f11492e1ae913c8fa3122c38486c11b9907860f087d0a47b01a46bb5237911a35dc3a787c69c830e0c2a88e4126dd48be2008ee4a43f094416b503786ba40da90cd22d0c0648462e987ac9e033c0476352079cde39cc0db8e7aa3ef378471a81bb199d47b60558298a3cf174c39251e5878a145a8eec54b070630e406f8e4085070a0c1a351d985de2bfa8dbd0571d8e06d480351b584a246a638882d8a32347149bb87a69b6f0e4c6db518f8e22268a8c1cd47121945ee24d9092a2c715246805151872244fa8a1c71701de0b6a89dd11f1c9534c629b8d30a20f149c221877ca1a74ddc443819d00b2134a780ceb3035a3bfa37fc25102d21bfc3b98f00a06f44f447b8da18156368281ac533257d40be55e82eb14d123862ad839511c140a61a8877a9ff71c843d64def9bde2bfa7f8c34f069a2c7a780c2510dfe0e2c3ba8d1e9a3b0d8c68e82989d4f19ac8f44db78cd619a46db40fb8f5e1c4407d878a9c9f1b440b1829e87870f0c8f84e4b8a9a3fc2723c3ef09a5390689081208ad332642b481209b7705346dd4e3b89f64cda71bc77503ce0d1a0b4c36302d21b4414d4e318c56075c0fe4e178a560d7470b81129c5b17f436887609c53030c08c4e258496053c14c4e17a2be23da709c8471029068602c81a09c1702f406180229c0b2bfc1768abc9c03452c1d04df5a24a0e826f9d125024537be17b8a689bd70dcc1ba8b609bcf15d498548e191c201640944d9983aa0d1a1a0c33b065a0d046cc4dd795ee037c5274dd386760cb414d4dcd84aa1a7a3ecc7d90139372614d829d1b8b00ec0b74bf18c562fc26e0c2550d8247ba261c70f098536ee12980229b6f0d8c89f915504aa163a6d9c53307a234ce69984a89b5b27ac1bf93629b5314ec08c4da18d420a826b3c71f1acd367621a843703dd36668aa9207068d3656125833b057205d41194b6b86ea0dc45b54c0186e60dc46004d8f84aa0d1a08fc0df023d362e1a3915503ce163a6c3c36304fa4a9a6c1c01f01f1352e6a586849aff268c3fd888c9aef156c1ca87ac9adf19ac2c74d6b84fa083a6b3c71b0b1d35760f3861a9ab30dc441f4d5386ea048a6a7c6690c35352e327888c9a8f1f941d04d41871a0d1a69ec391046534de06f8d358a960482699c50d089d34c606381189a5b18a49b44d278c9e087a690c3d1095d347e2c7871503320b6268ec33b041d1c5638587150b1d345e1c091069a2b0d748694d118ed647b23c3c4010f0d14462e7851090970d644254d0f80924eba685c40d2765341e20692369a0b169494a456f882e15ba594c5b5165134061c08ff0879716541e5485585ea2152220c1b108811166211845899ff00c497d4cf9806e49fa3fec4e520691db61de87fc89070ef424146938eda1a4a3e5c1430f9507860a181e099eb0d646514c998aa2326261cc37d187125fe1b3897e91db0d744764cf380724bfa672c1c719c90bfe02b82fe99df148c9a543f38baa0fca675c41925d1027601b809c917b015445e4ce186a244ea66dc83f2431334639b924a8af716d42bd4cc9807e498a662c53d27090fe602e83f8998300fc7534cb58ede04141b687910c7618d428b848b0b1d0fee1c4898907f61ea2658d34523520e92656c51d194f11e42af427784ee07ea651c5292721327e294839f22964e4264dc54508ea4b3a062c0c5023132661c18796992b0d7429588111206044c8b188f6992306349364c398a923c02618c555071e1ea25c1c52f0ac52da61a6839a96530f7c29d938a94230bac1d149ff80da00bc7fd49cba3521e5a4e4c377220d268e2ad83950f5125fe366878892e30d447e948ed8a560452471c03d24e24cca404c6410f1d181e3868606889b0e548a1444b8896113428b48038b5e4ee23c3c02d0b2e170403388fb0fd21f9c8be9221079a136c9dd47318056166447d45c58092496a2bdc03d205115be0d8917a8a234964917929889d3184c1f1c5db0cd90f2e2df87310bed0cde32886fc812b02540c3432f85520622166c6cb0f15070e2d280390385071601c85a52435007600e924c8387488c8b9921a82db142c19b87b10f19047641488b2821746dc45940d9a3221df2069c7f5262102ee06980d9017503f63c080e187621efa06cc11d02da175406c80fd01c2042c6ce81c3035611746cc41c38a2a142c281851108ba44da0b6c0d901fa03846b185a7034e180c3ac8d8a81c30cdc08e810b0c9e03f42d381a706821fdc105803b01fe05b40e180e1038a180c1858233049107162d381c48387169c10580ff038607162bf921f0c8d070e2d3820b02da03fc30186cd243e192208ec0fd0b4e069c2e98cbd0c06358c3a487f700760382085c0fd034e))))) (q (q (q (ReplayFast.packedGroup 6 0x2eec26c8bbc97a3138426e8bd0a9730d3c8ff54b78a1a13fc25654b586b2044aa59c3670f21520ea4189189397272c2af54b18a8a4d32a57c33306520a6aa56c54506ee47fa8fed1fd074552ae12a8d748147028c06654a98a7a1e42a53c42b077e0f4c2c74d3186ee34425f3c35d17cd12261b28d308153122405446c784aa1b1a6a0c1071a814a9e1a892a6a94b035c26954a388320c52a50c5a90b5a0a6aa4fc5ab261d317e28f851b18bd245648a82bca93b4494988549b869e0d34590549995921364565549786ee460aa4acaf309b22bea59cc5210a3a146c59c4c9f86b2327aa49c367271e1e428f2c253067e09548f240a984a602a2a48c37507412d561fa8b55062d1b1e3638d749b170d8c6c54b418a3e148428d8b4096db0ca43d64b49869e0d445a184df16912d9e4088cf496ab0e3c3d64b4d96ce2db45aa82ed1699523e1c7871b286d52362228be8a9170d3c1a683511645206e40d81209be70dd46f954899ace1eb2a43c4e3145d4946a4384df09c62bb28ebc77104a2475a52eca5d14d60bb452f504da09a522ca4481ad03724942a45d04d037606c492854899d4206cc7fa504da91241340d481b524a1413682681ab1d9d52268078ffd035e3aa2a43caf909b22bc25bfc51f0a3a2dfaa42c34d06a226a2a41c86b0abd520689c83a2a8ff16042ba86dca8fb29442718a4aa3070d448c1902892e32844626483f92e20d4441f547b89c62992a3cc54706ea51de2af881b02452db617b82eb16d92dd69f4812296cf2d3c5ba82ef16cd45161bc9144a8eb2b242718ace9b072a0c26f8a7e8d7f1ff457c84dd15b5005e00b8d828d6f1afc35b547399ea452c988425d872a09729acc53526b1099603c862d04c9029608380a502514e2e9c58916a5d733149759356a8e316bc323546f83ae087a9b5c65d06b24daaa36ccc926c2114a9b9c50326e602eaa35c53524061e2a8add15b0ef9375e6eb8abca8d3169c8b354678b6e1b7a052c0a5068d393e1868e4e814b0b3c052539b86e24e6a9ffc5570f19481e90381bb27fd3df67ae8f7d0372481aa32c14d0042006c07a82e0a63b18f43648788900f201c9b0849084bb041c3b8915526390296052869b04b9207e126837b103d518e0808103161d51862d786e4a8bf0da46d4545d8a6e0da4062545b835a3bca9b4c37d26d151662ac92a890d30d4c0f9826f04c221a2a2bc80726c21e2235dc24d0d7551561b082cca8a70e64a03d407155551461a5827899c318ac670544f8b861724341544d86a21df2a25c7090916133234cc5df0d3151260eb83530fa5511e8bb87d304ce07f2a21c62b06b6240ca21944589ea1df2a21c1d706b61da48bb87d304c238c2641cbf1190618b45fc4bf18c522fc2404c36b10110ae6126837127ee216415c544186d61af43c5543fa24a4fda9fdc36b068d44f69fd913ca7370b949cd543d8b66190a35dc3550d764fe22f4c6590bd21a1a1e1c3950ee2041c8aa83c322fd50ee38792a8a8731c443d643c38c6e0f0aa1bc25905b144be1bb912e891f123c34f5435869e446aa19c77304b60d1aa18c5850b1619b2a17c34b283550b61a783a0a6d315249b4542b8d962182a04d13d11ee02aca045429a7f2457c67754278742452c9fc542586ba244c48d9423a7de21da166c5350599500e191824b280550863508788a83f196c32f8c1a8d7702d435d4d999b321caaa0ec5c3266944ee1c0913aa8370ddca0cc2f3073d505e436911f234950560fb872aa827503c3035411881a173c47e540f8a72503aa03d40715994dce30e9372a81f18ec36484909ff70e3c7fd52538a721e3c3c586350c76494aa06c5d50b1d4d663658490a4c71ebc8c74ca3871a498a132d3591c26328a0fdc26503f5502e1c787110f6e1ea2a04c6a12251501e1798afea80b0b9462553ef86ba4fbaa01c2d902ea087aa00c0ad01621f6a434c869121a1de20b8c5ad02e120ee12c86bf1ae90896113883a844308941908220a7ff06d47b253fda7461434904539ba73622b29fdc27311ed4fe61aa8525016a044a9fbc371073d34de1bd8d36a4ff0e7c350927ea7eb4ddc8e287aca7e70df48dc53f184e63ed2939c03f24e54fbe4088903227a09c447b481f81be152c15d881f02414fb60a89018a7cb16a436f481386a21b3e93f839a8d77204c13c46b78d9e163a2b3c6bb0ace1ada9f1c37723714f861a681fc9adf19a46b753df8bba19b2100c34d04014f6600780cca7ab0d9c9648790a7a748340b7401586ce00549c793d1853a00ec14d53cb8aa20e0c09053c786ce1b6429a8790a78b0e0c9f7519587b603248ca53c18a66115c28684b09c0b3814566502fa05e2b329dfc50502514ee60d88ec6a76b117c7c053b387da10ba9d7c1e92281442e350910aa75b236c41053a786a2446a394c5870afe1ca29d2c48527470f448ca535181d64d429cfc5af0c894e46061816b053d44be8978798a717236c341527ba4f61de283ed36f0706154483e416f85324bfc0b753858b6619129b4c6fb0f354d8e12886d10d82347a977c77525dd4d7e242853307a212a29a7c5a70c0615fc322534b81d6039401153478a6644a26c7c7731b1d4cde1b386cd27b146f629991bca65b1b343d78cc4a63b14e43c78635078538a629d83651c514c461a683a09a4f05d46935143871a450a967c6d30a6e) (ReplayFast.packedGroup 6 0x1d443a68ed9083e42b2133c74d0ea2099c35990a084cf099c2b384250e9a1d243a8887f261e174c9918881094614cc6ee8de111a6112c263928491a7159c2e98455207e20c421a87090039220643f930f0a6644a4942487fa18e00f401f829f1f9640641398aa28d674ed485640f3805603ca133c74d0ea2424c3a490c71db233ac44287f1005a1acc1338fe7008e018a133c74d0ea2424c3a490c71db233ac44287f10d66159c13391eb0851099e2e988d121421814025802d034e019210bc35304ce117410b46b58b9e4922359c7510e9a4042319d0cf07fe438a2b8c6b90ada4a622b3c57102a617fc2d585a70b5a17f42c887510e921d3439786330d661ad47868eb31db200e424d826f0ace4bf235ac74d0e921d442c885fd0b5a16ac2ff81530ae2169c3198ee30d67103420c901f21b6424c397802b04de056c1d58827105a0a9489888e70d6a15b486588d123b6417c94c8fe88caf491c0ad46338c663c0c20c90d68c671cbc319840d0832424c86590db203e23440158fe907560a9415491db20bd18ce31586291d663c34771849b038a00e48b9457182a617fc2d585ad0bfa1d442e9874d0ae22fa420c83ff1ffe3acc38b81a9236e3bc402e88828ae349dc0a943cf807205720a9c3cf0bfe169c2d685fd0e9a195c0a98c5717664d5c4bf8d4f281e2cac6118be3189e054403c862d1e59054e32b85ff0b56169c2fe87490e9a054c5e193591a9e503c5dd8b9513ce2ee20a9c74d0e921d442fe85ad0b4e16ac32b89d305e24064397874d0e921d442c885fd0b5a169c2d5865713a615c417881530b561d443a4874d0e5e431c40090928ae30bc48639093217a40648bd803902a20f3443f888111a6239c35985710c6611e49ec49d393a630b49ac8d4f281e309c5ef8c2513cf18b45cc49d392fe2b7232bc3cf0bfe16ac2d385ad0bfa16443a887490ba61d349d489d30cae279c5d3937b05d6307a4f3c6570e9a174c3a487510bfa16b42d385ab0bfe0f3c9d489d313ce2ea41729093217a4064314862b0385279e32b874d0ba61d243a885fd0b5a169c2d585ff079e4ea44e982f12032279c3ca905693cf476c9bb8f81214208b423290c28f2b06ac76c46578e9a174c3a487510bfa16b42d385ab0bfe0f3c9d489d30dd21c5c3888c370cae2f1417890bd22f618a46368d3318d1195e374874d0e921d442c885fd0b5a169c2d585ff0ba60f3c9d489d30e2e1c4461b835106ee44445de89e713d20bc49a19093218e42f480c886d0d4e18a430f911f19e61e5443d8657118144463a685d30e921d442fe85ad0b4e16ac2ff83cf2752274c37492ba986f30bc95d8c2893a7308c61b87110aee16444e98c5922c2196c822826f2221274e62c89d513a6424c86390bd20321a9c314861f19e621ec46086570cda430a61bcbb3184630dc17390bd22f618a46288d33189d4ea6562825f0b221ba49bd93a9156a1c5c388825115ae2b7c0b4829b06ee152453c83650f2e18ac515891312064faa9d4c2eb14c14dee84990bd203218a43158039275138067009116a5770ddc2a4937b254d45ee8bd90c6a4ef1d443a685ab2021489e408924aa21b1514a41934ca023424c20c8ed8879f1d343a485a70b560f3c808504f83523aea808c24529c22a14a708135146e0d6411f8453153609945744be997d23b8a7ffcfff1d6606a476c4fffa36e3b8c1fc83ff1de113fe28684ff09513b4629684a91d5714142b14b99a9ce44325cbcb971d563b440d48ebe972f2e5c0da81af1ffd2e5e80881ab209d0f3e5cb85a70b5a1d443a68b990e9a0f3c3a485fd0b4e16ac91349cb8a8a272a699c5331a65489e3158245257629e454084dd09c229fca718a7c97e314cc2544be9a03e06d484943cf8b5616b42fe85910ea21d243a69277027218ac31483cf048a2fc21e7c3cf08f609145f443cf800a433c87f93d90072126c91383cea7b3001487f826f215949de5cb85a70b5a1d443a68b999e0641040da90bc9003126c4004b978bfe16ac2d385ad0ea21d243a694e517322e5a7efc01927b12e6695d94e8972f1d343a487510bfa16b42d385ab0bfe5394a7483990e5e49dc31594eb299e1cbc1cc92770c5653ac1228b95172e13742998fdf173153ae1228b9aa2e745cc1e754e994c618a41cc872f24ef443485e904121ae09bc01c927725f9539e24d90d68acf491c2b354e58bfe1d242d3874d29c229b295dc52f2576158aa71c5331fbd53861b0878899b70d2c3158cdaa9bf14b48944d6b86c60cec6b554dd86a218ac9709310a9b71b34a5954138f5e4d644d18635282551563dd9454a9b30e4c3d3461b8c6a186aa6bc63b0daa1e42a0cc34b283143ae04890eaa9ab024492d520786aa044a7bed2071ef94c763f283a2a36b0c148da478780961e1a398c1b90e6103f63aa80fc9a1700ac6854be7869e2f9a6a7c36b2639047e1bd811e891f07ac6a7425b84b6123a109c1b3042532d629e8cb484ef0d4c13b4093809a024a90bc733242d036628f80d8a9a72b142708ac8a9930d3ca645433821250caa68cadf09ba2bf2a67c4e114c14b5e27292d6a99b0d6c3bd54cb86b204525f3c35917cd53269958114a98f15142a385411715531602c85e4a987457c458526b80b249aaa60c397068d206e40d855ea97f178c2c754bd960e139456f54bb837206ac8374bd197a2)) (q (ReplayFast.packedGroup 6 0x9c66b4c9d99ee23ec1058595052e36ba47ec1a711fa348c3a18029094a33da47ec743081e36dc2dd81a70ee2327447d88fd0b26084432f8673094a38e2684c3e70bce10bc95c4cf79b4e164c47d4c9d804e00a46694c439c3611946844c4188be11746894bff89aa160c6528db7034e102c96f8ccb0bb223166618465192d13566db88c51966176c26a8cc2918b160c6db84a500f6366c70180490b2619e470385d917fe383203dcdb70b720efc3ba8513068a142428081470d32176c4628e510cf201ea462cdb70bb6231471c8dab0b2601245ffc42301a9231633c867d1c3122ee2118d0e8e73009c0324583839a371c2528dcb0cfe370a1f1c65b181d0bee3b8858280d7069c19c833f05ae07340358cab1b26371c02485c307c6376c39c88bb1b7223142cb87730ee217dc39784a5121e0bec6e548c5919e0b7c11d48bb9b6e17646e88509028e0efc28087750a260d142dc86991b7e11746e147398836103c6dc8dbf0bbe36da1f1c06b1956364c0248d45039a371c0d392a1107244c416f88c907c6108c1e58dd5052e4c3469243e3839a01ac6e381a71956082c6e58739081e0f8c6df47398dd23f441f1c3e305f719e46e84173888a488a035c1cd034e05cc17d806b1b460124973883905be1ce46f4802d00ce20ce20a8e148e7307346d182431982097c288c73b10c501ae0b9806b094a144433c8da68a23129439c82fb034e0124973883905be19e4431825f0a2208ec6f6451184863302035c17305f6069c39c85bf094a01ac6d38d431b56164c41985f71192488445e85109067103c288c3e31b3512963ba876f094901ae024806b249d0f8e3ba877107c50bee0e681a71976329464e873905f6135466185db1966102c46244d58eea1dbc33c8cbf094b082c9c242fb834e4a8489888c90eea1dcc3b881471b6e32bc6348cb30782163c2d98cbf0cf219b46614173839a0cfc19c82d7034e1dcc3b8817305f632ec6528c9d1996170c26a85df226236dc39288c9195e1cbc90942fb87821dd428983450a1214040a382fb1b46350c6d880470bbe1a646db85b71b2e36bc288823a85f70bec2ef8e331abe1354035c83905be108c035423b883608ea17dc04907821dd43b98771028e36dc2c785910b6e0bec41988bb094a1cb245dcd5f1cae1cfc19744a58b8601243b985090ee2143c26887250e5e0cbc2fb8d491ab61294465483385f637a40878e2e8a231fa4252d17d19d50bee2118219883237a20b9c1cd067e0ce416b81a702e636dc7e584a50ee61dc42888219197632946658caf05521c942cb872f0311086628882fb043114463b987711aa2357c6a68d491a661cb439284b50e5e0fac9588c6885f70aa417d88bb09aa37fa17dc7730ee220dc41c82a305be4a8c03384b5005a1cb46fb42198ee61dc46d18d9b1b62365c3928597005a1cbc47d4173839a069c2dd81731b4632946a18d9b081e08643f3922124b10866207806a82e707340d381730bb238cc6658d5f1c1a103c41984d482e712940e6833f06720b5c2f28173055235346ab846519ed05ce284850f099e069c2dd93352262232441b885f0aea07343ba876f0ee21c9c39785110432084411a864502e62ffc65d8cc30cf232fa0b9c5bb034e05cc65d92b7197d05ce2ba85bb11fa05cc17d45118b76069c6ff851122e238443a38e088a23108c65942198ee21c9c0d385bb266a44c4464883905be20dc42f82a3039a08642884bff834e103c17d8ccd04be33020b9c25f004a05ca288cc9d1aa2103c8b88d610e8e356a10cc21907fa144210cc7710e4e1cbc3b78bff0432330c715840f25460bf462092bb188508663b8821b042a086489584bb18912ffe25d8bfe880737e42018cce9fa3364c6a28dbf118a376a7e5cfcb195e10346f14fcb87fe10646594f0d9bc21ce472e4ee38e6e1d0c6ed4ec79d8e101c2098de29d8f37ec2008de49d67177c265872c9d2736fc02b8d929bbb367c02b8dfa8cef176433b4db78eea1dcc0a383bf0b72163a699c5c10b86366a666cdff1bd2100c65d4c6d88f218a406c4c698b2e100493c4c4f8936168435c4c378b8617da612c2710fb12fa6299915709612e6632e8d10972b0dd42a391fe9657024497449e986b618ac06c49e78ee236da4e9c5470a3e51da469c38b2911054e30481530ba61812440c3670a624d5242ec86f10b72044481890511ed18ce17693f68ae300b42ce83cc8ad700d42d1815c898f0d8c89f8e370ce1128e3a686330e9a128c263887f083e4c5c76344c7a0ea4c5c43f44a38e9a21fc3a684a31c42107c66644a38e9a1d2444088d310ba0ff446889e70946069c13385670ba61cbc2b8841f000a051c95c887d092615ac1388fd1250a0efc263457191021d343a488d310ba0ff446889e7077e128c0d382670ace174c3978eb3028e4ae443e84930ad609c47499285098f1c2426389d30b1d15ae15482fb10b615c4898856a91a743fc20f8f0c90bb099c3a683fd11a2279c15484a3034e159c397826f0b46234c987849305f615c642e885b11ca44c42b849e79fde107c74e49d3886a49c2469c025075522063a68e23083e333a43fc87f081a107c871487f9df2101477846b3a36e06bc0d48eb2884b10948718411219518ce3198ee308223be2319c41f0832433a251c5d30ace0ff4302442587ce1014319426784ce) (q (ReplayFast.packedGroup 6 0x100403587750ee61dbc3b8814717fe00dc67b859d178e16b4250843d17722f344c9898f179e488c2c7887b0b7617e42e885d3179619ec30f8e510dd62302250cbc70b5a33dc2ce8bff006e20cc200806b028e12845dd8493079a22143f891af196d2eee3b9876f0dba1b9439787490eae097c70f8dc3093a0022250c0ab0eea1dcc280876f0a1e12c470e8bbb0942334c3148bd2978f33dc5ff80ab106601ac280876f0a1e31a42db84b11a4619fc70e84a117a618a45e34d239c2a38bc21e84a1178d31a667b859d17fe00dc41983b9080201ac3ba87730ede1dc40a38c691c2a10f45e68993131e2f3c911861f0b1e21ec33d85bb226238ac46092410bb2368c71986f71e5131a667b867f0b8233dc2ce88330772100403587750ee61dbc3b8814719be19e422281731c362f344c9898f179e21ec8be861f0b1e232c46085d918d21bac70f4d1382e6337a67bc8330eea1dbc67b943d1c3133de4198cf719ce34263ba876f287933de035929a989b0ed43df4bff80d614042878bff259a12a40358bff007620cc1f38401189a337c67b842b177211143fb8e1899ef01ac9668e1d08021dd43b9876f028e16b467b8e19088a334c5dd4cf78b5a335e3ba876f0c85334e5e68993178e163c35485f917952eee24d8bba82e700cc0b94c4d97fe313421e843f007601ac3fb8ce6993b0f9c2154c4d80d620cc5314bff90660f9c200806b1a562ffc2148bb897ff10fc6694009897200243f54be184e22a9a005c4b900161f525d8c7730ee21784163872491fb2f0c5dd86b1174d23ee16c81af243923563ba877127bd231601d931e917706bc97348338a261404228440188021cd639a8cb3083e37ea39ac40d080a32da2b8ccbb1bfe102470a44a5a46632dc2078dfa8803129420082f907fa15c46f4864b90fa160e03585130a0203fc22a4571880210846f28db70bb615c470d456d8cf215b22b8c67900d615b607f8e1889970aac5d844a5880232bc6db85db19860be465d867d196d10062008413083632da24ac1410d1a0ad42b986950315100617c883319750be60a385ad04750a5e3468c2483831dd43b983c1297d01ae0e0806a84831dcc3b885e105aa1cb20e5c7730ee21784391406b839601aa0b2c7730ee249720b0c41d196d035639e921280d701ac2c180d5080207346d181610e5e059471982f9007e125414b82411a5d12560d38e3325ce20e416f85130a02082c6718027092a115443e449587fa343a17cc1651bd200b40d38e3325ce20e416f80490832019a14bc2970ec1090646a88631c5e097c9c14165848237a46db85d91c5614240b281470a021dd42898345077e1a6417c8dfe848305941e3802d0996125468787e922fa1294713859d048112963ba876f0416192c14b843923c234ba24ac3c7099612542528e2689970ff44688ccc892b38bc2d08241805a338c2229223110a1fc468741658092069c3b987710aea16cc2db81650b72058c7138e2f1bd200b42658dff199a173c1209335054a1cb425a8494899710c44684241906a45f404e85711a5e124c9324161839a100406a858300d6069c3ba87730ee2051c2b68db71bd20edc12083c10b1e16442d985b702c2389c717873509961c8a39acda302820ce43b7833f05b238cc2e682ab25ce1cd43468695189a2f8431185728483073406a856d1b6e368c0d38dff199a090441bc7730ee21c8c39284b5054a11022b6c0d5039a09042ef85d91bfe38ac17cc4651a19090606a81cd1b4610042c181a706720cfc16c8e3305564b9c41b885f034e1dcc3b78771094a389c12087351c6a38bc3df82f928cd09063b78771189a18ac5f08e3504821efa26ac6ef1cb9110681886b4880303540e68cba84771dd43b983c1281903562c1806b09aa08ec6528caf01aa013c64b40d581aa32cc2e181a70ee61dc422088c92262493c99a8ccb054a3aca06ac1a70882165c200805701aa332c2e18771119244c49108187266a0fac10882a5096a4ad4462423b89aa160c0d38cd7047615b4016859711f515b620785c11b2e15b46fb88bb081e012c2e08771119244c49108187266a0fac10882a5096a4ad46f884651a0515b6973923911f908ee66b84d50b0601ac0d381470476365c024856d25ce44c446488fd0842379247ec5c311774adc47e456d9bc61dcc3b88df717fe132c2ef88d10b221cb41fe82a5031108ee66b858300d6069c2cb841b193a33dc11d917d119617dc61b8d3323d636c211dc1a700d6160c66b8c9d19ee106c2cb9309092608ec16f88cf0bee30dc2b68daf1a123094691423b834e160c66b8c9d083622ec11d8daf013a348a45dc597005a106c9848493034e01ac2c18cd7193a33dc45d8d09813e00ec3ba8513068a142428081471b3636c41e0869902c6034267bc41b0b2e16fc2fb88cb119245f489892e719d636ba64ec41b0b2e069c64e85bf266217da64ec5b70836165c3ba85130ee60d142848501028e33dc1e0858f0d3216ec2fb88cf05be327267bc41b0b2e00b46cd8c37119e0b7c45d4cd78e86160a64ecdb10477012411d4bff8eea144c1a285090a0237dc6f183c10d3123f62528dec89ab160c3a1858309aa2ffc47e81a7193a335c2c98595094a38f266bc02711f523f647e84a71a11327664e859519d932760d3858309aa2ffc47e8c9d081e4cc461b4c9d993a) (ReplayFast.packedGroup 6 0x1dd43b987710bc2007439285670e5e1cc471a4043877e010c00d8de10eea144c1a285090a0236d48638e5d0cee384402d81650d3235842b387650b6a0aa471a856f1bf119de8638e5d1b6a378401b8d8d199e06d43ba877121ae20e417f82111a36086c33b8e54a1af378401b8d8d199e433e16f8d0aa18f378401b8d8d199e06d40158db500864be4927406185be018285ec7730ee2479a487c5d90ee61dc4487872d096a0fac20584a31c6941d62e9883699e30ce419f86e905b2487220ac3bf006e36343ba8773199e06e40d58e351b6a05242eb8ce50b1e16ac6fc8e23082a115e6fc8e49006e36341a1851306621404678820f08ae07e4a46505f86760cb414c503f8c12174c2b3860483ff05440ff4ecf9d963b3c2038ecca063297c53582f314b5407e532919d14d14046a4c8acca01b0bc41d14fff9c9644844f54fef85ee0e8a7f4c34b26853f461a786329d8f147ca4b4eb38f8a2022728c46521f538e622f90ec9c3f447c8dc4e198aaa1e926fbc34f118d37c63dd88089bdb14842af4915849a24526d6c3851b59377618091cc9ba315146804b9987022e624c4c7b3131136de3dd897e9b5b0c049714da79e0206ac0dc907a8f4f0e243d34d5f9df206ac83a4d5b806e35b424d8d849aaf14f43658d029a9b456c9b74d4986ea4c426a2d38721a1350e1b39352999b3b1c666426586b20992425c62d109534ce1a88d2c9a570b941a5943f1a6d348e290834f172933de28f8cf69a2b103c76e4d138f5e2022684c8931171340e068811899ef0d445ca4ce996ce22da673c39526fd337e0d5800499bb45241cd487785e61aac1a888790c16243418f887699af075c669c0911b5911262378448993b075c68a4c93a2724e825e7c377179d31a61b6811893fb0d7c4fe4bff8a724cda5e9c251071e4a0a5e5c6a917952f3e1a5941728352f36177817720a92f2e1a89320978f14d42554bbba296044a4fec25106020a720afc30d02be0a7a47dc38f2369206e40d846508ba3dc240dd07108be3dd239fc5310aaa1ec42b146538aa6133a1ffc54706f6206a1e0c65322390efe47d873f07820efc1ff49e3883648ba1ffc3ff1db6101476e43ff88220ffc772473f88321cfa442c8852495264ea618cf4931f050c0a287d2928b02ac92548fb928a0f041df8428918f0ddc1cf4885a2be4faa43dc6a10156385a39fc3c1077e107c20690c88caf06a418a45978842165c01692230e0a11122b6c5750afe191a250c5a30072195c6274445808a108403243cd808e0f32200c04b030b00ac0c243cd80564ec21d5c35b0c56147c3be42f98e7e0eaa03dc039079901ae2ef88c6806f00dc0358493088901ae03d84a11b8600dc6db840100d6385417c85d30bae15b2035c07b0942370c01b8db7080201ac70d85db0bba17642b6cdfb1bba1fac70f406b80f601ac2b6803690671c4c26647f189261f52375cde10e8638d2325c5090a1e13346528ccb19660aac25c8c3c8b3b0d7498c4583860a473a2b2ce0709723942288c68d2596495c35c407b894201ea21fc10d027501ee288843f006e16e4035814701fe380c65f8dcb05f2070403d8e268a2310fc01b8db700d60f9c32580ff0a22117471c45118ba210ba250c0370b061284955443f887e00dc6db851105f21744659845d1985144601b864b085e00dc2c192ab00d610fc93985b9077e1dd428983450a1214040a381c10d3232942508c93197632ac8e784431dc606c45e5443f80d600dc939825f1b6e192c2c192ab094219ec288842f0bb610fa288c5d10ba6175c7288dd10a2236aa250c0370b7200fc03585010a1e1592222c583255510fe33f867b1c55018e72a845d1c2100de01b82f900c6051c21f844507821dd43b987710bb645842c744459a1a118c715443f887e19fc031443f80c611142508ded087e339a222c03705f210c401b82f9088a20cc200806b1772342471381b3233e369a01bc833006e16746848e028b3b00dc6f1859d1bfe018c222842b1066100403587750ee210f45dc81b31b364f7c2dbc6791c0d167601b8de300c620cc20087750ee6051c2d684a11c0610f433d8e070ba2163c21489e2888b111401b82f91965111641984451a1232fa222c0630cfe32ea17dc7590c0505ce6df8339067e174c2eb8e0d11f6366a06ad2af22da0352031c83300c6342470c4063806e37ec17c8e1500d6018c6cf805d0cf2403470d4063806e37ec17c8e1500c6387439e8de505f238542cb840102e6232c8be8d1282e70bec61b4063806e37ec17c8e1507821dd43b981470b6e163c2ed8444806f20cc684806302e6385470c8037088b19e470d403780c605cc70a80370eea1dc49ef8d9f05f706cc65b4173906616b466b85ad00c60bec1f384010eea1dcc0a38e19088a163c2e985d71c3e377466f859d02e621ec91092ca888b018c70c86eb1c360bec419877119be111432d89fc8dd71dd42e887710cd9018e3ba877100c61bac2e8866c8dd71bac22f8d0c8dd7018c46a88331a1200dc33f8da7036632fa250c8331a11018e22e82fb1066342471c859d080233a40198173110a1fc4661804b00c50bee6f2845f1a0500de01b88330eea1dbc17d943d1bd90bee01b8de51066100403582fb09422ee217dcc9d0b5a00dc6f287750ee6051c33d8df10ba20bec2c744a18886337201bc8330772)))) (q (q (ReplayFast.packedGroup 6 0x32cc65b845f192d025601b87750ee2176c33782110392019c0e58ccb1942325c65285bf0b32013c0d680948397072c2cc802b03720ab446482a9226217146cf42ad986e17dc2df8db085532324467913105be17142228cfc839700dc6b28d851b1206cc2e292390795019e01b8d791b4638cc68685cd009e32ec0d580668393058470a841f19750586211816083232354021919f03220654620867d1c0d0656715845d1bfd06466218dfa822f12942b840d58072485a033d2c501e5010e021801c80c7197c32d8c1680ab197c1f140438eb24af200ec415008600747088ccf0812388a021c0671c6a007470880430ee2015425a80d500c636d40e481cb178a13545e040638086019c71a81d100c503563a884b91cb9018e1df80671c6a018c72a85d100aa12d400e8e11008600dc6c687750ee61dbc3b8898d17862f14949858f1cb216442d58df9022e20d479482a50df61cb472e4063803a193c0318e2280ab019c71a801d1c22010c06a81911caa171c02a888f0d2a06546da8057030e0744133c7710cce2f120cac5090a1e22a426740558d6a0fac6da8055115235820c8c3bf01aa019c71a801d1c22010c01b8d8d0eea1dcc284876f0a1e17440e8898d17864a4c2c78e590b2216ac6fc811711121ad46da88a909ae159c5d84117807245f48d8807b0d62056a06ac0671c6a010c0e88bbc80cf00747088067003a384420585c1008600dc6c687730a121dc428780d51b6a177408b88ff058e1d2c3968ccf1cb212d40dc93bb2562237208bc3bf0ee61dd400e8e1101aa36d492085dd0292102c2f3804305c614243b7850f1cba133425c873718e631c43ad86d10d421adc2da8c2918d637e424c849d0c16093420a8c3d06122ef206ac40b006e36342cc81ad00ae035472e93b725624b2a06ac057006e36340d6840b0b8216642ec88370e5e30dc0c488c9054a488448740679caa1174711401d882a007202ec68d0b461ccc62788eb0fba18ac1e7401d80ba39742848339067e143c00e8df900ce358426884bd07f236d417082b5187a10646674067803a017472e8067260238d2033c0371b1a37e42d2803900861dcc3b785bf0e6e105c06a81172426396469d88cb052245f403d849328c2115a00ec01d0baa38d4033805d003a178c2ea819100b636d40ca8cce8323397471a87371b6a142419c833f0a1e358426882e1097a0ad462387ef055a1d6a00ec05d1cba00dc6c685090a1e007471a859903224edc464913104ce358426892a107f236d2133c05d003a0644021805b199e06543d58db4832b00dc6c68e5d1c6a16649db88cb236200ac0ad825f119e0b7c46491310b7e010c0248459266a34ec1529327007a1b848cd875b025a0c4a0c8c01d1c6a019e2118cce803b1dd43b985ab003a468a02ec04305c6017471a8267217a019c20a80430ee61dbc530830327ca396456e915915b5019e02e8e350bbe1f343ba8773003a333c2d584191bf1017666788d11ac2010c01b8d8d005606e4023842300ce1f9c898805d0e5e2ec40b28db5054a507202ec8d11ac200dc6c6802b084606e4023806705be233c2cc8c37233e36d2021c0371b1a378466781b5008601740c881951c6a166415482d51c2223446b08423008e0f3419782df1b6a233c93085f70b7a08b472a42d5806e1cc46c642a9806e36340ca8e3500ba064466782a9233e1cc470842a9832a3974154875d1c6a378401b8d8d199e06d46da81d3117633c441a841b236237e44cb82ada64e34ea154c1951c6a01740c88ccf006e363415487311c220ab40a481c1110e16bc1168e490cf23952156c1911bc200dc6c68ccf036a36d40e984ca8553065471a805d0322378401b8d8d199e0cc419f8e59053609bc2118c2a832b01740c88de1006e363466781b506620cfc0ca8e5d0552396414d875f04de1a3461589c110c612842068db51bf238442d581c085530efc0ca8e5d199e378401b8d8d036a00ac3ba87730b520aa42c7823b0bae38449d58db48553065472e8ccf1bc201740c880371b1a05246da82ab10c6270c13684191a764c9c6fc4195877e01746f080371b1a1dd43b98331067e174c85e85670e92128c2c78e59053609bc4db41919bc21cbc37590bd0e76397202ec1950dd6333c0ca8e3500ba05240c88e11038200dc6c68de1005606d415282f91cb216d46fc841b07f212d419c876f0ee20cfc1548d6105b60f3438b87ed18fa31ec42f91a705fa3b1c27542a991a21d8c56d419580ba05240c88e110382378401b8d8d199e06d401585a90b5639646fc92fd105e46cc6754191877e01740a487750ee6064471a85d70b1e071c0ca419187ce017401b8d8d199e1dcc28483390ee20cfc287819105b61cc439788fe832300dc6c68ccf00ba0b54786873080bb0a946f080371b1a333c0da8339067e36d416c82d711a20642021cde1006e363466781b506720cfc02182a500ba36d416b805b0323384479490cf107101760218de1006e363466781b50eea1dcc28483390ee2064402e80590336065c0948e11003a065471a840f178a2e7c7ff8b50832b378401b8d8d199e06d4198833f0b5216aca508e59080609bc5d340439bc200dc6c68ccf036a1dd43b985090a1e010c02e80591c2235841548e5d09ae0ab425f8bad187a0654201840f003a16ac71a42a980ba384466780371b1a) (ReplayFast.packedGroup 6 0x23fa0b0c0370a261424280850f1ad235b489b8ca103761e1a08bd19f00c1043e02380610846102c8cf8cb280c3011c0b08043008e01842f380372585018601b810f00c235a2087c037036e06c46b240f385ca4fda030c1b7035a364a02ece0904de36fa023c047003a010c01b83310a021dbc19f850f021e32ac65080610c1240fc3a98ccb0536331c13780f30bae33943028cbf0b5612a4657849b00ba30ca079cccb006e32846558339067e329416c81a91749018665580370ee60cc419c876f067e071c0308cc7022e4c5414c85d30baa4c9c16c8fcb0c9501861df8ca5006e328465587750ee60cc419c833f0d421d04137829b01e6332c3a685d300c230ac4e0858f0b563f2a079c3bf0dd20aac16c89b501e63082087c047003a010c0b281c7034e00dc0b981910312043c6c24191806e107c002410f806e35940248d690a261424280850f021e35b42d58195226e4b7c0c88d88832b00dc6b28d6906720cfc030823b05b2362415589c282e7011c00e804302ca071c0d3802b02e606240ca8061042607246ed81c11b610726015819500c2084c2ea8037067e0cc414d81c90e76074c1378862842737546d78e571a1e48fc45d406186720cfc46882d700c1074e6d7826f062a26dc6cb85ab047507260158dd51b26012430783bf0b461dd43b9876f22fa46c4957921b1b7207c42d580fd0b1e372c31589ec832b00ac3b38195191637546e18dbf1b263a4c2d185cf00ca1fa43f391b12262056c90d82ff266a117c10b4195805606547048d9b03834bf44148d0e832b00ac0258d0b0fd21f9c8d8922125fa4b2c6d78e5703231d3483a4189808e00743b787710ea631320b9c735008e0074021876f0ee231340b285ff0476175401b833f06624c5414d841f1b863874137893482cb182481f875302ca05cc20f8037067e0cc414d86090e5e144c280850f03120fcc5d584a9089e06440da81ab233e364a0c8c76f178623f45dc86291c7906262878509099a00dc19f8331053606240da8ba7177a09bc72b84b91c1106262878509099a06246ed8dbf00961f520c4c037067e0cc414d84930312375424f849b1a4a36e401e949e83131dbc0da88fd17a2395c04a8e0882e700dc19f83310536182439785130a1214043b7850f1b0a362420f8173099a44dc02584b90faa30a43588c7282e700dc28985010a1e0fcc5d584a91ada356c2278d7d087a319a0b2c037000a40fc01581650b560fcc48886050bae1cd40b981b50356364a0b9c33f0672175c16c850f0a1213343b88bc502e62ef45d486fb0aca376c6d88267282105960b281b51b8505963048753006e0cfc198829b02ca3874a518de482cb143c28084a90ede375447e8db9083232aa08bc75327c903f62d3864481e717ec97940e1806e36241368d3880c31d3485e40479976059402180471b4600dc0e98dc71af232ec0da8339067e33c4719806111a2354416b92dc80c3010c0708dc6808f0efc01b8d79197600ac6e381b50eea1dcc0a480f31aa2011c1e687e922fa46c497e8e151c5e01840e092410329018601b8d790b6a16bc6f4926d1c4d011e65d80f3022e08640a481c11b8e354402380371af200ac0da85b51c5e4bf4030882e81e7052465d80f311a2070407e8165883e385207ece331b8e1cec01b8d7906620cfc07e8de90b6a0a6c717876104de30aa07ec0371af206d418a8e2f0b5e389c12b8ce281e7371c08b80e181c200dc6bc8dc706620cfc0799327053638bc1378aa281e700dc6bc8dc706620cfc14c93cd1a5d038665d8dff009637a46668ce3006e35e40da8e1519fe1c1439c4095809610348e34067809203ca021c01d006e1dc415680430b32164c04a80fd1af9010e15a801d0322010c03381c9055a0b1c0c482d500920a9401b821301c2232c46488cf2362488416f83b302ca4cfc6c44165806e1dc43a781650e4e12d435a8d71005646b2070c76f0ee20382109c2ad003a0644021806703920ad416382d50ede1dc410988cb01c3038461b4213846a0854156801d0322010c03382d50b8605048d88213118508d600e81910086019c0e482ad056a0b1c0c482d50566170c171876f0ee227c44f786f1076217dc4ea88c906a20e74898886d2276171210ac01d0322010c03381c9055a0ad4163818905aa0abc15985c305c61d9c3b787710d1a1bb437b85f718fa31fc5e288c90eaa0c3c8988c8f1c9a31642e2821506a248ac1ce4213803a0644021806703920ab415a82c703120b5415782b305c61d9c3b78771042631fc5e283b118b20d441ce886d10de240c17c8bef046a303c0ef8655191a1caa17cc1db0c46511439542138b8600dc3b386f10bee2324467913105be171433181df1c363604646802b02b622cc222835304250b566cf867d1b550b1e01b81b3037235920c4c2b5055a072400e80430322019c01b876f0ee20b1c6c08dab0762166402481890e5e1efa163c2b5055a072400e82c7055a064433e8d9e858f00dc02482c70cfa0012163c76f0ee216640c480e18e5e038215ac2ad003a010c0c88067196e19f466141658e9e0592156c0431976010c00e81c90322368c0338e2b006e35e40d5802b25a23432154c6511185072602181c88397512443740678ede1dc41d887bf0e5e1d543a78066812b00dc2cc85951b09019e3b880950e6a19cc10880670396)) (q (ReplayFast.packedGroup 6 0x15c21e7c91f0cde256c2c685850e4605241e782e30ae315c416e43cf92ce0ddc33b83cf141919de4b383770b1a1614391834f029205340a3852b0cee1b3c1e586a10d5602ac4de82a1065204cca32467786ee0f3a337c91f0cde284c4e88a191fa221b48918d370266260a337c3770cee37dc436911f0cde469474a89c68cef256c17689cf138e1bbc95d466f941230e44e64663873248ea32ac363041d1946172864d86a235643bd464b8a3e188e1a882f3192621e230dc51f2051173e08385ce8c1f04cc4ab460b86ea0dc44bd40c786ca031a303c0ab29bd031e0a68147018e0a822ffc34b069a266a2fbcc391271173e3b8839522a9163e2c7894c8b8f205ca0d45c18a7a31a22dfc0130042355a2dec35b0c5611ec06c45b783ae48a22cac7990cf6157a2c9c59313761aa44e045938d561ac4501458f926a02d448f45718292006c010814d01ea4bec07c456f9f76126c7db456585ca0e8a2a4c37106e626b2287c7b519cd13561ba8377130512ee09b850f004204dc09981390976006c2a48935129a247c49f892306aa144c1ba80f512a2152c2b282b51272135406f84148acb24fc4918375123e258449a8149029a259ca1291dd193224e437482e107163ffc4984549826604e409b84bb0f6a24d44b0891f127e248c4b38375284a4d12289c52d0aa6158a287c4bb126a2584a14891e897704dc49a80130042032c284850f123e25343dc8531003602d42c2813927f224fc40783752246447c2b1873f0a7e154c4b38121024625448c984bb097a3f34231879a8a1f1ee429886cb1d5612b2284c1331245140e7ee8fd68a031b2c89444eb8a4214ac50b87b91435139e2ab943a89ab24d4172893e8997004c010814d028e0a6c14c86d3019912a6082876f06da4552252c585029216340a682d705ba0e3c39144a190da13bc81944998f8a45fa22cc95b126a1aac4b044579be60e8a227c2e5103d111e17286ba887b11bc88744278b361442159c043056617442134415a7d20482201c7690a4621021fdc37328e50fe60f5861a87d7472489289ea833f067c82643e3808e1ea21f0c71d0e32010a1e7d1a5102e37da1e6c35125c20e82062c36d0a7a03121e5c34f177637da1dfc811120650221d9c0ab244d0ec66848446868b14f49ab8cc5058e51c21a0c8111206492c8a3877a867f448c4f543398aaa14c43d480470f190cc687589ea865f14b476885630a0a4ef425643158ba61a6c021430f8aaa19ca17fc84f04410bf63c584fb0a061ea48aa818885f301b41f0933885ab15fc18282510b0215d40b242c786d651046a7917f0c6e010a023c5d922fe184c02342b58e2230c2159c6130bb6010a157c45319820012156c3512921099e0918257a49627fc4764241917a12fc97a423b877e504a11ac3bf11a508661df8d8a842f0efca494215877e36ea109c3bf28d5074e1df8e0a83930efc35b41c7877e4d2a0e2c3bf24a507061df936283630efc6b74195877e279a0c9c3bf068106461df86fe831f0efc6b34189877e181a0b9c3bf100505961df8d1e82c30efc65a4159877e1c5208bc3bf07f5043e1df939681c30efc9c7407b877e465a030c3bf24a901761df924080a30efc9014047877e47c2021c3bf0b1d008e1df80228073155c38787a4803b0ed43e040018002011c0218037003a05cc6b4401d806e06dc0dd8ca0800301848cf83bf003a043c0308149008e179c02180370eea144c3b985090a02143c03d8001226e170401c805d0bc2163c2c89279119248841f5805119f501761df850f0a2600dc2848501226e00e40a487750ee61dc42668c71177a31d43b085b52482163c6c0818f0cce302201cc037096a12e425d8d89048234fa000c3bf0086011c030807b003a043c0a480370eea1dcc19885090ee20cfc2878599007216d4993858f053216ec2f085f7099a232c8d88001174e30bc614815b032600d460f86fb1a7100061df80470b32010c030807b021e1dcc3ba8149003a00e42da858f0b7617dc46691a71192488446591b10ede00dc19f8331264e0a6437284930a1e14242f084cd0d421dc402e80e1259612e40008bbd18ea31cc27388b3031e147ca668c0922762402070cdbf04da34a202ec0e11bb500e61df80470b32010c030807b003a043c0a481750bce00dc3ba8773066214243b8833f0a1e0a6c01c85b10b1e16ec2f085f7099a1d844648c71178231f461592210a92064c02e9259187e12e41be8914807300dc19f833100860a6c023859900c201ec08785e70072372c7018e3d0b8249e413788cb119230ac8d892210ec2056c92c80011aaa0fac25a82408073010c023859900c201ec087803900ba49e446591b102b233641378cec807300dc19f833100860a6c023859900c201ec087803902ae46c446588d524f216da01cc10f0ede18ac616401d821e01840238043003a045c0b0859900f600e46dc8de3036e49e446782df1a1632ba01cc0391b7e05940b9c1b9195505963c38caa80f71dcc28487710a1e1cbc47f8ee2807316643b985090ee2143c3a181b7062a05cc3c38e0902ca00e42cc87730ede45f48d8807b02b6124c12f86e50b5e380c8f18dfa82e716643b985090ede143c6598cc71a0a49e412f88cb22fa46c403d8cf3038a124c372864d0b5e1d1c65f84cd199618c425c8c7282cb232c9db8e0d0e8e) (q (ReplayFast.packedGroup 6 0x44a23adc7bb06c20712168c5390f2108568e293770f49059e0b3821485970b4416583468eab025c02687c88ea3168c0158d0b04de06d49a44327864e01fa16dc70b04b20b6a251c75f09461d923a5c36d295103e614792968023004400780f88e874b0404e47378ba216b40e686048e6b0d6ca40877c89430dd498884a129b91cc62ab870f0f5e0e4c3d4472786a237d2392c64110c2129c229472387024daa15cc34b0571070618281c08e2b041c8a844138826278a2fbc3670bed08be1b5822e862b053418a45018a6a1402382c3851bb91bfe1828bd28ad714e4a6b433584e615aa0c9c33503250ad63da82b48def18e46ae46f1806e32821a9c353288d1bbe0fc88688dd7050494a431f863e500a372c3331b2905961c5816485730b9415c46e186aa44f20e0c38b03811b7e19e91e4802b0d2c9cd401380260052367c0371b0d0f0e1ad8e3083230c140c8434386d60f0a0c9c34303251aee88f93448d6f155c8f483f907c11a6e2ab869986c20e241f1467984b21a7a1f1c7b307c6262233bc7af059919d61c487b726fd11a61b984ef09e211a4452889b063a351a19fc33f11690ce63d883388cdf1dbc9fd460b806220ac90d4607869a0d3c4b645f7829a051c9b242fb8b0a15f417d444f8dd2113a2e3c67526e116fe172824d28a1163e2a191fe845f052c0a3822e8ae30dac107452d8a420d3ca564513869e3802284c2e3074513aea6d85be89ab0e9c9b9915489970d2c2e343cf86ee0dcc4d943b38aaa1e321d4c38b05c10b6644084ba845f190410740db8652052c0a380db041d03764c5897512d6265409e899081b708e4121858b0b0a08bc1d4836f0292051c06e82d9026e036c4d7898b12fa024432f8e7d03c33dd40d58f6681b716142be8149028e006c32087810f621ee448f80db0c060d3c82683a1063221bc1e78811015607844a442d98292051c16c83b312f225d44c0865f08ea41c466f8ef488b3147c1e643b392620dbc1c3c9eb0122448c43683a1063a496a16cc9af12fa2774048865f08ea3e4a16bc4751a450a2675c81ad1dcd036e06d898a83c30d3c294811282fb1974720413d88f2348a06ec3a9072a18741b7812b0266247c1c380dd069e0e844368875223e21ac9f18a1709d60e9206ec9e11936277206dc61d1332326c9ae89951322190400d40cda7164dba065c6af0d4e15ca010c06f027a032c49c891d125600841218926819705240a38ff527e2414a010c17702fa078200dc0db123e006c066896101ba00840a4814d028e032c337857105120ca416c872112cd0a260a382890b262672144c34f06e24fdc1d986ce8197032c133c95b05da24e2065c149029a051c2b88329243e0b6439084d504cd00864b080cd01b6247c2be80130042163406540dd92c2033406d891f0afa004c010858d0196258400d80dd123d033625d801b09960d8c48f89610a5619dc1ba85088037036c48f82890dd20b5c25d830512c224e41b884bb060a0b8c1a780130042006c36780cd0d421162144c28901b6247c4b082d709760c14171834f0026008400d80cd08b21a8414587550d9e396c72e836f22a9116625d814d028e0a8419480f509760c1422c401b897614ac2a9834f003614b424286d322520efc26880ab233621bc1e5850f27ee274216bc96101b6247c2be801300421634065891f01b625842c7837306ea0a2417185530a26121426884d505ae173c4bc8593047225da26ac37106ee135407789d08a27247c2be8013004216340a68147019a1b74289458f85c60d3c0a68147073e1b3c43786a11022492c05594df0b1e144e16b82a0894b1a84303428985c6036c48f828909760c14387874f0e9612944e7837101b6154c48f801300422e0c2898679019a0f3a252c52b05c6154c1a7801300422e0c28980cd079e12941bb83cb0d9e127c4f98993134112964fc899313551166171852b1272259c1b886990bed0a264b080db123e15f400980210b1a0a24065c6df0196537c2c7428985c60d3c0a6814705121c8416b85cf0c160e7c367886f0d4220444a282a085af0b8c1b1859312550a2629582e312ce0ddc2fb836305120a2c16b94df29ba268216bc34f0d9e0e7c4378811093e492a133c52b069e0e841d9918281eb1ed49bf40dd86c615c206dc96105ae247c0998021003603d41a7813d12b624744a8892306ea152c2528459274220fc20a825f10da21bc06d80dd2246204413344a592b60b8c17684a512711166295834f0d36243422c877a8d370d3c3f293a112451a661b186768b275204455458f8b26163c70b43cf829a051c96942d792c20b5c2aa891f0b0a004c010814d028e12ec3da930b02660f3c3d4869b250e1adc066869905411ade29685628d37247c16b87b50aaa4c2c09989610976132c34cc3630a56182c33bd4dd12550f3e19484bb0f6a1554985860b09960b8c1a78013004205340a385630a5a033493f82a085af25844b383cf09760b5c171891f028e14aca4b92a707671a8443783b3053d15c60a68147053621ec14c42d7879e12ec2c28149003600842c6814d0ae21cb418284cb06520b5c09980f48cdf0ddc1a7852b0cdd17de1bb86768ae30f3c25d8571123e0d3c4a8813309aa259c1cf886d223e17da33cc9a9193e27d233bc34f029a051c29586cf1b420f2a337c6cf22160f2a2b8c149060a) (ReplayFast.packedGroup 6 0x152254c5f90bce12a426a84bb0af9162e43a886b10da447c1bb85450a3e165422c457da2364f8c59a8351122e04dc60688db18ee11d488944bb895213542fc84ba89ab12a42fc85d10bce135462b865b0afa2dbc9a2891711b608e4341862b17c515f63c9813318aa1f0c8f944d58bf2179c8b58c030cba46e47ff891716de236c343847502663152254c5f90ba617442c684a918b2315c2c58d770a3e2dbc2a389e90abe2f8c45a9123047227ac60144a98b1a17e42e985d109aa35dc2be854309520d4428f8cf713d247fc5ac837304722d7a254c57d0a86174c2e88d770bf2179c5bd84a9181a444c9d689ea895317e42e985d11aee2dec1ba85490bae53643ac84a907c223ec16e8c2d01ae0bc41a5841489ab16342fc8c7f06a2135463c851f0a8627a48ff8bef06e608e460744d58bf213540998b7c89ab17e426a8c7e8b1b17e42e985d108ea162c2be8c7f18f204cc5be84d587d61354607457d8bf2174c2eb85d11aee15c463b8b77055a0dd42a783eb10da302c89194d902421d6425480d70af9162e62c857118a916163db87a68afb0b741f045718f6a38622a4c5fb0bf22982275d3e30cb611d434044d595be12ee88d823917d912a62fc85fb0ba617442ea85e70ea612a43dc87af097631e45e28475142221cc43a88db10d61a241d2861d0a421d2c59b44bba7c6196c48b891b11b61f943438a1108ea2efa254c4a909762f0c5bd8a111aee21b463f911f27c512ee254837106a20e8443a886b097635dc3da8b770a3e0e9225dc35122362b7a254c37109522f0c1a883a1223621b45e29123098634dc5de44a986e20bac508886d224634dc2a784a90242529463944a986a2446c2a7841501ae134c63a87b518de11d467b44698c521f321f1c4b926364b2a1f0c5f91569006e00d875c879f006c3ad43ad80360f8a1d3c01b0d310d1600d869a8673006c35b42fb80360f82159c01b0565011e00d8046858f006c16342d980360d1216ac01b0671099e00d82d480d7006c035423b803608ea11ac01b0469085e00d82168427006ca5341d38036084a0e4c01b03a5071e00d81c8838b006c0e341c1803607120d8c01b0381064600d81b0831f006c0c841898036063a0b2c01b0311058600d816482b3006c0b0411780360562087c01b022d03e600d810e81c3006c070407b803601ea028c01b00a1010e00d80428047006c011403f807e03e20a6c66719ad05262cc8642828f1c3c6bb40dba072036c83b81ab1df5036e0dc81ad1d7d006e2c585850afa05240a3801b047e0914338814d04ce036c3e086450fba19ec6af800484cf05342c58585003608fc3388247130e197c7298e55074d05361da801a81b7006c1b084d4818f1f94953401b803624fa010c62b01b5006e01080c712c2248c1a8837505f6255c09b801a829711d48ff40c78042031c2c58585029a255c0a5867104720e4c25486071246247c23a85211729052e0638021029a255c0a58931124605b623a865f012211a4a3c414b8292052c1c98232829b162c2c2857d05b21ec40a68671047a180c3f68926829b1ec416c816d076635cc3d58267074621b4891893113d6248a010c0c70042183c2e7836706da0e540a5814d020e19bc1a4854308ea0eb4498891f06e614848ff43ad88ea051c11e80051256249c0a889348043183c4b080c70a3e008449583ab01bb037448542fb8a3e4f241d040218aba173c1a48395020e1dc42c585850afa16340a681f104720da410c8671123e24d444692370f8e1e542a4802081bb21ac1d240db88ea147c89340c785f603744b380db026e0ddc9f1911b1232246c1a68351069621ac3f283a305c60eb464d83a50c3a146c2b889a1290a17fc36580c6875b28542fb89be85f703744b39435123d03764b380db2862196c2a680dd1226245c48c890311b621ac17d89dd08ea1a141d68ded12dd0eb630e8571133e18ac4ef836d0a7a13ac3a542fb85b212ec4ef82fb026e25ba17dc14b028e4fac455861d0caa267a06ece4b268a26bc06e897c845f404c76981ab20a1036e4b3865b01b503760a4814b1a79036e06d893f27c6246c3f28377286205240a3822f210a41141d182fb0352037217dd431127e0ddc9f1891b0fca036c117823d079e4c448f98137134d08be06d893f0f8a08bc09b8606845f446c49f40dda622261206dd4310b0a15f41218603075a1dbc117836b0ece036c06e82fb22a91d9e11782430292051c8429045220a06b44c8846f21f50eb62c2857d0c0605240a387bf210a411488281ad124d0e9e1d383ad22a9190e036860a883743446a290f708363be22b8c14b028e1d9a1e7c607079e0e8206ec0dd0296051c2b840dd8b1615f40a5814d0c86191c3b7824501b608e4121866f0f4a261c4c5896b020e0dcc1a780dd12ea1ec41d0899910da447c9b84795829205348d442fb834e05240a38d6305f635ea359c6b320ae1e5480c47ed8292051c30847dd8292051c83f904103563c0a3e6c52707991f060a48147210a41140d58f088c630d6c4588631217518466d38f01200e06cc81e40b18c56449a010ce01016202b405583a110da1484080876908b2460c13486a104e21caca64861100411eae3b8838f22a91e96082836922a91e6e17b8bca8f0f0d8c8eb43b387260eca3b3c369041d13563b783b509a91d760e4853700f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x468224dcfd112750b4e48188112496129447b40c7818e250c099892505a613b44b4873f12c614ac24d45118db22182276c47305cd13569488936897712f464c44a98f722022173c54d07720eec17343c18ed60ef41dd854d078112761c982d489371da41a8837502060ef41dd854f0935031e09980c68937351c27c446ba29a0bcca4043d787ae4e4a213c0ef0e425162201c251228506a61e881a90d4213fc90443e381564ff21f0c6a10efa18746d940c7924a031c39f8969018e0f843de8941286a0b4a1f0c139018e0f844a5880905a62504496835922350b9e17393e287c315441dc83bb08de4d14173c65b11310aae31483cc818f153c4b183e306ea0d440638df507c60dd409082ab12ba0b9c1f040c792c625a406383e285570ad4155893b01be254a1f1c13912810f861a8876902060ef41dd886710da24049d0874120510f067a491b8875b244c9a243378c524faa063c10305ce1da41de83bb018e13e2155c7b526fe0e4c155893285d315543da856285cf14ac169c13712410b261c782d485570eec08182ab0a9e0ef43b488410a4e146420180910772158c283855513d620843f0846b0cce27ec9048a06855720744f540fb86ce1b3407d42a9a16a3bfc0d7907a852f1b9c818427187760ef4420426f86ba03620d4c5331c2e02ac8b441718c6a010a0b0c68711ae4dba09fc2ed05d22a8207fcaad05ca2b3a06ac37706a2147c1cf873b0e823e74a58409d869a52b202bc38906c214e41d6403b897a12e47f1400ba4e61b4c95c400980760a5c1dc87530eb215242fc85d30bae17442dd872f001603540049053218a015c25c92cb1112222c44f809d0552405204ec0570faa124c24e92b9211d002600587530a92174c2eb8009210e06bc78540098a921d643a9803b0016035414b85f90bae17442dd872f01fe002414f93cd2005002625c80d50bf2175c397809d05ce0024249849d2572417204ec5fb0bae16ec1f088a320ba49cc04e8cc881ff12e402b81a905561ad43f588a31116223c249889f0d2a1c040c5865d20864ae486c40d58bae3f1c7dd81af1d1d02761049340801700ec14b87590a9217e42fd85d30bae16ec397809d001603547da8fc91d0e015c0d58fa724e603fc95c825f1f8a124c21340d581aa3ef40d78e9081ab0354742804b036a3e9499487ea81ab015c25c868d05560352005c09d00760a5c3a987590a92174c2eb872f027e15bc7de800b1f6d04fe02b813f093605847e48e8725964b04675416180ae06bc3f58e90827f3a240d78fbe813b00ec14b87530eb215242fc872f093e05c404e81a9035e04fc138826f095e309c14f83b518a2058417583e084df00ec3a985f90bf6174c2be8eb0813b0a5c0b880570e5e127c3ac85d3013a1f542e885d30eb2152486084d5066d027602b849f04de00a43ea909125ca0272137ced71d921d0c9654171852e1d6439781710bae174c82a84b904de222c8d392d484df175c2dd93bb1d6905c614b872f093e00ec2a485d30bae174409f82712106197c3a987590bf217ec2e985d702e20e6417583e1078205862fc85fb02c208249a09273095e309a0b0c5fb0afe15d42c084ed02c209220b8c171095e0ed4628417184de332495c81f102e109be14f83b5184505c6a5b8171053e21f407f91d082e32ff4611823717bd04fe24f82710011035697a92ca80171684005403b852e0ee43a987590a9217e42e985d70ba215d42dd872f076a00ec0b882c9078203548298eb51fea12e409f40d585a612ec74f8ec304de12e434685a301aa1c0c75b88ef007a23942c686b8859317442eb85d30bf215243ac8753052e00ec164817085a70bac5624171a0a2420c84081711d82012c3f5849309364ae482d403b852e1d4c2a485d10b761cbc02b803b035206bc16982ab09520b241f18f048953015c1f18eae859317ec2ba82c885a7152401d81af035217ec2e985d10aea3ac478382c98952371201dc5f9052e1d4c3ac85490bf6174c2e885750b761cbc1698dc5007612a4860403b852e1cbc2dd85750ba2174c2fd85f90a921d643a982d31b8a00ec1648511217242fc33d90a88a230a5c02b92cb1112239412f87590bf21744397868d189e12a485b908d0b364ae4249851085a70b4c19bced70356405a169c05707724b2c25c8889111645f444f82a91d4240546759009007a1fc498742a9828206ac7698ed50d1a168c15486fc827f1a34169813f0b46222444588c3113e0cda2c6c49309364c3c75b44bb809606d43ea90030926126c7fb803d261d0f06762900520aa1d448434171a0a23b040da9000807700ec0b842978baa175c2a4875909760f0482481b51ff217ec14b85d120ce0b24832867b20c112ee1e085d50a921d6414b85fb0ba212ec0d781ab20160b2484c867b21290f062ea85d70a921d6414b85fb0ba23bac7658eb903523a941648ee90cf63b9214bc7530eb215242fc85fb0ba6175c2ea872f0782412475c906920d63ee40da82971ff241642bec87d257203fc81a43c18ea61d642a485d30ba2175439784bb078206a40d78eed1dde3a2c752829709aa3b6a1e0c5d50ba2174c2fc85490eb212ec0a087530b763b2c84e909f1f8206ac346849f20161354257908913ca16841e08cf889ab17ec2548cc882c309440b044bba13606bc77544a9876a17e411c84a90f5e) (ReplayFast.packedGroup 6 0x1ca66d6926b0e091ade2a786b68dcf0dac16a46b78cbe02444f5912d08790806a39862d00f233d41908e13040117ee1bb91191a0117de18c82dc8b2b0ddc1a691191c95162e2c591c88af70dcc8ff45498bb21dbc98387fb098e25fc128872889f311b426ac6671a6112961ae94ac893711d4213c65b1a610f0623a89e8810b013404283b19022240c1d843bd86fe11d404889d2877721b4480839f0e82186a1dcc375293a27aa1d8c0c706ba14ac92581151a5a025c01792a486fb15441c1834b074221b488f879922464f142318cf68693162c953431b99d232b2159c81d122632649e586e901ae36b2148c35111e509c62f88473222508c629983db22d1031e18d837d0522031c15984270b2a0c6c13882310a42150c2bd855f117e1f9424d89408567165415986e686372574159c291018e0acc18d80c707760d2467387af12c50d261dd859512a6258c2a087af26b20d2430e83b086930ee406382710f5e19dc931823b115e0d244e289d701e626e21ddc3c104620d743b485950a4204041de83bb12a6150443384a509ba203c45a89010156250c476855f220e4ff44a543c1818e0ace11885950a421c3c6bb864f05650ee611885950a4204041de83bb10da0ee4437881109aa1654118852107760ef44368101018e0c6c67387af0773258c3b4854310cd0c6e1dc8594818f031c4924271818e04c449240c78b2a151c118852102020ef41dd8271018e1da41ae84f910ca206448588f7120a0f042a489d884e309c43b480c684e308c408083bb077a1654290854710ca242c18d82710d4223dc063c0c712c50c6e2ca8547018e02ac252896284e308c4063831b095e08c408083bb077a1654290854710ca242c06385f70c3a4fac13889f707a223d44f7848509ba283a138c23102021654290854704e222dc65345f784621654290854707760ef408094b704e222dc432890b018e47442fb93eb194e27da2fbc2310b2a14842a383bb077a040427c8819022a09c445b855f0886252a1e0c23102020eec1de85950a42151c27c87e52921031e1e08399023608c408680c702750f061e085f70a6a0a441a2894085230a444b445f7823608c408680c70276152614885950d6e1b9a1e0c59507820ee226ac6cb0a6a08c42ca85210f5e19dc9ac83290692044c05584af095a16c428287a90f1a184c0b243c186fa046c4ae8231021a031ca2a813a86fb17ec2ca431b86ba258a148c59504620a44290810107810a462a482910e6a2064118859506360e0c1c0837d124a24cc49d83070bee253c1dc93f901de1c5c26a45f78462165429087351032045408980ab0a920a442a283bd07764e5445b855f0ed60404432890b28aa258c47b877d220e1a8430e90351295152611885950a420ef41dd85450e6a20649ca88b70dce257426f84e512a6250c24285490636044c05593a3194e252a2a4c2310b2a14841de83bb0a8a25749ca88b709be254c373855f103a244c3cc85490bed1d0e369935e892314d402884908e771b4c4fe4735846216542908101077a0eec3b5854509f11c6e8f5844c8e071c4c3848042894b08c408083bd07761292380c56d260d1b2612c81908d6b0d843d9878a8d2b0e3c38d87ac8cab122c6e645ff8a9e024422b42238cbe0dfc111458d8e661dea2bec369023108c6118859487cb15642ff42e7a29216fa118c23112410ace23a8694846308c41738135128204ac1bb85450ed6253c492851b020609c4489881d116e1e649e284630abd08c64b4857d05ce258c1598230876f1ebc01c93570bb60eda159c2b307731ad44a743b786da1ebc01c81c10c260b62159c2b30dce1ebc01c937f0c260e4c2ed867085674d5c3d786e684630db411886550f5e331415983e50b1a2ca2159c3b70772432a118c2b30d9208c42e046c9876e0ee437387af21950ace2ab870107ca1b9c3d7944b198a4d5c01c86c90c260aca380c36d0dce1ebc2c6c1c10bf210ba023c79d008d0f5e2d485a70e950b9e2be83d705ce258c1b6867712d10b9e1eb857d12c6515417343b1876e0eec28e8479076232b2265c3d109fe11421ebc95d0afa1c0424483d7126e1634492812d12820ddc26585f7924a15143cb8e430dd224ec2fb94588b1b4d1432d8475122e1f842c6470192ba17ee26f895287af14dc1db896312d2257427284df1286254c2ab83450912250449b85fb06960f5c492854706ea4e8420a887501ae21ac9548cad0e42252c18983d10af6422a1ebc9690a6e0d144a0876f020a155c2428517074621d4435844d07ae10dc37e894a87af14dc07680f900f60f5a37ec51d07491b9e4a784e312b91ade4b4894f0cea1ad626c89528d3718ac39a469987de01ea34ac3a5112a1632340c35123fd15f62be851f0ed20ef41dd81030a8e219c43682ad026a250232ac6551416138c500465589be1364502460f8a6e44a2148c2e70b2908c601e932726661d2a0acc5571ff60e3c390836d020a475c12892e305c20a442ee823110c236740ac46078aae0e542ffc0f9025117ee17989368bef03bc49245cf8a3e0bcca4088788b2b031c4ac458d87720eec2a1846685cf0b9c4a0457d825624922bdc0c708ea2562173c47505cd0e9e29a83a68adf156c02b43e58b8200f42bd83e50b621d2a063c139018d152623193c4818f031c4a044ed886a010a252d24b0a56)) (q (ReplayFast.packedGroup 6 0x1ebc17e46818ed21bba20ac375082912562e6849489f30d7442e449786e60ddc1ba8b64807311d401c421d843e118c10e40998c52513201cc49709f200e404c8547152214742af8665916a198688f887c813313e404c8a3e89f3125c01c809909f2198428e8fff15d5198601c84970132198427c450986962e5227cca4914aa110628e84f88073125c22080390a12151c461855f116e240c5488d33153500e601c8a910a13125c0b684408073199424b844106ea151c28e855f116a448c09080d7117e1f948c285570a121c3c44780391516193c2b284331512119c99b83e711a5142606b851d0abe22fc3f28a9928322a2428e855f117e1f943408721071e142497146819532157c45f87e50d462a2a332c49708821474330c09128f1110604c8a490132110451f462f8a8631b2220c497013211041b9851d09ab222452944598c521162220c4970aae026425a84d5111e3fec2a1864f054a14742af88bf0fca22e446d88b5230a21241b98a51086646ec233857b1fde17c418e8441043d13562a1851d0abe22fc3f288b911b6290c2b2865f0af629041d18685069e0bb430e8a1d14a214f4a6d4497892e2a3201cc7af0071125e04c8ac7148a120e28e829186fe218a05ccac715a21f6c53b40998fd602e426a812b052212d4340851d144624bc54e8a9b0202150c219876b1a62443465386610cca22d445b88671022240c3489117289a40a404c862f092e120a340c3730a3a150c27c868116110a4628e8543194e22dc481876d0522288c19b8a9a852314744348291146d1db625a876d14462a6403b8a9a8edb14742a18ca7194622fc3f2876c89ab04ac26a480586e64c4226ac805017221e45488a2d15d6148426a4879900a02e428e8543194e22d488f887910fb4f8c54e48798a3a150c27c88691471201640287eb8a8604ac05c8a9110fa28b21a1c9a30e321c744468395110e041c1b583430fd61e2447285350c324cec71b8285041d201628e8543194e328c45f87e50256221c05c876d14462a2c7e88a988edb1db4351886914691db64348a268d470bb41d145798cbe15e2241c76d0f8102e60958543158e28a44878ad106ba31b203bc769020210cc2a1851d09c6329c45a88b710ce204448188ed249621e447b8077013202e435188050905243e563851d151a243c5cc8ad2921f2a345148ac70a8614744438acf194e22dc45c881111b633d453b865f120b090c34385f314bd23fe31689c88523051c327829091fb0d3447c48efa95e1f443688042917b07242e0474f8e9e134a077c0ef08990b1695683f5058a134a389c51d117917961f685f90bc918062cc84008bcb1c4c2f243d787ae1802255c53307b212aa475c1771ee9239633987fb26f9123626984cd251a1214246441388262982471c485178d2376a3d8a6a91ab155c7fd48d389fa135a468c3ef00bd20ce27e84fb10651f5e00287d71d9a06ac82547d7836a413a154c2a90fae3b640d99056919f4c0426642ff82ee0bfa466ca9309c22a3a465c3f10f9a5314269460f89fa183c88084cc914f065c07888a69193151452a48c38a3e147460848c186ae0d5459744178846105c76e485b86ba216a431c09110c522f623c8b9890b7216c48948bb867e0e92454c0f101d20182451c5df0ba610ba2e5c79d0b951b6e36d87f0913f1214266805b2551227629c821691331aa48c145cb8dee0bea120c5cb048122560c8833890f74d7c43d93a4911f155c3d7930a90071c4c401488b87b6114a444c3510b1d221e3d78ce68fbb22dc45f87e50fb921f62908869869e15ea432c3752831218e2a3947690bf2a6441cc4e3152503fe41c80ff156520e607f8838907f03c4074802290732afc1798a9e8e1314f43898709058d100e18284028c1f13f4945413fa72649bc30740ff827e03fa41bc25105c118e631f86390085018603080228faf1f5c15448358d9a2182414c45111c61152410c2850cdd0a0e01b828288274e242098d152191207e28f851d15d1206656182e51561123627e848d1a0510b68e5842c8f9b17e42fe80428e131c243a387cc902f4e6437b4803890a071c38187f187b22fc2030c06122811f363f5874a8917122c34f46ed960e138c57a40d185de4512050c3ef0851006600c800f01a1007e00f80a11c890ea69288af6833306641d446a5863215a2349c26514fd05966a781648ae70594a6c41fba2ee0d2c1b981d703f65122240c7af1a9e22343f789a2854702bc3e685730d4a1204376869281c70db43d78cc5281e070435e81910e1a5362006c0e3054600323f7c70703211fb632f92748a5b28c42968afc8fd718f431b80428fbb0d449f793a08af318b434244a38af23d8a0a9c75f0946054c3b247ab8f561f023edc51f0abe45d445847d783764ee23eac20504120d1a3e7c753053d032e3e780ca8eab0ddc1b88c48818f031c3aa40cb818e032a12bc0c704ad125606384948f9f031ca0046eb818e1baa006c0c700191f3606387da8f93031c3e447c1818e22722b9c0c70ae51ef606388c08f57031c3eb47a7818e1f3a3d2c8171c951e6629782e88f2b240c3b4944d0f2a48923cbc35106e60e6c437876929ba18ac0eb8cdb0f2b13d41a9478d89c22bb23b3c8b7117e4fbc98e402186b600823aec1a90d7d1d6e1ab8c6c8ea314845a143e187c21dea39ac2511929) (q (ReplayFast.packedGroup 6 0x2a02097c469025e24b449782b515ce24741ba825714f65374493852b1459095e1ba894706a204dc516852b0c462a94128836304722a448e4886d10de21cc44c9123102232541dd883d15c2044c1718303029e0b4c5318ae30be6152c0df81210246011404b8256925f247455b8371125e29eca6e852b026e28b2497c23907d62a42496c469124624b40998a3d132604dc50e492d84720d44696890d0fca47240998a3e9257289c51a8d370f6a4e04518492786ea53746708523154a122457049238c52149c1ba83cc91a71ed49c04469959a04dc5148921158e264c53b8239066f1adc546412f866e234c5818ad315d62c242348375025e2952469c33711a604dc58048d3866e234c09b8acc91a70cdc469813715c9245609b8a96866f24545818ad315d628e45848337121a1f9409982ad14a9245648a8ae915a228dc5808377069e51cc5428923124b04cc52949238aa217ec48fc2391535245648a8acd158e28a419b8993120229dc48f89218266291248fd11f04724dc4546491586ee234c5728a2d0a56537453d8915123b04cc524491586a215442fd82391521234e314852706ee0f32460cb0923ba2b0230cc239150913d65808d331599089618087b70e22477c112861909e9229e1c787ad1a4e0b8239ac7111aee23ec2ee8251020e0e3c3b884c68e6314d436c93d48e3f11d468b4709860a1cd2372d12511f91a968ef88fb10ba1bfa337c82312324da22c7c34d0b1b11e45ca451986c6350227ac7fb0ce2177438240138e3e004a275c20520bd0bf61b187710f5e1b344bf8d4f0c6e0bf2148c46d05210eee4818811206d01c6128838d020e19bc0f283631c6e01c20b4c34b02a24f841918274813336dc36692c880e30c14366816927a2045c0e292e2807300e403883930aae1dc404c86a5158e0eec28c84ef09e613d4290851b103e28b4570812b0e620db4082848914922b9c552837506960bcca0c841510da035c42b92a90dd21c840238ab7049a1b946cc43bb88ea02643528ac7007213ac516812b1492151c1ba855f117e1f9498883ba89d711d404c86a5158e0d3c5ca8a4919462adc1b8858e877708e453d407181322bac2c685450d4a2b1c1dd85210a3628b4570836d09122a941a580710d9647ec30e865b238213ac8978a7b0bce0b8c384876080e302642c683bb0a4228b428d8ae109122a9401c812b14921a94563855d15ce50bc436911f00e2390c55b43bb81320eea38bc86d2621163604c881f07771a9424d8ac681ab0d441bb80d5077621bc88f89030b1a52c20d8c51f29b903a638b838b020a0d94182826704a21f4446088a725de010c07481b125fe4e44011829b03d20a0a461c65b1c8122863e388a08fb717c485142278f76350a04cc475013200e40958131194624543ed8543195a22dc45f881112061f9411387311186247448f834d11a5247e5108fd114e92476514884b14ed245628e89150472126c51c884b150d234e67a88d2922b28a42a18911995a22dc11c881111cb33d453b4869a3fa0e9204cc86908ea02643528a450a3a00e411c8a3d069a18b42a1855f23fe22e41b888db11ca290a487c34d28e60c8403b486981321a945228a550a3a126a41cc1351439026641c86a508ea151c28e80390abe22e445f88db0fca1f6c04c8731047a21a41ba931115063fbc52b4869959e29dc4348a5e91cb462c46a40b99442352451440998a3a151c2af88bf0fca22dc48180b91a92026454248d3918628a43198a2691872a0c67a8a3490731a942a380390c2a2b4c65688bf0fca352435dc239150d185630a86bb11691f6e11c80388d4b08fc01c4227844e20e230ac54719590fde23a855e844f14742af87db116e2d9c51b41a386ee4c4208cc38b248901c688f912306da1dbc1c581050f2608e49e5936f19321f1411e80d70c9e1ba49ab8cc5226a15b42d781970346089c32392910c2a0fdc038807b0a6e0464244832b0d492306182929090d318b48b740218cbe00821a2c37902ee51ba096cabf049a2ab203bccf500f24b1a01cc077152204b403b803910d204c4277851909e211d432f833117020d145bf486980ee00e445d8131149104b603b8039152221a42908fff149204b45164869870220ce33384751a2118be33384711a21120e1f6883280ef11d403b43a79506138c53e4077807204d403b8483074e00e40988b6316160d743174077807204d401c80770cea120c1d381310a3a21a4464855e90d3147445b8903173221a203bc039026a120c1d38039026212d44608a1d00ee294a460cb91162218a42a1826e890700e41d38483153604d428e85470abe22dc48183371445222652884e5148d21e62cc840f080121a658a83371725218e3c184cc90bb17740d0483994420cdc54247eb8c5218b45424579951e139454c44e195be138457a43a7874e15e401c476d953a27ac52a4579826215e237ec65f153915e628e8579116a1bf2377c65b16c915e688f91230af227ac7258a548af328fc6588a9c89974b5c56d84e315a90e9e23684cb0072155c1d386750a3a150ca3e855f116a448c2bc89eb107115e652889eb1531132e0988038892b11bc2bc42f98a66132a162c02705f1014e029849485270b14869428385260a0a0b2c7af02c91a8e2a183c0852f0e6414b469186962302133c38b04cd0efe1ae83be85fb) (ReplayFast.packedGroup 6 0x18d431d889505f61b1432a44ad8a7252cc247889d0dae19ac19c44ab890a14e425684ab0d8622521a9c6d50fe10036057800c83972af454b81cb155509e642988110226044413a827909e607e40f98352842f18ec10b411f8122197c08f884f24e9121e2b585390ede19a433580470322074c02884871aea1e8416884b1067a112a2b9c539008e0fe40c4444796562c9a1a1c3930f5e503c1a181c10656111c0c883f90085111e3d786bd23dd0d0e2bf866b0ae509ee071866282b318d431d818881e31fcc03e40e380f22a041a6834306da04ac5278a81069a36a405580e315fe03c455e863310da21bc439912310a6236c69b8af70aae05645558b2b152e09ec8f4866b0cd22274070863b0caa225213dc36d0a7a1c6438e8047112a0fe40f4c63b113905661b685bf0d421ab41688aef0c3a4d7c56c85f108e61a22071c0e30a4d03c61b68da9020a2bfc13d848923ae2bbc22381e9117a136c57b80f102b1111e09585a1149d09ee540812b149e2bfc6a4886d22460dd41cc827b15ee235439085a10a9e048406b844684f72aac179836d150204ac5278d4910de214c436912306ea36a4055854b0242035c2d093af04f62bbc2b5807b032e18a43a5848f0d8606240c891348c53214c8bb861d02d20eca13dc6ad04f60eca2d0ca810a4f2cac54b446f89f604a2224d189278d111e116823d0bed10f637289ea863b0d442fd41df8be645bc231868282f31e049644125869e111a04dc65f08de10cc31485270ed2040c2a7837f087a229444b889b063a07740ef8891120621044128851089247543bf8125044200cc2d0868f013605e40bd87aa833f15d42d985a7033d18b61c794388b8f02d42e34613871e4734971885d0f5917fe1798b688bc71e9c9e145c78d5a16fa2d7c2f316e916a6a028c34884b48442128602828b12f43a2414382860514395455186ba0d6c510454986ae0d74512447f88fe4c947e9439d85ee0e72294c65d1a990b561b382d486132a2c37d8a9480ef0d640eb8076831b0e2c0c68309022e50da240c5a915a50d061ae834085d70bac55f444f8b2a2baa223d3f905e24caa0e5c37305ca09340e588fc85b304ac51941959c0a17fa05ccd370cba19ba03cc079026202e403c8ae5149e1adc097c23f152d01e605c8acd15ca04bc03c844f05b204ac519834f06860dac3d786770ab6268c446930b032a1204577870d157a2aac9839421088d0d0e88d8b02832b0e5444689a3020e49340ca83430a91113e05c8acd15fe01e405c8ae5089e08e42378529152d113e46f87e51fde113a294c65f229e113e1218a6885b3293c35b8239152d01e605c8ae5150218b416c812b00f228ca16cc12f01722b945668a81089e14a4527813b0a7a4d5c6a1856d15560b6430986b723822a5c581938123be2bdc6958abc8a531ebc24ad1c11605113e05c8acd15022b941008a330256293c35b8a9715fe2a043168acd149e352443988db08de45bc1d9c23d14d10cde0c487ac817304e405c42c784ca2a1a05cc12f058e02e419b8a77158e2a34132813714510cde05c8337152229ec595891c866f02e419b8a710d6e04cc51e4337817204dc1008a23100a21cc46d8494817302e45638a770c5a04dc51480798a5201e205cc3370172220455287b90266292409b849115d60ad49c08393024e2adc2278ae2817304cc09b83370f7215441008a3d01720ecc4368a8722460ad49c08a751a6e29fa2a8c133026e0cdc3978a1d017221b489183b314720ad449543b3826e124219bc137066e0ecc24eca7b23822baa1d9c491076502e61ba942d0171124688d91c1069e28821d9ca87040228e219bc49d0f620ecc1b3836d0cd219ac19b8ae7145a2a9417983a310de20449fc8ae10922014432385b11da10cde3d8849d06ce11bc11e8319052e42b2163c13704720b1c563833712410b1e11c812f0aa222043dc92350d960b1c5708a91145a2a941b985ae8aa3090c11c812f0b8e1ec42a887b10bc618dc31e88150266294240ac37327c6246c3f283a11fde0d3c50f463d8266295231bc6b70bc7288ca1a8a9c8b8f090c11c812f06d614c43c5917f058e1a8430e8a6315ce2a4417b8fef0be621cc43888db0fbe1a0c3a2864f0cba1ba470c8aea8b5f0d2ca1345a99ffe2a321f3c3e708cd15465759435145910961b5863d0b521e42169c5f505a5106e86684191de50f7e2a885fa86070c6408c831685a717c453542c7825e0c0c16382d28217166461b803102150b1e2989441058e0dac166917f0c6e1e2c2d781330472106c1ef92ab0f9a10bc45187630bc60b8c121842489eb001477a81b921e11096308881514bd106e11c81330a620b1c440836b22fe090c23484f508362eac21244f5958a2a3c5238adf1546298417885c6877728a456480b515410b4e097830306d614c48bf861d048608e409983bb09ea0b4c40ac3a310da448c88f93e30ed913d6546935d15390eee1dd82d326ba2c1c17b8a6e88d310c42ea842887772a3454c82f714b10c0e39f812e85a71adc522407980f233d440a8893089104be1698ae5160204bc1818a81132604d45194303848a04ba169c139025d095e53a817714ad04be0978b01124a2b445748257150a1fac4878137146d095e57482390d6e2a6a097c469025e2b9427a890d0fca472454b8923149e04ac51989930472)))) (q (q (ReplayFast.packedGroup 6 0x8e404b8373152d025e03e83a310de240c4088079048633bc5198aef0b3a204c92586e10c3a1a8405584531a4249cc0638ad880fb01f417883b3152e2a041b991c9288621ba03ec08b00f2025c11e812b15020e8c437890319de21cc46d883d10a645dc1a584390c56164c3bc8b1912e62cf435086a70d5e05440b481ff03fa02ac01781db03b2348403e8b330fe617d43de944f0379025e0958a810f2e164c593408b8116090c11e8096815b075c315876904c6098434081ce812f37ac1a583a110da21bc89180ad012e510c54b4097869637ac1d0886d2246025c056cbdd13d62d7204bc797152d022e04b82391bd6025c1a583a110da448c03c82390116293c4f5891481170d2c1d0886f120620444368849224607c43b4843928c6263c07393eb11ee23b4925861f0c4a1a9c01780ad04d21cac037807f0fe61f243de87cb03061964110808b149d039e59389eb161d025e04b834b06420dd45ae8b5301ce403431593e6812f025c078c2f114d1025e1a583a110de240c677885322ee01e404b8b5d16a6039c5c2862b19b605a435080ab1a4251b45bb80c788e6001204bc097150204341a58769074221bc081898f10a645dc436912308721a6c250862b09de1e5409181d914d205a40ff802f018e03c204bc34b0ed20e844378103131e21b489180970a9e2c7c0908123016f021c02683b0812f0d2c3b483a110de040c4c7890319de214c8bb886d22461a6c2c984a10c5613bc58c879502d207fc09181d9005e031c04b87ff016d098e3b4936704c649ec0fe427b88a647441ec84ec84e31e54437426b911a35dc3a687c6849f08b491e41fb83f6105c20d41fb8822107420f8ede83a3074418c41c59de6102c77240e781ce2d720cacfad0009059668e84eb1041027e04f9242814b1ebc1b5876f072a156c4d1816503ce029200bc01700f208e40ca8793038a20243dd8835159a2aac2a6834b0b41071600b81c50472065454b8e4b1232208c09889eb149d07160ca8793002e3acc03c419580f20654581801710121ecc5664195802e0dac0e28195025607ec03c88350c822184404823923f61a843d78c01190e312c5a385a9186a02d41a78cdd0b7d07ee0ca81c500f20b641a7801710120e643e2855b10c2190411c853915fe2a5c55e8e0511f221bc439885311b609c456c845308aa16d41ea83d10a1a10dc21a8aef09b6171c57b8aab0b9603e426b83ed1139065612781c5002e08e45278399032a2a5a0e2c1fb038a498c58141c583f601e400b812b073208e45198a97069e071447c82430b11071600b880907321f1411c8a9706e614e4320855b07362bfc430838d020e1dbc43688731092236c1388ad908a611542da83d107aa10dc21a86e304d607140c4825103aa229a0fdc1fb002e08e45278375069e2a5c13ccdf513d507ee0fd824f802e01e46898b0283f7005c0fd8b0f04720dd41c38b2683f70e6400b81051606293c11c854f152e197c0488cd308ae07543c3940683df0fe444e41cb8ada47d20c6c30104a2528430191ab0ba61c120c0d02d2956064200bc017026206020adc18d00850266185825106c2091c04c40179502005c21f8a4f047e149a00bc01702b6060409a823f088d060600b8acc82b72dcc09a8b0e82b34bac8ef4017802e2a02088c6d926bd03ae29c94b3113a1b5c335823481cf05445a940e386ce536c24c40b381660a8a00bc49504f6038c7f88017073201e41a183930ede28cc5278aff020e113406b80e706ce12b457b80eb157a38141d183710dea21b4437885722ee0aec26d824b15de4f1c36c861d25b608f418b40eb80f212b457b834301d62bbc26d8afe81cf113406b810106862bfc29c8aab28a60e8c437881127f22bbc0758abd06e2093400a82790dd21bd405589a31aee2bdc24380e701da1e1418f40eb889a14e407580e5063e01d62ad86350c76056411a89a303221e04905401784f601e40718ff1002e0e644aa8a33152e293c1b9888715fe4c44436886f10e6212446d811104be197c3f6808f0112328c55e8e0500ea2bbc9e386d90c3a4d7c342847315b101d61b9931110da21240eb821f03020d1443988db10de45dc40885252992044c03a80af0f92209c0ad86210c4e05fe375824f0545056e9f086830bda056a088ca9706e604044aa83991556514c088807300ea03bc0e58abd11c20c4c1928d9104f205dc0bf80ad0bc632a200bc39900f214e4160933706ce09ec0718ff10ede28cc57b8a97149e2bfc0808373020e0e54402886d10de21cc42b917711b607ec55e8e050dea113406b80170576136c1258aef068e4f1c31a81ee83f721241ca855b020e2a5c0eb83670a721dbc12891d71b3a145c3f6844d01ca0e6c1e293c70db207ec30e82e325b50e6e15386948583038c7f8827b146604041cc807915ee2a5c5558a4f06e60b040e58abd05ca0e6c437881127f22bbc11d8aff0626197c37a8ddf1b9e13246ec42c1952e075c1b98af70202498ca298aff0736136c436887315de212446d865f24ea07ee22680e501d62a5c32f8395020e14e43b7831f0c3a05640fd868513460b042398785068e2b646ce9208863f114c22a83db086e008a0fdc8490cbe087c0ba948f072a187431a863b02b21a140218d77063e117c2ed8dbd0e55044640894cb022213cc0fd45a1952e17ec58144ad895a) (ReplayFast.packedGroup 6 0x2f40388021147e097401c8a91152a151c1858cad116a448c69b8a8b070a09442b48a9d01f6089a12ec0af044f2a6c1228440817b00842ae813b004201c405e8a9d151a122454980f98a36126a05eca3f0a8e2a341ba932d153603e41a8872718da445454880d71c521224a2f82bb119a02f43878e4700c10886511817f8a4232c2038c02100e228fc2a38135144605fc548831b048a29c20bfca23153215e442f823110f6044454d4071804201c207cca9b036229c2038c85f09124802010c071004204c454640af8a72089a010c131004201c455040898e36470c6bb4021882e01c4098802101122b3c0958a290a420e9423a865f1172236c4824089804204c4044808f89322b2a044c131025628a453b835903ae00845678521127a00e46518ab306f20e9423a865f08da22d445b88b90892212440888db15921fb410f8113022a1a1c2f486850112023c01780af0bda18840bf4021826204ac5148521127a150c07c8acb004207c41318ad106ba1cd412183a508ea197c5598a5f116a22dc45c826f06f205dc42488571022236c312861f0442087c08981150d0e02240478323005e17ac1d882bd0df21ef4636929e804304c453b825d00422b4207cc1310a8604ac51485210072051c443864f15a20e9423a8021117209bc53b88db0c3a090c07c8a5f158a17d434344a18a662044481924b11ee4fac05586a10c3a4afa24cc4df159d11b6568802114ed119e18287110c25105e0388417026204ac514443389b228ba20bc071082e119c366813115a6392c48b87e11226199c2a1847508da00e45638433159511b6569836705a2187468b4467826215741c39474882f150c038813115a6199c7258913122e1f8420b8039158e2b2c236843388664e5425b8466882f01c40988ad115a60d742908e4b1226240c48c886b0a8637b42388ac507c2216c56443f998722aca1ecc13115a50c2626c8af482cb13740d48ade80e305940388a8882cb102c0b242fd87b6181a0cec3d908a50596038812b144901c60b28071033a00e4118419d8256288c0ce823189be2a520cec4e3033a08c4549419d87321cbc2ae87c5033a22bc27183f8833b2a7429080d5153501c60b2819d153201c40958a2280e300e41a78a91152a15040388a9d072a0c6c6368a7105fa2a6a038ca950a820d3c290837708f20c6c63689cb14e22a6c038830887f3148424d8c14833b04ac0b28a2302ca067420b8a9907f20aea24aca9b08831a8c53843f984760fe220bc5210cca0e921fcca9b152a06a426e8a8e818302a406080a711e90aee54984d9152906760b2819d15321dc42ac81070e1e051c1fc8147119a03e498392d9276506760ce85210806126c60e419d8576445c05586730732157422088cd082e14e4071863b0c6a2a643e886cd0e06010c3e687610bca232c186819c888307fc9d28578882f21f454d885b15250aee330880e82cb059420582bb007204ac22042bb881604ac220840b082e0aea224c55b072a1dc408391bd089210dc06483e483db07b451b44498a721252223c6d905f1110626f8a30882f04ac2718231145d0fee0d48afa871b11c463a42bb8e5e0e642ae82bb0f8a22bc1c683b3807249421c6c2bb07321cbc2ae87c506ce0dcc40484470f1e0b0630e8c9a85770e34095840b146e28e41a885451a02246c3f288f905ee090c50f41658766105c09583730576098c0b2803905822b9c51a844115f1059620b82bb04c60e6443086d924a2218436c824307f6098c1ca8ca3062e05921fdc6410256113404f845282cb1904430810702c90aee20b825d0256526c1b983fb164220142a1865f08ea21cc8ff88db08920aea24ac6d9278e1214225918684bb0d9c36687af0f12223412e8700882f105c243c51f09074f248e444178256102c51b41ed8042288207cc147089a114c1ea80f9086e45040f68455090619c21fcd1bd0e86227c3c1930481cb039405442318ab61dc408391bd086e181c064823087670fe42ae8399082e125409583b3090d125629c864101c5121e1b9803915d62bf451c851d088311e42a094b88767105c09583b3146a151441a8039145a28c423c89c90c3a13649e38a2e882f110420b444788160e642ae85390256038c592861d100a21cc23a865f22b911061d9844102561514a4d85fa88830d9c36684410256111a227c4791391111e2a28a2d144211e447f444185a2187420dc37319350fe61fc8417881604ac51c440b869e0fee290832483cb07948a043f9876604ac2c58a36876715141a785fa871b04ac1c68a210b2a28e21c6c38d076629ec2208a8687670fec227438d8a420dcc1c68a85150e392c333885b1a2229f423881a914f10e362908373100a144c05587a51612460c1e684f90d42187481a8af4870f1f14457436b8a3e0352192c54305b311d42bd42c18a42147459d42bb8a42146c59f42af869a146c8ff42a38e1620ea131c39505f909861a685fa83ff1b4c9a341db8a72350a0c1c52b0ed21c5c2ce9415299104be1ba812480fb01f4098807d048a060c097807c83b300149b082ae839f4c1c2ba91668307293c5958a8081e306cc7ad407d80fa2b32045c3d101164822073c375239221b443791230246021409040c786ea025e29594dc80fb2aac00b807d1601022e21a8453273e0be203ec08b00fa090c09580f100fa)) (q (ReplayFast.packedGroup 6 0x60424480e10026060445780eb04be01dc11f807483970aa494086b2833f287c5318cf514ad0386075825f00ee0e440cf81290a0e089490480e0833f060400980eb096a097c03b8239115e1afc0b7c16f00b6067a0c0c22501d504461ea845281c312d435f40758a8212d426f84991692038200ec0750aa20072070cb0518da2b9a03ac81f08ea157c45b8903003a34b43518a7a803b207c584849b15a1004e12f8077047a01d42ae801d01d612d412f807701c211341da87c706ce044409580128223041c18192ed045235da009c55d076a08e43e3844d049e00741c880130676094412a825304660044978819108ea49449e381cb0fee16c43eb842b0825004e1b38391020e4bbc1a3873104524f4c6bb8013002103862ae83b50f8901d62ae80eb096a097c03b83b5047a1f1c3e2801d0a720d9c1c8844d049e038436c93c70ad614440c0807504660c5c19d93d481c31134127855b06ce0e44083811125de0d1c38a812b01c208a431d8179046a0c5a088c5390676095436f8233086a19ac10b819081d704c407540fb832235da075c12b01d603ec088826115962be457d80d515f9067e1e8920908a6464c21a85750c8905be1e8920908a610d425186450aea169c10941118aba1f1c12f8077072200e465193af07ca08e405c823d062e04448ed84cb11ba0fb41ea82a923ea114a088c4cb07aa114c9a7842a81f7157407587c70256097c03b80fb047205bc5718111146105be075825f00ee15743e380fb025608e46c182ab0d462d0a07dc44d134647ac4468669072200e426282fb0db64ebc1f283dd0852132a075c12b04be01dc07d80eb15c62b2c5188201047229fa075c0fb0aba0ea422386be81c308e4226855b0a720d9c1c894b3091e1b5c36280e101d606440088d77241a1784119833b047a0c5c0b7408980b6022207dc36704be01dc1c8855d007212b429c87c5070e038c3c5863501c24ebc1f284cb07aa11a205ec47521c639447cb40b9890a465204cd3af07c901de010807101f60b2c1488077013202e409a81ff017a22ec0cf40bd896a02f4a4a835f06120acc3848432817b294c52a8a1d1496216c8b140b98a8204d405e819f118202e426e835d04ae06a4636834084af2b7c8ee8ab4833f07fc5298a55143a1c4c5cc8a4908f606a45234099a8aa02f41228098817b13641684077896a02f407b87b707120c2c1af8135048e09148c8807703fe043c0cf8d3701be20747f0890302ee095c1d58a6c833f2b0451382bb14e9043e1378a3c80ef1edc1c48245048e04d46e0830b17fe4cdc4bf84fb0c3a043c0cf8a1f14ae01dc5314291859603ec01083ff0522113c19f824508360acc26f8903160a0eac541441b89be2c1a19fc41b04490a4607d854100e200842278291067e0fee26f8cad15cd0a4601080fb096a0b2c1fd8071026a113c22082908893294c64a8a1c87ff03ec01083ff08910b461688a4a8893113c26f8abf23ba2c1a1ffc2cb01f600842248487103e12dc23680df08ea0ffa25bc54114a62924636835d1071121e16580fb026a1104112446d89be2afa227c4df14a1112625a83fb87f64942220c4b509be2c143ae8a34817b0d7c3b880bc88370ed44574417875e0ed47f343fb8f6622ba1d8cab323ba2b4a1c2c3651b510b2e07d807100421574165813a86f3291469b8ab285971224165816d096a52620d8caf3036229f21acc55d0912404205cca390172289a1a0cab723ba2baa168cab923ba2bd2165c48909b2292a112c4b524a1044653f899315f503ee07d8245004201c407d8111149a098c11242bb86b2075c1bf81030ed222ac480890912161cac42387e304960f0c6f78112855715741d483fb0d7d098e29088ba844b04d40f6cb2b1639044607d826300e207b41de809106fe151c09188231232089401c80af0556044472594bc85573ffc37641ed826a091415580390aae015c1488533090a024428f837f0a8e048c40e834103d90aae01c855700ae22ec2908b2b16450a465a088ba84c703ec038802104c619d401c80af14a629546e8891312060eac148426381f600841318291848a28f2131c26304df1a8c5294263807251f40888888844f147414842259ffe2c220ffc51f0a4228da09ec51f0a362bca07dc1ff01f601c40108225149a04f41bf8acb103e2bec1558ae2827b151c1138acb146204f457142278d9a4cb43a58acb15fa18742278ae2844b07fc07d80710042089c0b6822484c3147c3a84225844a151c1b386cd17fe0b44631861d0e3d089e1138b890a3e120c5b8422796e220d45ff8b5b298e09845c541ff81f601c40108263007205b413781ff1192089c23a8b990af60d445c942278a420aec244822683ff09bc0ff847505760dcc26a42bb8a3e146c5c3426f86ce1b345ff82d10c3a106c52a42638072008403880fb148a09bc33982bb0aba098c15ec48902750aee15d88bb0a423ffc59842bb86ce1b34168863b0fa218d40218703259e534c3e685e50ec20c34149426f97fe098c0ffc5570e1e139c3a1848503fe227c266919b1062160a131cc5f11750976315835b0a51026e048809a81cf031c07340fb804201c407d9200844f121c5894225877a318207dc0fb02da1224a3a40fb891251f205ec6ff281623ec112850b059501ce0558512801b0d64a658073022600bc00640719512) (q (ReplayFast.packedGroup 6 0x1dc45ff9237045209fc25794b724ce474205cc25f00ee000400986d301720044095813105f203243ac81db047a03f430e845307e621fc56e8adf06922b12064c0110222097c03b8013000202e4369830505f2157409887c3047a0324072411184be01dc00080130da602e417c812b02624f1c30e80fd8222137456580fd0a59044656f82351589039653084dd14cd032611e816b04dd004612f80770026000411e80b90da60e44064801101ca2ffc226824f02de054c08886c71aee473c335946904f50446369870d0e0e1e7413d82330fee374a072c25f00ee000400986d3019208f405c8131072215740728181042e0be40a98e3f27b607bc3e140e58da61d943e18225278d032607283db01922fa2008c53307b6032400893bf096103f61c6847118a647045f540e584a203949a893af004502e605c809881c300e45718acb146202f61008a7e8003000412f8077047208fc05e812b011300e42a18475103e157c45b89031172236c324801d089a038c3f586850112437c2328f90817b04ac05e876f04be01dc08383670232000423a823d047e08e42a180131672157c45c88db01f603843d7861d1a9503ee01c80690a5a2b2a04fc6d1013d02f6000854304be01dc0f1823f047a11d405e82e302562ce42af88b7117e20443f283a3158e239451440698abe22d445b911f102203ac034819e81c729ec57488ab145903863d7897e817b0004070832d0676097c03b839101c602f409582530899038e196833b25921d2c9ea825308dd038612f807700261b4436686c1032602f4071870d134502f609885430256007204fc0e303222232034c5410abe22fc3f288b5223e0384508809d158500f627e925e8003004c12f80770722157404f81db0002463c6738dc1111a268c0c886d10ace04ac2268011241a393c034876502d6184480f400184be01dc11e825f00ee041c009809f000204c4128830526a2099c201818f232600f407d80fd04be01dc0838013013e00040c7825108060c141339351232604c401e81110d6608b405e41118026097c03b8107013e00040c7825108060c1413393512326076c098803d01f617f4664845322ce02f207dd1f704c20aa407d822b052a054a07ec6050da2054a07dccc9085500f652f8a57238229ba000c12b002603ec185809f03b6097c03b82390002095c01e855d20225254109834915f900f6186816b04720e4494780ed0132044419d832d03d60a8401e80fd08a5095e12f8077002603ec185830d013e076c0b5825704df18448ed826082d708e4664816b0fee114a130c611045a09847408ef108ca3c22130c26121d23e6c232910484c306e47b5902b08ca411212bca5f14de0d24536416b84720e44083827d050e33240b592ef0c8a114a000c25f00ee004c07d830b04720c34171809f03b60e4408386a10da21b04145828f05021d5c9778043000210bc1f6825680032d04000822b0c22098212bc55d202252541098a310eaa204a109c55d20220c2426c8377036103ee12f8077047a03ea094cad1249628a204cc391013103ee095825f00ee08e4009809f04be01dc1c8812904264a3c13780fb04ae060619d832d030109be009809f02521d92109c76504de0044906821284df076c1c880ed275e0f941378111842e220c1199469022238fa137c33b065a4f42094c25f00ee004c04f813103b62d041c8855d0d4209bc094928f0a7e4044a4a861b121621ac1fb426f84de0a44009809f03b62d0412f807700261a8404f813103b609841c881070d660a54664919908a64bbc9cf429180b212ca137c0130d82097c03b809f07221574137928f203e1d8c39685e1055109be009809f04de01a43b1426f80261a8404f813103b62d04154826194be29bca4b8a6c84af08cc10b8883001e3f7c109d281053d0606a508dc881f743543af40e38da21b043a380fa813f004c12f80770aba04c404f80e30ab605e647d822d0c59038e182825104721f0c1b3853901c608f40bc409f84be01dc11c8131002615741098bff013e0604a34826a8303097c03b93af0426113411e824f013e04ac0098bff16821dc411c81310722041c2ae825705c648dc11492b324ce09fc218804107ca060212bc01317fe113412f80770722095c008936d241a0a7c82f86d122ce08ca12bcbff0e1e130c334939f0ec1027e12f8077042611340098bff047204c4095823d08a64ebc664809f04ae00440448261085e1d643e7426199922d042ae9133053e0b8c808949500ea1a6c53f425787221f4426183e507ba0642129d3d127a506060c08add158a1a6c53c42138aba04c43e1853901c6084c30e8252844b1b341b381790ec20cec12a902d0e5a1784119421384be01dc11e855d02621f0c29c80e30c6a0d9c11c801304261d643e6825502f1084e2ae825f00ee0e44009823902621f0c29c80e3047a08943668367025610bc218880b09d23324119833b1ba60a8417180ab20220e8c109886d09b20c2488f8c39157108962ae81310f8614e4071863b0c6a187400987d1008608943ac93b304a71384a69823586ee326a112c55d02621f0c29c80e30c6a18ec00987d100861c0c12f8077072208f43668367047205e419d8761042f17e471f85d70465084e57e8a310a420f2a0c0c4dd0f1903ae53a8c39150d03861fc8ad280eb136426e8ad48027) (ReplayFast.packedGroup 6 0x89c00a40b9800200542a380b901c22a94557835118d9038605c8225002a0d2c10040b981c2005400080b9154a14742c780bc8173005400e80390696067c57184d915c2080405c81f7049b137c573419f84661474284801481c300542a3819f01c208940008071154a2abc1a8829481c3067c00a85470522151c1a5822501c1067e00a8039033e2a54113824c840308cc5ca419f802a00040cf8071044e2a920cfc015033e05b4548419f8696005400e854709be48140cf81f709b2089c549419f8a3a0a5454c401d802a000400e8aeb15a62ac428e834b0b19007600a801d0c2a2b1a00ec001003a2a94071c34b2235007630a8015802a04d40718039149a150400a82450039038e0988015800200e400a8a49149a2914520854101c628fc65688bf0fca40340adc23d1475038e00a8039149a292428e8001148229141a582a0802b04ac00a40a5850e2bf200ac55d027600040528015154228945528201017b08e45394015802a2b1c12b8a290a82244204ec23914ed005601c8239002a28c405e824c802b08e404e815b04ca29ec00a8ae901c6164c48582f10fc608f40cf401584ca113406b82330a8202e42af84df116e2b9c408801484cb02742a0875b195a0c6c45f8a850fca159453a926309be2a0a0adc239013a12742a08cad116e22fc40887e519ea2a1c1bb823d1fd2295a04ec541069602e45168a2108f21d6c26f91ff013a28dc51a83711472498c51340e9a01a29b2052c17b014a03a45638a77151a099451440e9814a00e41a582ab01d22a54349824c81d30d2c15580a50172150406580e186e608cc8ff4015a4c61ebc4d186e9002a03a2065ca91063629c2052c00101962b1c12b8a8d0a821c4c3ad8ad315a2029424c40cb848602e4000803906960aac134855b072a032c54a824d14ce0dcc22c8479024a0bc457d8aed014a14d418c815b084a428a065c34b0002150407080a505160a441b983a10a2621bc439883d08f2251c5748a632306032c1e640e18002038414b91fc855702e401c8a2d1462288c150c541052b11e42bd428b85160a46548828f8eb62a6a145c34b0af50a1e01c8a950e260932134c34b04d10a065168a230e2628e2134c0b90a8608cc2bd84271539077653f8a87179e2a0a0dfca911446212c5384193916a447c0c98e4b15a628e41408b08832722fc3f288b70d222a345118a9d03262a6a0bdc07700422902065c67f0c3e1da408093ef04d209cc3e981bd037e0774024817b01950a061b9827f86aa22dca1188be84fb22ec60342778f3a1342137c54706ea16ba133d41922724dd2130c8bb0cbe093e278824e84af00e456542538a660c7a0c6c35f0319093e2a78330849b00e45714235806e1f52119c47500f1089640f807880ef097c03b413f8a6e04fa084c5210949020e27d860e8103148c44c401f8212007a001c0830006020210bc5f316f1084e32f86ee81e70b9c07941f786da19da0b4c2f102d1074e1b693570c6a074a0c1c371030507d6290809c83df0efc45b41eb870218ba0f4d123223e12ec9e54183869e09340c140df85ca037a0f1c8d50e42193c0edc3e709a50756179834b049a1cac0ea81db0c9e1a1434381f703ea1cf413b41db872647a411986e902ea0ae20ecc38f05c1072e0a881d883274fbc4634191a2f2044a0c7c52110d1060e172818283031374565416f869a0e72058c35b0161056e57c85f314cd052e17b85928233094464841118fa21c3c2618e2d0321037e06f841481fb151c464409f8d82027a008c7c713450006008800081d7294437a8a4281d32adc5138cf514e902be52684dd148d0226231845680d30e2c0cb8836803b292450e831b1479000600080af01120074034835901d212241ba81b10a36537426c8a7e81d3022424480af292a01a6044801d000201a412f807701d203240578001003a022424480eb0a3e151c3518a7706a2052a075ca8515a22bcc1a680e58a3611d45ca4001815e000408740af84be01dc0008069047e02bc044932d01ca00e4a6380eb02210396366874b020a0d9c1c58251060a0a6c97785b301c903ae01c80fd023232b445a88bf223e1f946a480eb14fd046601c834115c504465248a45147a295428e847901390396133830504a21b341b3815b1b9102be0348bff015e0394088848902de0dd42a38119150e2bd423a82ae8233470408c8a7c82df2b4c0b5cac90233146c6584111800203ea07ec3b1159503ee5228a3d23822952072c069015e000490040898002157404440e18a820fea034c01d00d200042ae813b09120eca064c37506f62aca034c00104be01dc2ae8069091208fc09d406984be01dc9d780010aba01a411f813b06ca38a46d481c9032e132c928883f11a101a6928825f00ee1574000801d027638a403480c907264ffc11e822d062e072c46e40c9803a0e9c37691c128e901a62ae800100d21224044c01d027501a612f807724a21574034823f0f8901a6256823f0f8d007612f823f00ed004e2ba857703d1004612f823900ed000612f80770472004c0008131002204ac00e808906ce19da00ec011025602e412f8077047a004c09880e10a820074182847500d1007612f8077047a00040958011026202e4070854108ea007407d82510e6102e6290851d1459004612f8077002604c400086d30722041c2ae80110172))))) (q (q (q (ReplayFast.packedGroup 6 0x21ac028847501dd01462ad81070ee212148de8353086a10dc17d82fd1aee4c1427f85db00a103be51885431bd9032e062801501420044095855b020e00e43b880a714522b2c2a184750a4246f42af8437116e0bf440892070156238a062c0a100720314179812b031e521a062c4e31591028601c855d0276137c06582f3002a1dc408280c501de29342ab88690a36292c8de80a1111103be23a80ee81e74824050c437014103be008836d002a36a4077856b10ca21d4435887311b621bc429917705e6151c1a5841501ae21b41ba81030abe13cc0b680f3275e01ec070813f0aae4aa438c8894827f005453f86bf1576482428381d481c315cc0cb80e081e70054118855725521c7438c81c704f503be2a3886509c621cc46d886f10a645dc436918505e60d2c20a80d706ea040c53e8aed0aae11d4434843d09e213cc54981d503c62ae2062c01106da00546d480ab09be032c1a5886104721a840778a4d147e155c2a184750af603cc28d8a4314961c84062848511521342077c011002a2184350864106da08e46d480ab0196097c432886f10a616fc27184530e4a38ec2da8ab907361b8a065c011002a00e452280cb14ee137c56580ef145214842718ac916560e9454688b71022481c05584aa81df155c00a801104be00e43b8810506da2cac23a8a8d01de46f42b58435112a0bec2c086c326be482c1eb8ac5062603fc3ed40ef807251d2070d1350d920762065ca4504722a3423a826081434e941e880a100f50046070851f0022032c1b480151b5202ac0778877025629440b68239153103be28f8039159e03749ba40cb81c2147c00a813f019607b457c8a3528522bc443d8adb0a8611c42af87dd04fe29441b880ef157d07b607085cf027f005401c826514510386008891f160a00e45688373283221bc40880e1002a00740958afb03fe28dc12b81ed240d004609f80110d462a0a008c13f0a3e004401c855d09be1aac11986230ca204ac52688a1148508ce09f8183807205663518a76827f0044095803915a22c14179834b0022294c2a3841501ae00540708a9b275e2c142718af304be137c2728afb15ba155c24284d122ca1a6409f40e1807205645684011807215740ff8183145208cc51a8a3701c228c435582f300221c843268a26830700e4080817304d2005400e826508d62a0c11d8183157d09a62ae803902e60044374869115a22c1400e8afb089a328c06b8ac1115a21643194265a8522b3c56484df09ca2b2c43d8ac4847703bc57c41ed89ca02ac9d28adc82e700e490040e181c228a201cc23f007102e60008a730d462aba02bca7f0d462bea01cc23b0f6600e40108071002a01dc4048a731656290201cc23b0072015c11d87b3002a04d44048a1d14462cac5104057826208ec02b94550cea1484086825f0f660d8400a82471be20f3c29c878f28ae160438686b50c3a161432792d902e607b426c8a4b11762a4a02bc23b00ae00e62b7803880af08ec00a80570aae1ecc40480b914fe29345958a948173113c29088bb017108ee12281310475095e582824d89c62bca11dc13503fe043c2a388bb15360f04538423389be28d2113cf951eae12fc7c241fd816a29920f6ca9503da07f4183904d14cd07f65338a7f03ae0d540a881fd108621241a28aba83db07b458641c78c7618d417d41939a6e27ac54540d98e36268a05ed20907a210d40e384fe803b04ac00e80210002289406c8aaf0d4602f206cc01d000203640988aa081b300740108001002a14841d2849b117e2ac43f28343155a3fbc11e8a5a803b04ac0c9801d09b204c4564401d844e064c00e83570a3e150400a8475074a036445b861d1022240c925877b01561a849e083d1026213745624227844e064e00e8193037e08cc00e41bf8d4606fa0c9c01d032608ce28f82258ece0e920c9c01d06ae147c2a082d9144502760958225032604c400e86a30139089e0988a288327007428f87770262064c1d24225803a1504112851f0d46126c35d42258a3e0e643bb819307ed0076095801d014e07fc51b83a5117e1f940ee80e988162a6c11e80e883bb04c456840a78ab6041c25a80150a7207741a1823b0f5e35fc446858727320f14053844c83bb00542b784b50932137c92886bf146a14841d288b710220f8c88b40a585e60e8a00ec12b026200740528ad1161207fc24d40a5802a029426e830903ba2b7a100c23d14dd029600a84b509ba0294a4c8ac503bb1b2c17c40a5869602940fa81dc80e701cc69040a58a8202940fac521093507768e081bf84722882052c5fb14450076065841b096a15743e280151012007424c80a508ea07d20cfc481148905661a58b0514a6024413740e1943a28dc3258a34819712d400a844124a1029651c8bcf146900760ee8a76802b029400e8015047e2a4200ac039044a22ec00a40a5800200e400e80150a8e02945578c6d026a1522052c01d047e00e400a8547044e0a3a01cc01d047e007401c87b3026a00541228233037e02447cb4039803a08fc00e803901c2515400a8547026a091414080cb014a0b1c57540a58e261364570403980720292070c24d002a089c05cc4df1531007600a85470236007400080b9158e095c5508cad0eb622d4568912306f20384546823914ee0c6c514819f0f5e05620cfc0b90932095a070c0b9158e) (ReplayFast.packedGroup 6 0x14600f8057026a2b4428f812b004332c4522401f80ae007c8e0801b003e000411c805701c629ca00fc01502560db400f805100ae151409a8a4515960e0c01091fb196211d48dc865b0c6a13c448b8e4110061f8406b81da80a3015c09a801b003a01dc0288a4514a60ddc28f94dd047228f2028c07700ae005400d807100a208e404584dd06922b72028c07700ae04d40288ad080ef007402b8135003608e403b8a45238228f203bc05700e2007c1c1836d058247ea038c057003608e409a807109b20e0c53e81e90e2d01c600e802080af04d40088ad3025629541ba80571612147c03894dd150d01c611c801a80af04d40088ad30036015c57e812b14aa0dd42a3800115620d2c00a801f06da08e45438475262247fc439851b11b62bd407991fb15be187434485f50401015e008813515a6006c00e8a5506ea015c584851f29ba1aea02bc01100022ac409a8ad3003a29541ba801b003e0db411c85c1150e02ac988886f22ee214c26c8af523f6187411e816914dd007e008801f026a000402b8aaf15622ab41b58aa080af04ac09a805700e22944567837d160901c609a805700e201dc03d8377285e387c436407b826a005456580f309ca2b1203bc13d28ea0354126407189be2b3c1a48b0480af04d40088b09160e2b4c325812b14a9007e00d8011003e04d40008ab104722a848e08a72803f0db429e801b0022157400a93af026a36a411c812b01fa007c038807b0f8a33149ab81d3094e187403b805706ee0054a0c886d223e4d34374846908a2141c44f87fc80ef29141c18c9a80e3007c008813504be15743e28cc5271a4cec33691f280af4704541402182d6291200fc011002a2c1c2718af509be2bf407994bc8037006c098801b0042007c546834b0022446c54e401f80e2007a01cca3727f22bca00fc01b0042015c00f807700ae151400d8039004101de12f8a291c960054290891303d62044562920701564ff41dd405780ae00441ec801a80af0054008801b0042015c00f8a3928522bd4299837304ce2c1c03b816515f901de00d802106ae097c0088485077e21bc9ce8819073d015e00f801b0042004400a8b091472015c0388ad306e6144c04e80ab15fa01d69d28501297901c6098801a80af004400f8a390036008457a80b502622b4c1b98512803f04ac00dc01b147e006c00f807714820e0402b8a1d0a4220ca02bc545026a291401cc34b0bf5007e00f801b803600e4028c51f196100e600d8039153608840388547002a04d4546834b00a22a4c32d91c1225e29c4179942b1531014609a80f91519006e00d803984c63ffc01c8047802228e201ccfff026a05b4008865f04fa11d4127401f8022295200dc0111539006641f84d08023000400d8011017208e400c401b8032006c00f8475002a0d0c0088a250a42150c2af88bf0fca0e8c11e8296803f00440958a41003200541a18011155a0db400c80150472006c23a8539002229cc1a68d49172a21b428d9123154e445426f856b01ae2aa419c8557008e4aa200dc03900222a8200cc01102f60044038816d002200e403b8aa080230144008851f044a006c0088019037d004600d8051002200541a1801e8037014400d8015003a015c03a9429014214cc28f840b152a02960f783a48143102c549407580ae147c02880190906288a02bc01b003a014400c801100ae007c443840b1529015e5188887146d014600c80391452006c2ad8011002a0074565870f028e221c56894291592139c43d848501da218a00fc01903fe28dc9e480e8803705cc00cc12b00321ddc00a80510022028400f801b00ae08e403a401f8032147c3bb8051003e08e40878375014a06c200fc51f0696007c1928a3e803f147c1ba801f014b1ac48c140a18032147c3bb801500a2029405082390116043c1ba94dd09ba29e2050c0190eee0294050810f077a1252050c5410a3e01441a580a105b228fa050c0150a7615f405f945d0022150402883750e4e064c090871101ae018405382e305ba02840cd863904f5029e28f834b27924e82052c01909b21ddc0288a4b014a08e400fc16d1525006600a8051002200640fb812b0036294c57d816d153608e426e808b15b90066095801900a20d2c00f801500a2004412f87af06da0d0c0e0870d00ea155c0534075949a05b454a401f94a611d409e8b94803312d40629495003a1504028801909b20d2c52580df1571006612f80150b82006400887af06da07042bf853b22fe0d0c25a8771071e477c00f807523864b6421640c58a820054028834b0022344c23a813d0af6247a052c375036102861c782da80a304ac028401b8e1e155c0828771090a46f42668435086e227c00d807b0bb62db46d4405180720284052815900a1029601c80a500722b44050c01101421c3c2ab825f06da029e44783b70919028609580a10306028401c80a5948a0ef411c8a8c8143004405081f700a1028601c949880a300e4568401180a2004412f8039159e028451a852110d20b5c07f8a51014e08ea050c05100722b3c1a580150022097c095836d1b52294405581030a8e0dd4050856b08ea05b454c93af00f608e45418d4923fe21b443784f32246214c88a80d701c204b418980ff04ea1cac0f98f34814304ac5288039159e039457840518022028406280cb002a04ac05380a510ea)) (q (ReplayFast.packedGroup 6 0x1f4121824503e2032c0258f6b040a03bc3c381ff1f01012e7c684090096009c12f816d27ae1ce20b6c1ab03723de47cd91c50d4a48b2077c07d0486091436788c5072a03661c2813a80bb08e4050824500ea032c02e845f1de1017622f82450472028406582a71bce01f41218e0f01b204ec71484890a7603bc8e2805d03ce1e1a077cf3f004e10e40f8806d00fe1fd43f4823920da03bc10592d90c22111487440ef9e7e379c2298455261e10d41fe8671267217440d990e881b3383c050877100fa090c11c824513460e54226932f0bb2131c1678d6b03fe4282065d3dd0bb619c430b84550a76036409d4093814201f41b18017048608e412281f1111a43ec7a58fa11e1201d409d806d004e10e40f28da900fe07243f9845f21da4ab402d90851fe603bc04980e901c60fac07040a180fa0d8c00b82430472091411b86730f86099c7d08f090196028403a813b1b5203bc84292ad1c7103be0d781ab21860a3482240a1848a005c11c8673046e1f0c7d08267014202d422f80ef21d902861228239002e099c33982370f863e8422f90ed01de074c9d380a081df091411c8243002e099c33982370f863e840658f091caa3d2c03e92ad210a05dc0d581b3208a09a4105820507e6442428c84530886071a065c0e301de038406584610639026e071816d02d602d404d817a852b379c03b922c85230934147cbb3173e2f0c1f58b50851706b47564287969e2e747ff8bb685030e3c0c488370bed09fe18b8787063109f651f8a5101d62f3452141bb8372425a0dbc1b71d4a06ec81141b7836e06d4773403b8076427a13cc38f066d09de5658a4d1462008454a42758972018a137ca3b143e29640108a5e82cf059c11a40af8a461e6a053c0a7015d01c61a8807084d308dc339910483034424882867f21f5026e04d816882cb11a48e98430814f072c01081d2813306040b280a707d60262133c7c3046e19cc87d42658f720b32131c62b03b9098600b812c84af0c343b1424f88e64f8c46b9112849b04cc08d41f58cb619cc260808e821f005c0874159847e0752093c8d927d5012e022804b1f1903f608786a901f9020600b8173024e04b4179815903ea04ac24481e903520dd404041f583ea05cc09e8017025a090c0ee852b29ba0dcc11e81d4847727ac05a4001800237aa11bc001283d01f6000807c802f000400b409580020252119c001100108c60008dd6844b0004a3142218002320a0ffc001205d07de00091d883eb00042c441f380022e3a0f7c00116d507b60008c0083d7000421d41e98002293a0f1c001134907760008a8083b700045ee41d980022d820eac001152d074e0008c18839700045a241c7800231120e0c001187506fe0008c80836300045c241a980022bba0cdc00118b9065e0008c1283230004642418f8002321a0c1c00117e906060008b7682ff0004587417b80022dca0b9c001159905b600089da82d7000463241698002316a0b2c00118a905660008aaa828f000455e413f80022c0a09ec001146504b60008b00824f000457f411b80022b62087c00117f104260008b5c820f00045f240ff80022fca07ec00117ed03e60008a6881e700045ea40ef80022e82076c001173503a60008b5281cb00045d740e380022ed2070c00117b1037e0008b2c81bb00045a340d580022cf2065c00117b503160008b18817f00045e440b980022f5a05bc001164d02d60008c04815f00045c640a7800231da052c001191102860008c1a813b00045fd40998002302a047c3e908e6438200cc721003101ee38e8ea680f31dcc3ba804280eb000403c40738f6a01cc03a407780021e6403c40758726049a039c7ef120d01c623b88f280af02dc09040479c761ea2010c375069e09e200fc6a10e6633443a090b2803b46e448d87e516d1006e2ab8276802b1c2c33c40118a96040c3b4852308fd000600080150262004200ac01b002a29040bf801c8023005400e80110a42126c550401d802a007c512401180222ac200dc0111562005602380210a42005402b85330352029400d854300e2007426e847b0b7a042453f8237030100760388ad7003a05fc05740718022534202bc047004250a40088af50a42006c351849b14fa08dc5644021808e00842908011161232c424d81dd14a5011e01080710022007c51c85450a3e006c0238057145616f45108237093628a202bc3570a3e005406e83e0808f147c00f8a2f01ba33ba010c01b047e011c01081f500e5008601080470a8a007c514852106aa01d402b8077159614040558475032101de290801f0776044c407911f27e62aca02bc01d00ad01d6a3a808f09260c4c07f80150872007c00d8211002215743e2813b02363e0404c802507b63cdc8498ed900da1064022880d07910086010807303ea011a010c073008e01d403b86cb0a42008400a84dd05f22b1203bc521093200865658ca3004101d600f855d00ee4042039c047003608e400f8a29003e1242023c01500f6011c03980470a4200445698ac315fa15944378811240e4fe4055807515e901ee023807300222b4c57e8ca305ae2952039c0150022137c00e84dd06122b4c5838a5515be1b2c1ba807280ef328c09d4071803e28da023c01f008d015e52291dd156501460d381ca803f015c028801f003601c428f91c10c3101c6028849b00ad) (q (ReplayFast.packedGroup 6 0x64025800f01a6028406dd22d02d9034e31f82668143090c05040a3848600147548141014317541f986030c7e114a02cc52f087207c42f38025005241346bd80cb06320c5c12f81ad0de205042318ead1bce00d61288673054e176c1c78218805310e401480050282118c75680339bce0a9c9ee85db09da1152014c5990c863994014921b02ae00d412f80cf1cc100a62e1804f104e44c40c38091147500961fe81f1008a00940148599030900a61fe843903e200142cb802f1e4a3c8c1e983d50052117c793402983e210e40178cd50a5e00cc01484631e3a3cbc051830f054e176c40b804280674b4479793dd0cfe3cb2017c04500da009c1938738804b179c06581b90366117c05084630cfe036c800400f887207c43048059001e05240f3904d06320c5c12f82a501e205740128045037206cc0698f22804b06b474f8e6300da062c03f8025006600bc7518e83261e3f7c944418b8b86013c3f991310316024410b41ad835a39940368031105648c20aec1b71cd63aa4036803100fe1fe4417815d08c6167c77e80dba7ba036a0dbc045034a3cac069c06d004e034a0d2c045035600ac799806d01a7034c03f40f181e239ec7b981ab1ec903c60788e71035a39ba078c1b901e1059620f841d1cf50526239800e828f086c0c5400f8c1210e40f880050196079c0fd80e3001e166432184231cd1003e21c81f11e82190c2c8859f0b464c3c87790f3001e1904a3f91a281c739e42118f8e80b310e40f8860900b2038c0658147029205940d5845f1ee5059622f8f64829306e40d98164828f050407781ad08be39c202cc60900b2032c05082890281028605090630356408a050c1b903663fe2025c0470a5e10e40998137048608e412281f1255a071c050804b0aaa2d54134860900b206dc80581bb1d950166304805880974ab4134852f038e1824956843903e2012c02cc1ed043a107c0f3404b8c124ab40258059028e107c0dc805521cd051e0a38e76814308e4023852f038e04cc09b8243048a052413580a10aaa18240d28b551efa117c00281b9036a428a0d2c1a5038a13d20d2c45f08ba39f2050c2450472090c0238137026605241358609255a19cc02581a5014219cc02a845f1cf9012e33984f5009601520d2c609255a016422f81a484d74ab41344149a55a0524134c42f23564c0c133c3d324f908ee8108004838f36942ee86710c2e11520cad29d1e823e3c032806d064d0526956843903e21824071c1e70292102402540198872011c0998137048608e412281f100ba182400c92ad01c606540f381c7043a05260a482379cf2101c73d4149829210147794149880e00140a48e68843b3b9c7338e7702923a920e3c1c7083e07b600290dd1f0a052479c41c7838e10242078f8e83cf2c5c5a88bb300422e7a0e3c45f000a21e423290f0832b038c9568609032a13d400281c7037243742328f8e838f4ab477281c588ca39e20cac0e3255a182402c8195034a070673e845d1ced06960dc8f9908ba3e1a0cac0e3255a18240b681b9036a117c6ff90971bfa439c18c8317057e0b0c1b18347040e19ec872416d88be051e2318eea81c70a9c6d285dd04f5016695681410c124ab40ca805901c6117c7be8f53052623c2071d2ad036e402c1fa82930a062b5a02cd2ad034a3df422f81b720150066121804700ba18240f2852f0472091402c904d1af60c6418b85110c2215843df827f0736081c0f3827b08aa222c2ba850d00320a0426080cb01c605040a38ff902cb117c7ad414783663d9422f902282833a9422f8e6e81c7038c07781ad1ce2117c75c40ef9cf6117c77340e3835606e47b9845f20c5032e00294bb28b63aea050c04b083e10742028ee6813303dc02f806080bb0f440b282f880b3011c11c82450266090c09b826e808f005c1218239048a0284023864f01961f1c04c81ff00b2005c226826b246e35dc8f5842f00ba012c20f8ece8197011c32780a1002e08e4122888d00b30164049c12d02e60fac0ea40598cbe0762023c0a100fa0d8c00b8243048a011c3e38093013207fc02c8f431f26429c77a92370eb201d409d90f1087204346d48423051a13d41624099814209149e7807d0f0e18b41038e3b00e90166121824503fe024c02380a100fa0d8c11c809900ea079402c4099802e113491b8d7723d63dfc22f909a80b307fc00b87c7027636a40e48099255a0164071845f1fd6032c84d40e39efe3d64065c74f0461026606580b501c605ec0e0809111d5024e1228017008e1f1c050807d048608e43d084670126026406580b501c605ec0e0823b01220bfa065c017025a07541f581e8813301f4233844d01ae05cc0ff83a303da21b4424885703aa03e40a38177056e0c8c10e4093848a4f3c03a84390486091403e8017008e1f1c11c80a10f42119c0ff87a327ea1e743b8836303e2024c9838671098e18340f38d6b041e412c7668f7b1e6a42ac8528285028201b401385cd215201fc2cd868d0ff21f02049c239048a17442ed842f0096017600b824d0131012e0e28423081a4372023c0a100fa0d8c11c80931bce012c710807500ba09441c787871c6e081c3fd804680bb3be47a280271f2e01b40f8843900fe1fe44178e2100fa097c1218239048a07fc8e290ad01de00146af8154809701d402e8e811e36346411c8de70142) (ReplayFast.packedGroup 6 0x34c013803b019e001c21c813303e2006401a87490ea6158c283855323020fcc025806500b201140d080631f5e3f5401581b51a0d018e22f80631f4612f47e740658ce6019a022c05900da00c40da802f1e3d00d600c80030bf202f40238137047201dc33986f70f9a0914121852f01a6009c01d80cf00f204cc01a80450ac2019419d833d04b21a74474806f0656112c107406f9f6e3a240188fa880cb000c1228239008e04cc03b80d30bf201e433986f7048614bc3e68027006a1d3405e81370076033c003843903e21a7c245850d23020fcc025806500cf3a3413a8e9080cb016403685a3036a100202cc45f1f85012e7d58e8b1f82019c790403b86c60954360829a8033091412180470a5e000c069823900ee19cc37b87cd004e1a2c2fc80bd00f2001c3978133026e07c400c80450e921d4c34b85630a0e142c2a98e3b23021874103820d07e60d1c1cb82a50d8200ec0d080591de240ac018804b20910166032806d0062012c02c84b920a901b622f800480cb19cc232804988be3bd201dc67300760124032823a809319cc7778eeb00923a62032c3bb00ca09b4558845f21f1019676b82411d2d00ee339803b0476012c23290c104823f9202cc67300c60254860403b8076012c815403b8ce6426c01d8062809706d41368a5a808b091412180470a5e000c069823900ee19cc37b87cd004e1a2c2fc8079000e1cbc21c8133026e07c401a85610e9a096c02282a50cf214348c083f30096068402c80651e7a409c84e8067836a00ba032c06508be43f2032c24108be3fb202cceed1d360904785404b80963bb422f8ef68097012c018800508be409a025d07308be41a2022c6730dee1f34474804507e60f54a258098808b417480e80311dc100d629785630ebe142c71d8315022e081c10694c0804f1d5c01340198d161cbc3508019004f1d6465e85630a0a373400a831080330064011c6a101560a7c339849f17c22a4c32f90128033168c19a8273105a239c24f86b8800f011c001872f0a5e04cc09b8243047209140038019255a0fcc2ea800f08a6460405e863907fa1434283868b0ac61d643a687531b9a033c0118035008a009c7af80311ed901167a680311e9d00d67b480311eed009e61287d904e63d72011ce751ce639fc6128e6c8033091411c8243008e04dc0998003000e006403b845325b204cc2148ce5006a39e473e8e750822015200cc239008e000c03b86730032070473c40198472090c0238003048a04dc09980070b5601dc33986f7095207942978019004e17e41ea87cd0d160114385874d0e0623a41cb80f70ac6017c71d8023040e0834a1940458ce61cbc01a88e903420a9498980451f163e247aa8049897a018a022c673008a3e7c1208f58808b018c22e8226806b19cc03f803100920012018c1ab04dd009e33982910c0a01542eb81e08033103420f8f84801f0fcc5d58452800f10e40f8800f000a39e478a8f8f005606e42cc860b2436001c41782df01c60192007c52f087207c400792ad038e00640e08031004e11747cc4027804e06e481040278c02009a018cf871ec23c4c0dc80588033006421084091f0d006611b8e76801f0594078843903e2009c0078e711ee60164788400f81e21cbc0f88019001d009e7b2867d1ece3dac3da8672803310e40f8802b0386019c3f491b1116601147c1933d07a20a3a007ce6f1cbe042c73d40038872011c0998137048608e412281f10032012c00780d3006a000c7388e6f1cbe00c401380f11cf6166445985c30c16209c003806f22624cd40c382a529aa0c5c5a68e72804f39e412180a1245a0702001c035048a08e41218047026e04cc00c804b001e0ff421c81f1004e001494e8f711e2a06ac03387e90fea46c400181551166097c0fe8f8f03a2033c8188fc2804f00d402382450472090c09b81330032012c00780d307fa10e40f8806d0142180c91685bb0ba6009c02481ab00ff206c7b7402780fe009c024d01b1ec1009e01383fd00923e246838f9e809311747b7804900ce1f9c89892f680ff3c4c22e8f1880db03c4022806d1e223c3c033802b023901b601380591eb6012439c87e90fce1fd4898807f0b8a01bc32f8cd31475016601385991166182c417800705be1ce2022cf731e2e3d9403380270fd21fd48d8800302aa07f412f80cf1ea100d602382450472090c09b81330032012c00780d307fa10e40f88059006a01b4022842f245a117c06d802b014600bc79892d11e75036e2319024814706ac2319066808b0114002929d0146180c91680db03564184232907081b701943f491b1243605542d1825f03a240c49c690a880db00d402282450472090c023813702660064025800f00b20ff421c81f1014201b4051c0cb032901b6297803303e20ff421c806d1ffa3ccc0d2802e80db118c027cf47207606ac0174035848a08e41218047026e04cc00c804b001e016421c81f1014600d402780a11de639ac32184630b3e3bf49ee8efa809f034c02780db01dd013e0278ef2806b011c1228239048604dc09980190096003c069803501960284027d22d1dca119477a4035848a08e41218047026e04cc00c804b001e016405180d3087207c40a080ef197639ac75e8cb9209a01b4018804f06320c5c03f82a5006a1fcc77e91310b92051a0a0c2450472090c02381370266)))) (q (q (ReplayFast.packedGroup 6 0x3e2014c01908e600a2021c04b0cea002c021813a809f013c8e740438cea01d42ab870f0ee2041429d805500ae1f444148435260a0fc402188ef02c6012202bc0750096030c96780170aae1c3c3d68de7261e114c00181ce80ab14ec0828771039210dc414404fa5521214467404b8aae1c3c3da82b50a1e012c0418562809703d4194833311a61ed433a870f00920c3412b81cd053101260018248808f2b2456584db159d01060fd8431003100fe005813a807701f4123823f02b2000c00580b901da03a433a86a506fe03cc08f80e48043297401082eb159d008617b82ef1565006600c8ac50272046a00cc11b003200843d8824d007e2a3c03a8a4710122cac53c4021808228ac126804706e6008404b800300750086126802116f5011e126803f16be01045158c0d13620ab4022c375012e21b44379123006d010609b811a807f006408d8047008a04dc51583750e7e010201dcb59007600fa023c019023604dc023403f807e046a023c3930236011c3738a78808f28ac56e824d047200ec5ac40378a9e0dd402b8d5280332b7c01b91c1021a09341cc8019047229e201bc0370235011608d8133148d010604b8adc807f04dc58d403b818e29e201bc137145500d6099800a8067005c0e9807d02b2000c24480b503b602dc00580c703b100c6295834f0742460c43786a1102225140af402f86a20d6c083402d8a62005a015c0e101da03144c980be8053192411090a4802b1dac3b480a4801f18ec0b8400b80160984007852b002a0dcc013c003004b53740ee4015802a075200fc37303ae09c447e4015802a000c0ee401584c20054005801f0a5653741bb813e803f002c09580152382037200ac0150472077200ac07d0016098431583510262003c29588ab0b262214a6e890905c602040558321108e027c9bc829e801f04ac09e400b826205ca001c00300e9002632e93711c8241f40428912800f49a400390b70cfe42c2003d269000e19f485740078cf649a2001c009000e011c29780030416115421a851508a616e412192731c7608241028133026e08e4122800b170609bc00c93b3008622743e882551b1e1efc1b7800f0f3e09fc891820301ae005454689eb1489005600a886f0892153c0904019958a2a3c52380211455002e00480470006082c22985b9048649cc099813704720914297820b08aa10d428a8e3b0412081401b81e504de00640b38d8f068e010c12880f7003e067c24b800a803f4fd402f80330bbe1eb2005c00b10da448c88f801e803309dc137852f06de003c891911f1092215c00c801fa3721db200cc787032628fc521865f05d205dc10f8a5101d60c8c068400f86de09bc297886d1202002c1b7826f0ac61cfc3da879f002a28a45688acf11ee09fc00f400b833e00541d084a9069e0d4451b4009800e011c29780030416115421a85150a1a114c2dc824324e638ec0998137047209141f980092356180c2e993050016218439f803f050a08d41b7839705ba035c1378277001e21b40cf80159fde0e841a78a34801f448c88f8d3523722952005c0470a5e000c1058e3b08a6090c11c813308aa143421a8007001218242b183f30b72180c2e9930500ba16048d5851524e608241028137048a1b743df92190f0e09fc199829d015609bc13b827d03262074891881110da04a47f782ad12e100262dc927300161814004856280171f342b182550d823f62003c243008e04cc09b8239048a09bc12180030416114c93983fd25721444023852f08aa10d471d820503ca04cc09b8239048a002c003816501c5002e1fe92b90a1a49cc09986090e6e0fcc03b903f004e002c26680c1237e017c13b83fd03ea1bf4047400787fa14549398007001e1e1c13f85f508e6428c7798b4d035e02448378a9926ee43d2007c7bf0ce60b4c0c090f70cf6440a003d2b90a2a16e4939800b296e0ba414682830ec2045c1cb4003808e04cc1218239048a07c40018007001e005421c87990ce600642fa8473019613d4956846521b900663398031050e00d42f78473000a190c7a14015801e001c0238003095204cc09b82430472091400a8291003215543da82b5042a184200cc01901222dec5b793a716f900666018c0f166a446a00ac52f087207c41748673085e10c495683d1002a032c2318029004a0062014cefd009e41e200cc28b1d810056339852f087207c40188015004a00a200acefd005e3d1a007c007008e000c25482430472091400783fd0029003e01585e7026640fc00780270ae200640168287006b00d45a5824f16ad00d60188473012205845d140318426024432d8ba2805b00c401640238c0a4f6c011403188c61f5c3ac887e805b00b40028ead08124092016c02d1dd6101477a402d8356419c204907080330064148402b852a19ca00cc57100aa0062013c5d719ca1814011c5ab08a5006600c80230356419c22f907080470124775401980da409200ac04700061cbc2978439026604dc1218239048a07c403b80d30bf219cc05e86f70f9a009c01d80cf00320f1c8c084290082143428392ad0ac61d343a9825b002a018402d83ef005600b40119015208e46347ed402d8b4a07aa015c02b1d1e3a0c74386571d0900ae016802b04663ec2015c1c3006206d47da4019800617e405e8047026e08e403b86730dee1f3412282430a5e) (ReplayFast.packedGroup 6 0x204400c8ad3069a01d409f852f12ca077c2f9861d0c4e18843c893c70d422bd43a285250de60ac405981128047002c03a401f80322b4c17182f305ee0bb45588a6f02322b0a00cc139027d005e8e08a28801f00540188075002e12a40078a730f72503c0248aa100e60d3488d8ab0801f01d400b87b9281e12a40078a57002a297c00c8049004604dc0398a65143e29bc9fc914b0345003e00a8075002e1ee4a078031009204cc0398137004a0bc41a5801f0622003c8a98af514aa04bc51c400f8f72503c018935904ca1b2c19782a30c6a0cac00781170331009603a8017095204dc3dc80310a72201c53b8151000a00943658ed107a20142011c7b9004500961dd80cf1f65007e00b80750f72503c0248073095204cc0188539100e04dc00f80238d960be40a9401f803e008c092812f06ee2952011c2f127da288200fc2f127da29f200cc03100ea12a452b82e314be0c4415a801d14dd005609c8000802718ac1bb81d7003e1e54017891309ee3402005c38b047e00d400081370006002c0258555002205e45288b0515062b3c0638a34802300042aa838b00961dc411f8035047a04dc297800300262b4453b8a5f145229143b4835b0c5614ac45585f30202153c05d89011212049c46d86830c9e116c46a8867159611f40088517159210d436d8278802700041c5804b006a08f409b80030026288451b8a1d143e18ac1ba816f015e21cc51788db01160062009c38b009600d40098a531476052c51e40138716012c09b948b292221b44379123001a2a144948036801b153ca48886d2246354c1ba8121009a035c43887df10e6236c41e886f10220e2c0258211054a031c536895f0be60bdc0ef861d0c4e18840098af30a4a003408a94b5028a07e48f680530379004e24780a904a601a40ce8188801708fc01a8001026e000c5698a3914aa2a1c00580c71611002e0008003047a00d41b382c9002600c4128876f069e0024a1a8a5514de2c1ca4885f305ee21cc46d800b15ea4f1c30e868322de153c044400b869e00d452a949110e21f7c4378811047a29bc58382f70be625941c582a50a4a52d48f686e90a9e105422b80d7009a0b84006822b235612d425f880b1bf900261a7911b150d0006130800304c6000c0ee8023001600041bf81e88003008c0008523000600542a8877d120221240048025048e03e49ad865f00450096005822302f50026011801500160004291801700060dcca6e83730a46078c0848a210012039c8c1809d0a96015407e4023801607a400180150aa20004291802306ea5244a6e81e3008a2882011c15902e500660288018802b00040018135002a05cc29183750049005600581e88003005c00a823d048e002c0008191032e066c1f581b0800300540058247047a01f400b84890002029c5684001802a08f40198003048e01f424480230016000406f817b1156009e48088490445000600a800b047a0004001824700fa122401180970051008e005801703c6041c08781091442522c0008045074100560d48023002a05640214015842201241d78211004e0124005803b002a000c00582110092009c01d803f21a600aa01fc00b01da2cac074402b842201241da82a8802b1214001807d0092009c244801711d200541c48557243216b436d85a7005608845cb403b846203dc07c81f7082d009e03e804906be000c1808027009201f40c68040804f0944664920f2429008e001803b004600fc0ac8027002b01f42448159001607cc00b8015000604fc0968551001608947258913122e240c4c7884d00ae04240048a2080af088c455817e807700ec01f40438016015a01dc05b00161cbc11f804307121edc8c8823101ee3f8420b8e9d035e00ea021c15900fa0c2c1af805b0016005c00181f3004e1224369822500b2053c14d824b00ba029404e804301b90176118812d02fa03a4084872302fd016e005807d002e000c01f823f02b20174013848900b5009e0058017032203fc0d8818f04ba04d4013405d8f6e1a9202dc35f04a20c14369873b05361ca40a7871100b3016451081cb02fe03741e1884526e101660968c9d03c602740048108807f00fc03e84890351015e15e807c8033006434440558046060a00cc5f5003101462398018809f07c4028401d86ee0072025c2d5002d00b601694b28063220400b400d8a4a0032017c35b0159008e03b802300f9009e291852b01a9008e0118305009600bc01892cf001607bc00b812d004e148c0d440318cea012c01f402f809619d40b94023809e00bc025800b0046005c02a8057014e00041a883a110de240c436912310de0d443b48001044a00a40188143115600dc0844057870a01d202ac04f0cea0122027c02f0096008c00b85570cea1c3c08884c304720064027864f025a0774038800b00aa03640df40558a4611cc058402f8096005c2ab86750e1e05ac02a8111098608e400c804f0c9e041c0178473033618ac291912680ab012c33a80b50046005c005817b02060dfc02a80df06ca0e140b4809b0486005c0b58769020e00bc45881d7120218c4712872a80ab19d4025800b087d010e1ae87690b6e22aa014c0b707d605fa011c04b004619d408880170016024c0f440238086130c1168043009608e42ab807b098619d41c988fb047a08a400b81ff00524f3c0118283209a)) (q (ReplayFast.packedGroup 5 0x26002800700021cfc00c8015000629dc5508035148a01d49a2865b122e21341118a8d047a51b452f800f02a22b3c18c85f305ea404c8fc900e800b0034004800b06ea001c000807500060014011873f160a2abc54285ff077221bc54d8811047a00e4536808b00a2013a004c00b00060094003800900465244436886f005a240c9f59225144a1aac51a40098016001c001801100122892008c7770016000c0048a2100560bc400e40098f26031c004400b800e00d40018a1d147a29040058a5308d622ac528890d00461f941bb80131fd2056c51f400b806a000439f8003002a03ea003c001006a005400180070016294c39f80fa8017001c0018035147a287400a8a45115624343f28075003e4a9c402800b147d001e0148007001b000c2484007800600a4012800100ea009c008861d002e5244436912310de0dd401e8453002a0014011873f005a28dc5828a850a9e0ee40908a9b01ae08f4006831700422b0469b8afb0036133c1f98006805b448c1ba802502061da43158143006e2882014c011000200540018a77005a001439f8028805b01d400080110c3a14bc0138015000629dc22a8435007a114c31588c315a2035c016802f0ca601ac268402f80624f1c0234027800201d4008861d0ac2005e000852f1c76158a008c015002228a41ba80031442009c00080750a5e005c1748a3502de0bdc2a7887308ae236c0ef4017802a000c0088a21002e0062008c0270002000c008873f006200642488015159e17cc32d80cc8023009c001801517ce00441ba83a110da21bc43991231206236c9f5911b00462c140ef854f1aa5004600a8ad127d624044849123223e236c00893450031004600a81a70092000403a852f05d22b3c0ef80110a9e03240914027802a000c01780330076297c5688a77047a4fac0138a8c8077000c00a8be706ea0e84437890327d62a14536823d07722a6a019c0010e7e006400a80030066297c53b823d029a2a32019c01900064704004402f800200540018a29143e009411e8a2300561cfc1ef80188057287c11e8a23002a28a41f58a36805318ac5684025869e0d345104023803201dc000401f947a290c50e8371012d00660028a55026604fa002c00500062a1a002c01915a60014584801f018e28e200fc137027d00165958a9d000a08f4007400580322b4c03a854f16562a740f88375160e4c444368873224620f46a9812101ae007c0118ab1047a29bca3683190be605448078005037a47e42318175045d008e5958a9d00322b4c1ba854f262221b4891812101ae007c6a98087011a21c43ef887311b621bc09f81371472008c561820106ce) (q (ReplayFast.packedGroup 1 0x540018007000a29145508a7700122b440058023159e21545958a5f047a2a32005c005002a01d401a8a45145200245688007154250a456484a10759) (ReplayFast.packedGroup 0 0x8137006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34562 : (runProg 6 (evenMask 217) (s34562,get4 s34562 0) p34562).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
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
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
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
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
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
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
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
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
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
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h39 h44 h56 h64 h72 h76 h80 h88 h103 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34562 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3413,Z7497,(R u1 Z3 1)⟩,⟨(R Z1119 u24 24),Z4651,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1821,Z5527,Z1821,Z1821⟩,⟨(R Z2675 u120 120),Z6582,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R Z271 u8 8),Z3637,Z7627,(R Z271 u8 8)⟩,⟨Z1337,(R (R Z4961 u12 12) u76 76),Z1337,Z1337⟩,⟨(R u45 Z2089 45),Z5797,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R (R Z6747 u64 64) u68 68) u71 71),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3873,Z7835,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1440,(R (R Z5049 u12 12) u76 76),Z1440,Z1440⟩,⟨(R u109 Z2316 109),(R Z6130 u71 71),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3022,(R Z6876 u68 68),Z3022,Z3022⟩⟩,⟨⟨Z954,Z4234,Z954,Z954⟩,⟨(R u29 Z1568 29),Z5284,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2512 113),Z6388,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3195,(R (R Z7127 u64 64) u71 71),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3464,(R Z7531 u104 104),(R u65 Z31 65)⟩,⟨(R Z1171 u24 24),(R (R Z4906 u12 12) u76 76),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1837,Z5595,Z1837,Z1837⟩,⟨(R u56 Z2738 56),(R (R Z6626 u64 64) u104 104),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨(R u65 Z440 65),Z3725,(R Z7704 u64 64),(R u65 Z440 65)⟩,⟨Z1358,(R (R Z4980 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2156,(R Z5976 u68 68),Z2156,Z2156⟩,⟨Z2946,(R Z6795 u68 68),Z2946,Z2946⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4051 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1474 29),Z5099,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2333 45),Z6182,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3044,(R Z6908 u70 70),Z3044,Z3044⟩⟩,⟨⟨Z985,Z4342,Z985,Z985⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5335,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2530 49),Z6426,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3245,(R (R Z7169 u64 64) u71 71),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3521,(R Z7560 u64 64),(R (R Z87 u68 68) u70 70)⟩,⟨(R u88 Z1238 88),(R (R Z4924 u12 12) u76 76),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1939,Z5670,Z1939,Z1939⟩,⟨Z2780,Z6682,Z2780,Z2780⟩⟩,⟨⟨Z495,Z3765,Z7728,Z495⟩,⟨Z1389,(R (R Z5000 u12 12) u76 76),Z1389,Z1389⟩,⟨Z2229,(R Z6014 u68 68),Z2229,Z2229⟩,⟨Z2976,(R Z6814 u68 68),Z2976,Z2976⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4079 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1496 93),Z5176,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2383 45),Z6242,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u44 Z3068 44),(R (R Z7010 u70 70) u104 104),(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u88 Z1016 88),Z4458,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5379,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2578 49),(R Z6502 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3313,Z7239,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3586,(R Z7597 u104 104),(R (R Z162 u8 8) u12 12)⟩,⟨Z1309,(R (R Z4942 u12 12) u76 76),Z1309,Z1309⟩,⟨(R u39 Z1986 39),Z5741,(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨(R u39 Z2801 39),(R (R Z6714 u68 68) u70 70),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R Z533 u12 12),Z3835,(R Z7772 u104 104),(R Z533 u12 12)⟩,⟨Z1412,(R (R Z5022 u12 12) u76 76),Z1412,Z1412⟩,⟨(R u44 Z2253 44),(R Z6078 u70 70),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2995,(R Z6845 u68 68),Z2995,Z2995⟩⟩,⟨⟨Z922,(R (R Z4114 u12 12) u76 76),Z922,Z922⟩,⟨(R u93 Z1530 93),Z5230,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u80 Z2471 80),(R Z6292 u64 64),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R Z3102 u108 108),(R Z7086 u71 71),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z1065,Z4550,Z1065,Z1065⟩,⟨Z1761,Z5451,Z1761,Z1761⟩,⟨(R u113 Z2616 113),(R Z6532 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3335,(R Z7331 u64 64),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3424,Z7512,(R u1 Z9 1)⟩,⟨(R u88 Z1132 88),Z4682,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1825,Z5545,Z1825,Z1825⟩,⟨(R Z2679 u120 120),Z6592,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u39 Z316 39),Z3644,Z7688,(R u39 Z316 39)⟩,⟨Z1345,(R (R Z4966 u12 12) u76 76),Z1345,Z1345⟩,⟨(R u109 Z2116 109),Z5868,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R Z6754 u68 68),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3877,(R Z7845 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1448,(R (R Z5056 u12 12) u76 76),Z1448,Z1448⟩,⟨(R u109 Z2320 109),(R (R Z6140 u71 71) u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3028,(R (R Z6880 u64 64) u68 68),Z3028,Z3028⟩⟩,⟨⟨Z960,Z4266,Z960,Z960⟩,⟨(R u93 Z1583 93),Z5301,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2516 113),Z6396,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3205,(R Z7141 u71 71),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3489,Z7537,(R u1 Z37 1)⟩,⟨(R u88 Z1178 88),(R (R Z4910 u12 12) u76 76),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),Z5611,(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨(R u56 Z2748 56),Z6658,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z455,Z3732,(R Z7709 u104 104),Z455⟩,⟨Z1368,(R (R Z4985 u12 12) u76 76),Z1368,Z1368⟩,⟨(R Z2183 u108 108),(R Z5987 u68 68),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2958,(R Z6800 u68 68),Z2958,Z2958⟩⟩,⟨⟨(R Z776 u71 71),(R (R Z4061 u12 12) u76 76),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u93 Z1484 93),Z5132,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2338 45),Z6200,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3049,(R (R Z6951 u70 70) u104 104),Z3049,Z3049⟩⟩,⟨⟨Z991,Z4362,Z991,Z991⟩,⟨(R u88 Z1641 88),Z5353,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2550 113),Z6434,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3260,Z7205,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3536,Z7579,(R u1 Z91 1)⟩,⟨(R (R u88 Z1249 88) u120 120),(R (R Z4928 u12 12) u76 76),(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨Z1948,Z5697,Z1948,Z1948⟩,⟨(R Z2784 u120 120),(R Z6688 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z505,Z3793,(R Z7733 u104 104),Z505⟩,⟨Z1396,(R (R Z5005 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2233,(R Z6022 u68 68),Z2233,Z2233⟩,⟨Z2983,(R Z6829 u68 68),Z2983,Z2983⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4086 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1500,Z5190,Z1500,Z1500⟩,⟨(R u45 Z2394 45),Z6256,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3080,(R Z7029 u70 70),Z3080,Z3080⟩⟩,⟨⟨Z1024,Z4491,Z1024,Z1024⟩,⟨Z1734,Z5385,Z1734,Z1734⟩,⟨(R u49 Z2588 49),Z6514,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3317,Z7246,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z3596,Z7602,(R (R Z166 u8 8) u12 12)⟩,⟨Z1317,(R (R Z4947 u12 12) u76 76),Z1317,Z1317⟩,⟨(R u39 Z2001 39),Z5760,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2828,(R (R (R Z6723 u68 68) u70 70) u104 104),Z2828,Z2828⟩⟩,⟨⟨Z554,Z3848,(R Z7786 u64 64),Z554⟩,⟨Z1417,(R (R Z5027 u12 12) u76 76),Z1417,Z1417⟩,⟨(R u44 (R Z2266 u12 12) 44),(R Z6088 u70 70),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z2999,(R Z6851 u68 68),Z2999,Z2999⟩⟩,⟨⟨Z927,(R (R Z4119 u12 12) u76 76),Z927,Z927⟩,⟨(R u93 Z1534 93),Z5252,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2493 49),Z6360,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7092 u71 71),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u93 Z1082 93),Z4567,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z1770 39),Z5464,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u56 Z2633 56),Z6548,(R u56 Z2633 56),(R u56 Z2633 56)⟩,⟨Z3352,(R Z7361 u64 64),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3452,Z7517,(R u65 Z21 65)⟩,⟨Z1148,Z4689,Z1148,Z1148⟩,⟨(R u44 Z1829 44),Z5557,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u49 Z2688 49),(R Z6600 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u39 Z320 39),Z3672,Z7695,(R u39 Z320 39)⟩,⟨Z1349,(R (R Z4970 u12 12) u76 76),Z1349,Z1349⟩,⟨Z2133,(R (R Z5954 u68 68) u70 70),Z2133,Z2133⟩,⟨(R u49 Z2907 49),(R Z6762 u68 68),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z692 u16 16),Z3881,(R Z7850 u64 64),(R Z692 u16 16)⟩,⟨(R Z1460 u76 76),Z5070,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2324 109),(R Z6154 u71 71),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3032,(R (R Z6888 u70 70) u71 71),Z3032,Z3032⟩⟩,⟨⟨Z970,Z4278,Z970,Z970⟩,⟨(R u93 Z1593 93),Z5310,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2522,Z6407,Z2522,Z2522⟩,⟨Z3209,(R (R Z7147 u71 71) u104 104),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3496,(R Z7542 u104 104),(R u1 Z41 1)⟩,⟨Z1187,(R (R Z4915 u12 12) u76 76),Z1187,Z1187⟩,⟨(R (R (R Z1870 u68 68) u104 104) u108 108),Z5635,(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R (R Z1870 u68 68) u104 104) u108 108)⟩,⟨Z2754,Z6666,Z2754,Z2754⟩⟩,⟨⟨Z476,Z3741,Z7719,Z476⟩,⟨Z1376,(R (R Z4990 u12 12) u76 76),Z1376,Z1376⟩,⟨Z2187,(R Z5994 u68 68),Z2187,Z2187⟩,⟨Z2965,(R Z6804 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z4066 u12 12) u76 76),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1488 93),Z5147,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2358 109),Z6214,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3054,(R Z6962 u70 70),Z3054,Z3054⟩⟩,⟨⟨Z998,Z4381,Z998,Z998⟩,⟨(R u88 Z1650 88),Z5360,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2554 113),Z6444,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3293,Z7212,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3543,Z7584,(R u1 Z101 1)⟩,⟨(R u93 Z1281 93),(R (R Z4934 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z1972 u70 70) u104 104),Z5710,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u56 Z2789 56),Z6696,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R Z509 u76 76),Z3800,(R Z7758 u64 64),(R Z509 u76 76)⟩,⟨Z1403,(R (R Z5010 u12 12) u76 76),Z1403,Z1403⟩,⟨(R Z2238 u108 108),(R Z6034 u70 70),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2987,(R Z6834 u68 68),Z2987,Z2987⟩⟩,⟨⟨Z894,(R (R Z4098 u12 12) u76 76),Z894,Z894⟩,⟨(R u29 Z1504 29),Z5198,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2398 45),Z6272,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3087,(R Z7047 u71 71),Z3087,Z3087⟩⟩,⟨⟨(R u88 Z1033 88),Z4510,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1749,Z5397,Z1749,Z1749⟩,⟨(R u113 Z2602 113),Z6520,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3321,(R (R Z7271 u64 64) u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z3616,(R Z7608 u104 104),(R (R Z244 u70 70) u71 71)⟩,⟨Z1323,(R (R Z4952 u12 12) u76 76),Z1323,Z1323⟩,⟨(R u39 Z2035 39),Z5776,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z6735 u68 68) u71 71),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z558,Z3854,(R Z7804 u104 104),Z558⟩,⟨Z1424,(R (R Z5039 u12 12) u76 76),Z1424,Z1424⟩,⟨(R u45 Z2299 45),(R (R Z6100 u64 64) u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3006,(R (R Z6855 u64 64) u68 68),Z3006,Z3006⟩⟩,⟨⟨Z933,Z4165,Z933,Z933⟩,⟨(R u29 Z1554 29),Z5262,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2499 49),Z6368,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7099 u71 71) u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z1095,Z4587,Z1095,Z1095⟩,⟨Z1811,Z5476,Z1811,Z1811⟩,⟨(R u56 Z2645 56),Z6556,(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3359,Z7390,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3458,(R Z7521 u64 64),(R u65 Z25 65)⟩,⟨Z1166,Z4726,Z1166,Z1166⟩,⟨(R u44 Z1833 44),Z5579,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2720 113),(R Z6612 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3684,Z7700,(R u1 Z415 1)⟩,⟨Z1354,(R (R Z4976 u12 12) u76 76),Z1354,Z1354⟩,⟨(R u44 Z2147 44),(R Z5962 u68 68),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u113 Z2933 113),(R Z6770 u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z722 u70 70),Z3885,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R Z1465 u76 76),Z5083,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨Z2329,(R (R Z6166 u64 64) u71 71),Z2329,Z2329⟩,⟨Z3037,(R (R Z6897 u70 70) u71 71),Z3037,Z3037⟩⟩,⟨⟨Z980,Z4310,Z980,Z980⟩,⟨Z1606,Z5321,Z1606,Z1606⟩,⟨(R u49 Z2526 49),Z6414,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3235 u64 64),(R Z7159 u71 71),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3505,Z7552,(R u1 Z45 1)⟩,⟨(R u88 (R u72 Z1230 72) 88),(R (R Z4920 u12 12) u76 76),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z1924,Z5657,Z1924,Z1924⟩,⟨Z2770,Z6676,Z2770,Z2770⟩⟩,⟨⟨(R Z483 u12 12),Z3761,Z7724,(R Z483 u12 12)⟩,⟨Z1382,(R (R Z4995 u12 12) u76 76),Z1382,Z1382⟩,⟨(R u44 Z2197 44),(R Z6006 u68 68),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2970,(R Z6809 u68 68),Z2970,Z2970⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z4074 u12 12) u76 76),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1492 93),Z5158,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2363 109),Z6228,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3061,(R (R Z7001 u70 70) u104 104),Z3061,Z3061⟩⟩,⟨⟨Z1005,Z4435,Z1005,Z1005⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5373,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2558 113),Z6496,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3302,Z7218,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3575,Z7588,(R u65 Z128 65)⟩,⟨(R u93 Z1293 93),(R (R Z4938 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z1976 u70 70) u104 104),Z5716,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨(R u56 Z2794 56),(R Z6708 u64 64),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z524,Z3827,Z7763,Z524⟩,⟨Z1408,(R (R Z5016 u12 12) u76 76),Z1408,Z1408⟩,⟨(R u44 Z2243 44),(R Z6060 u70 70),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2991,(R (R Z6838 u64 64) u68 68),Z2991,Z2991⟩⟩,⟨⟨Z906,(R (R Z4103 u12 12) u76 76),Z906,Z906⟩,⟨(R u29 Z1508 29),Z5212,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2421 109),Z6282,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3096,(R Z7064 u71 71),Z3096,Z3096⟩⟩,⟨⟨(R u29 Z1050 29),Z4527,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1755,Z5410,Z1755,Z1755⟩,⟨(R u113 Z2612 113),Z6527,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3326,(R Z7312 u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z267,Z3620,Z7619,Z267⟩,⟨Z1330,(R (R Z4956 u12 12) u76 76),Z1330,Z1330⟩,⟨(R u56 Z2044 56),Z5782,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 Z2841 56),(R (R (R Z6740 u68 68) u71 71) u104 104),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z562 u76 76),Z3860,(R Z7810 u104 104),(R Z562 u76 76)⟩,⟨(R Z1434 u12 12),(R (R Z5044 u12 12) u76 76),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u45 Z2312 45),(R Z6114 u71 71),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3015,(R (R (R Z6862 u64 64) u68 68) u104 104),Z3015,Z3015⟩⟩,⟨⟨Z942,Z4198,Z942,Z942⟩,⟨(R u29 Z1564 29),Z5274,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2508 113),Z6380,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3180 u64 64),(R (R Z7106 u64 64) u71 71),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z1114,Z4618,Z1114,Z1114⟩,⟨Z1815,Z5501,Z1815,Z1815⟩,⟨Z2662,(R Z6568 u64 64),Z2662,Z2662⟩,⟨Z3378,Z7492,Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3417,Z7498,(R u1 Z4 1)⟩,⟨(R Z1121 u24 24),Z4662,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1822,Z5532,Z1822,Z1822⟩,⟨(R Z2676 u120 120),Z6584,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R Z273 u8 8),Z3639,Z7628,(R Z273 u8 8)⟩,⟨Z1341,(R (R Z4963 u12 12) u76 76),Z1341,Z1341⟩,⟨Z2107,Z5809,Z2107,Z2107⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R Z6750 u68 68),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3874,(R Z7836 u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1441,(R (R Z5050 u12 12) u76 76),Z1441,Z1441⟩,⟨(R u109 Z2317 109),(R Z6132 u71 71),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3023,(R (R Z6877 u64 64) u68 68),Z3023,Z3023⟩⟩,⟨⟨Z955,Z4250,Z955,Z955⟩,⟨(R u29 Z1569 29),Z5292,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2513 113),Z6390,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3197,(R Z7131 u71 71),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3465,Z7533,(R u65 Z34 65)⟩,⟨(R Z1172 u24 24),(R (R Z4907 u12 12) u76 76),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u44 Z1838 44),Z5598,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2743,(R (R Z6628 u64 64) u104 104),Z2743,Z2743⟩⟩,⟨⟨(R u65 Z441 65),Z3726,(R Z7706 u104 104),(R u65 Z441 65)⟩,⟨Z1359,(R (R Z4981 u12 12) u76 76),Z1359,Z1359⟩,⟨Z2171,(R Z5978 u68 68),Z2171,Z2171⟩,⟨Z2947,(R Z6796 u68 68),Z2947,Z2947⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4054 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1477 29),Z5100,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2335 45),Z6184,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3046,(R Z6946 u70 70),Z3046,Z3046⟩⟩,⟨⟨Z986,Z4345,Z986,Z986⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5339,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2531 49),Z6428,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3246,(R Z7180 u104 104),Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z88,Z3527,Z7561,Z88⟩,⟨(R u88 (R u72 Z1239 72) 88),(R (R Z4925 u12 12) u76 76),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨Z1940,Z5671,Z1940,Z1940⟩,⟨(R Z2781 u120 120),Z6683,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z502,Z3767,(R Z7729 u64 64),Z502⟩,⟨Z1391,(R (R Z5001 u12 12) u76 76),Z1391,Z1391⟩,⟨Z2230,(R Z6016 u68 68),Z2230,Z2230⟩,⟨Z2978,(R Z6815 u68 68),Z2978,Z2978⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4083 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1497 93),Z5181,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6244,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨(R u44 Z3072 44),(R (R Z7012 u70 70) u104 104),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z1019,Z4474,Z1019,Z1019⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5380,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2579 49),(R Z6504 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R Z3314 u120 120),(R Z7240 u104 104),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3589,Z7599,(R (R Z163 u8 8) u12 12)⟩,⟨Z1311,(R (R Z4943 u12 12) u76 76),Z1311,Z1311⟩,⟨(R u39 Z1987 39),Z5742,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2802,(R (R Z6717 u68 68) u70 70),Z2802,Z2802⟩⟩,⟨⟨(R Z536 u12 12),Z3842,(R (R Z7775 u64 64) u104 104),(R Z536 u12 12)⟩,⟨Z1413,(R (R Z5023 u12 12) u76 76),Z1413,Z1413⟩,⟨(R u44 Z2254 44),(R Z6080 u70 70),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z2996,(R (R Z6847 u64 64) u68 68),Z2996,Z2996⟩⟩,⟨⟨Z924,(R (R Z4115 u12 12) u76 76),Z924,Z924⟩,⟨(R u93 Z1531 93),Z5233,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6350,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨(R Z3103 u108 108),(R (R Z7087 u71 71) u104 104),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u93 Z1070 93),Z4556,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1762,Z5454,Z1762,Z1762⟩,⟨(R u113 Z2617 113),Z6536,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3337,Z7344,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3427,Z7513,(R u1 Z11 1)⟩,⟨(R u88 Z1134 88),Z4683,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u44 Z1826 44),Z5546,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2680 u120 120),Z6594,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z317,Z3647,(R Z7689 u104 104),Z317⟩,⟨Z1346,(R (R Z4967 u12 12) u76 76),Z1346,Z1346⟩,⟨(R u109 Z2121 109),Z5910,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2893,(R Z6755 u68 68),Z2893,Z2893⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3878,Z7846,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1452,Z5059,Z1452,Z1452⟩,⟨(R u109 Z2321 109),(R Z6146 u71 71),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3029,(R Z6881 u68 68),Z3029,Z3029⟩⟩,⟨⟨Z962,Z4270,Z962,Z962⟩,⟨(R u93 Z1590 93),Z5302,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2517 113),(R Z6398 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3206,(R Z7143 u71 71),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3491,(R Z7538 u64 64),(R u1 Z38 1)⟩,⟨(R u88 Z1179 88),(R (R Z4911 u12 12) u76 76),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R (R Z1867 u68 68) u104 104),Z5614,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u56 Z2749 56),Z6660,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z459,Z3733,(R Z7710 u104 104),Z459⟩,⟨Z1369,(R (R Z4986 u12 12) u76 76),Z1369,Z1369⟩,⟨(R Z2184 u108 108),(R Z5988 u68 68),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2959,(R Z6801 u68 68),Z2959,Z2959⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z4062 u12 12) u76 76),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u93 Z1485 93),Z5138,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2339 45),(R Z6204 u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3050,(R Z6953 u70 70),Z3050,Z3050⟩⟩,⟨⟨Z992,Z4366,Z992,Z992⟩,⟨(R u88 Z1643 88),Z5354,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2551 113),Z6436,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3261,Z7206,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3538,(R Z7580 u104 104),(R u1 Z92 1)⟩,⟨Z1254,(R (R Z4930 u12 12) u76 76),Z1254,Z1254⟩,⟨Z1956,Z5701,Z1956,Z1956⟩,⟨Z2785,Z6690,Z2785,Z2785⟩⟩,⟨⟨(R Z506 u76 76),Z3794,(R Z7740 u64 64),(R Z506 u76 76)⟩,⟨Z1400,(R (R Z5006 u12 12) u76 76),Z1400,Z1400⟩,⟨Z2235,(R Z6024 u68 68),Z2235,Z2235⟩,⟨Z2984,(R Z6830 u68 68),Z2984,Z2984⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4087 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1501 29),Z5194,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2395 45),Z6258,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3082,(R (R Z7033 u64 64) u70 70),Z3082,Z3082⟩⟩,⟨⟨(R u88 Z1026 88),Z4492,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1735,Z5387,Z1735,Z1735⟩,⟨(R u49 Z2589 49),Z6516,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3318,(R Z7247 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z3613,Z7603,(R (R Z167 u8 8) u12 12)⟩,⟨Z1318,(R (R Z4949 u12 12) u76 76),Z1318,Z1318⟩,⟨(R u39 Z2003 39),Z5768,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2831,(R (R Z6725 u68 68) u70 70),Z2831,Z2831⟩⟩,⟨⟨Z555,Z3849,Z7789,Z555⟩,⟨Z1418,(R (R Z5028 u12 12) u76 76),Z1418,Z1418⟩,⟨(R u44 (R Z2267 u12 12) 44),(R Z6090 u70 70),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3000,(R Z6852 u68 68),Z3000,Z3000⟩⟩,⟨⟨Z929,Z4126,Z929,Z929⟩,⟨(R u93 Z1535 93),Z5253,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2494 49),Z6362,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7094 u64 64) u71 71),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u93 Z1083 93),Z4568,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1789,Z5467,Z1789,Z1789⟩,⟨(R u56 Z2635 56),Z6550,(R u56 Z2635 56),(R u56 Z2635 56)⟩,⟨Z3353,Z7366,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3454,Z7518,(R u65 Z22 65)⟩,⟨Z1160,Z4690,Z1160,Z1160⟩,⟨Z1830,Z5567,Z1830,Z1830⟩,⟨(R u113 Z2708 113),(R Z6606 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3675,(R Z7696 u64 64),(R Z321 u8 8)⟩,⟨Z1350,(R (R Z4972 u12 12) u76 76),Z1350,Z1350⟩,⟨Z2136,(R (R Z5956 u68 68) u70 70),Z2136,Z2136⟩,⟨Z2916,(R (R Z6763 u64 64) u68 68),Z2916,Z2916⟩⟩,⟨⟨(R Z694 u16 16),Z3882,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1462 u76 76),Z5071,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2325 109),(R Z6156 u71 71),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3033,(R (R Z6892 u70 70) u71 71),Z3033,Z3033⟩⟩,⟨⟨Z971,Z4280,Z971,Z971⟩,⟨(R u93 Z1594 93),Z5312,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2523 49),Z6408,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3211,(R (R Z7148 u71 71) u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3498,(R Z7543 u104 104),(R u1 Z42 1)⟩,⟨(R Z1200 u71 71),(R (R Z4916 u12 12) u76 76),(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5636,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2759,Z6668,Z2759,Z2759⟩⟩,⟨⟨Z477,Z3756,Z7721,Z477⟩,⟨Z1378,(R (R Z4991 u12 12) u76 76),Z1378,Z1378⟩,⟨(R Z2188 u108 108),(R Z5996 u68 68),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2967,(R (R Z6805 u64 64) u68 68),Z2967,Z2967⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z4067 u12 12) u76 76),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1489 93),Z5152,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2360 109),Z6218,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u44 Z3055 44),(R Z6965 u70 70),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨Z999,Z4418,Z999,Z999⟩,⟨(R u80 Z1651 80),Z5363,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2555 113),(R Z6446 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3294,(R Z7214 u64 64),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3564,Z7585,(R u1 Z102 1)⟩,⟨(R u93 Z1286 93),(R (R Z4935 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z1973 u70 70) u104 104),Z5711,(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨(R u56 (R u39 Z2790 39) 56),(R Z6698 u64 64),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨Z510,Z3813,Z7760,Z510⟩,⟨Z1404,(R (R Z5011 u12 12) u76 76),Z1404,Z1404⟩,⟨(R Z2239 u108 108),(R Z6036 u70 70),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2988,(R Z6835 u68 68),Z2988,Z2988⟩⟩,⟨⟨Z897,(R (R Z4099 u12 12) u76 76),Z897,Z897⟩,⟨(R u29 Z1505 29),Z5203,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2409 109),Z6274,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3089,(R Z7054 u71 71),Z3089,Z3089⟩⟩,⟨⟨(R Z1039 u68 68),Z4513,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1750,Z5401,Z1750,Z1750⟩,⟨(R u113 Z2603 113),Z6522,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3323,Z7285,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z255,Z3617,(R Z7609 u104 104),Z255⟩,⟨Z1327,(R (R Z4953 u12 12) u76 76),Z1327,Z1327⟩,⟨(R u56 (R u39 Z2036 39) 56),Z5777,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z6737 u68 68) u71 71),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R Z559 u76 76),Z3855,(R Z7805 u104 104),(R Z559 u76 76)⟩,⟨Z1426,(R (R Z5040 u12 12) u76 76),Z1426,Z1426⟩,⟨(R u45 Z2300 45),(R Z6102 u71 71),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3008,(R (R Z6857 u68 68) u104 104),Z3008,Z3008⟩⟩,⟨⟨Z934,Z4169,Z934,Z934⟩,⟨(R u29 Z1555 29),Z5263,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2505 49),(R Z6370 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7101 u71 71),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1101,Z4594,Z1101,Z1101⟩,⟨(R Z1812 u103 103),Z5489,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u56 Z2646 56),Z6558,(R u56 Z2646 56),(R u56 Z2646 56)⟩,⟨Z3372,(R Z7394 u64 64),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3460,(R Z7523 u104 104),(R u65 Z26 65)⟩,⟨Z1167,Z4730,Z1167,Z1167⟩,⟨Z1834,Z5580,Z1834,Z1834⟩,⟨Z2731,(R Z6616 u104 104),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z421 1),Z3688,Z7701,(R u1 Z421 1)⟩,⟨Z1355,(R (R Z4977 u12 12) u76 76),Z1355,Z1355⟩,⟨(R u44 Z2150 44),(R Z5966 u68 68),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u113 Z2934 113),(R Z6776 u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z724,Z3886,Z724,Z724⟩,⟨(R u29 Z1468 29),Z5092,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2330 45),(R (R Z6168 u64 64) u71 71),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3038,(R (R (R Z6900 u64 64) u70 70) u71 71),Z3038,Z3038⟩⟩,⟨⟨Z982,Z4318,Z982,Z982⟩,⟨(R (R Z1627 u16 16) u24 24),Z5322,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2527 49),Z6416,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3237,(R (R Z7162 u64 64) u71 71),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3506,Z7553,(R u65 Z69 65)⟩,⟨(R u88 Z1232 88),(R (R Z4921 u12 12) u76 76),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1928,Z5658,Z1928,Z1928⟩,⟨Z2777,Z6678,Z2777,Z2777⟩⟩,⟨⟨(R Z485 u12 12),Z3762,Z7725,(R Z485 u12 12)⟩,⟨Z1383,(R (R Z4996 u12 12) u76 76),Z1383,Z1383⟩,⟨(R u44 Z2198 44),(R Z6008 u68 68),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2972,(R (R Z6810 u68 68) u104 104),Z2972,Z2972⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4075 u12 12) u76 76),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1493 93),Z5162,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2364 109),(R Z6232 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u44 Z3062 44),(R Z7005 u70 70),(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨Z1009,Z4442,Z1009,Z1009⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5375,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2575,Z6498,Z2575,Z2575⟩,⟨Z3303,Z7224,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3581,Z7593,(R u65 Z129 65)⟩,⟨(R u93 Z1299 93),(R (R Z4939 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z1980 39),Z5720,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z6710 u64 64),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z525,Z3829,(R Z7767 u64 64),Z525⟩,⟨Z1409,(R (R Z5018 u12 12) u76 76),Z1409,Z1409⟩,⟨(R u44 Z2245 44),(R Z6062 u70 70),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2992,(R Z6839 u68 68),Z2992,Z2992⟩⟩,⟨⟨Z907,(R (R Z4110 u12 12) u76 76),Z907,Z907⟩,⟨(R u29 Z1509 29),Z5216,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2424 109),Z6284,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3099 u108 108),(R Z7082 u71 71),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u29 Z1051 29),Z4533,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1756,Z5411,Z1756,Z1756⟩,⟨(R u113 Z2613 113),Z6528,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3327,Z7317,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z268 u8 8),Z3632,(R Z7622 u64 64),(R Z268 u8 8)⟩,⟨Z1333,(R (R Z4957 u12 12) u76 76),Z1333,Z1333⟩,⟨(R u56 Z2047 56),Z5786,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 Z2843 56),(R (R Z6742 u68 68) u71 71),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z563 u76 76),Z3861,(R (R Z7814 u64 64) u104 104),(R Z563 u76 76)⟩,⟨(R Z1437 u12 12),(R (R Z5045 u12 12) u76 76),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 Z2313 109),(R Z6116 u71 71),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3018,(R Z6869 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z943,Z4206,Z943,Z943⟩,⟨(R u29 Z1565 29),Z5275,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2509 113),Z6382,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3181 u64 64),(R (R Z7120 u71 71) u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z1116 u24 24),Z4619,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1817 u103 103),Z5502,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2663,(R Z6572 u104 104),Z2663,Z2663⟩,⟨Z3382,(R Z7493 u104 104),Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3420,Z7499,(R u1 Z5 1)⟩,⟨(R u88 Z1122 88),Z4663,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u44 Z1823 44),Z5537,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R Z2677 u120 120),Z6586,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z314,Z3641,(R Z7629 u64 64),Z314⟩,⟨Z1342,(R (R Z4964 u12 12) u76 76),Z1342,Z1342⟩,⟨(R u109 Z2110 109),Z5845,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z6751 u68 68),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3875,(R Z7839 u64 64),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1443,(R (R Z5054 u12 12) u76 76),Z1443,Z1443⟩,⟨(R u109 Z2318 109),(R Z6134 u71 71),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3024,(R Z6878 u68 68),Z3024,Z3024⟩⟩,⟨⟨Z957,Z4254,Z957,Z957⟩,⟨(R u93 Z1580 93),Z5293,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2514 113),Z6392,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3199,(R (R Z7137 u71 71) u104 104),Z3199,Z3199⟩⟩⟩,⟨⟨⟨Z35,Z3467,Z7535,Z35⟩,⟨(R Z1173 u24 24),(R (R Z4908 u12 12) u76 76),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1847,Z5608,Z1847,Z1847⟩,⟨(R u56 Z2745 56),Z6654,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u65 Z446 65),Z3729,(R Z7707 u104 104),(R u65 Z446 65)⟩,⟨Z1360,(R (R Z4982 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2180,(R Z5980 u68 68),Z2180,Z2180⟩,⟨Z2949,(R Z6797 u68 68),Z2949,Z2949⟩⟩,⟨⟨Z750,(R (R Z4055 u12 12) u76 76),Z750,Z750⟩,⟨(R u29 Z1479 29),Z5101,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2336 45),Z6192,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3047,(R Z6949 u70 70),Z3047,Z3047⟩⟩,⟨⟨Z988,Z4349,Z988,Z988⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5340,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2532 49),Z6430,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3258,Z7202,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3528,(R Z7563 u64 64),(R u1 Z89 1)⟩,⟨(R u88 (R u72 Z1241 72) 88),(R (R Z4926 u12 12) u76 76),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z1943,Z5675,Z1943,Z1943⟩,⟨(R Z2782 u120 120),Z6684,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z503,Z3773,Z7730,Z503⟩,⟨Z1394,(R (R Z5002 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2231,(R Z6018 u68 68),Z2231,Z2231⟩,⟨Z2979,(R Z6816 u68 68),Z2979,Z2979⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4084 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1498 93),Z5185,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2385 45),Z6252,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3074 u64 64),(R (R (R Z7015 u64 64) u70 70) u104 104),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u88 Z1020 88),Z4479,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5381,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2586 49),Z6510,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨(R Z3315 u120 120),Z7243,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3591,Z7600,(R Z164 u8 8)⟩,⟨Z1315,(R (R Z4945 u12 12) u76 76),Z1315,Z1315⟩,⟨(R u39 Z1996 39),Z5745,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u39 Z2804 39),(R (R Z6718 u68 68) u70 70),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z550,Z3843,Z7782,Z550⟩,⟨Z1414,(R (R Z5024 u12 12) u76 76),Z1414,Z1414⟩,⟨(R u44 Z2259 44),(R Z6082 u70 70),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z2997,(R (R Z6848 u68 68) u104 104),Z2997,Z2997⟩⟩,⟨⟨Z925,(R (R Z4117 u12 12) u76 76),Z925,Z925⟩,⟨(R u93 Z1532 93),Z5234,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2490 49),Z6352,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3104 u108 108),(R Z7089 u71 71),(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨(R u93 Z1076 93),Z4563,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1763,Z5459,Z1763,Z1763⟩,⟨Z2626,(R Z6540 u104 104),Z2626,Z2626⟩,⟨Z3339,Z7349,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3430,(R Z7514 u104 104),(R u1 Z18 1)⟩,⟨(R u88 Z1136 88),Z4686,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u44 Z1827 44),Z5549,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2681,Z6596,Z2681,Z2681⟩⟩,⟨⟨(R u39 Z318 39),Z3649,Z7693,(R u39 Z318 39)⟩,⟨Z1347,(R (R Z4968 u12 12) u76 76),Z1347,Z1347⟩,⟨(R u109 Z2122 109),Z5938,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2895 49),(R Z6760 u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z671,Z3879,(R Z7847 u64 64),Z671⟩,⟨Z1454,Z5067,Z1454,Z1454⟩,⟨(R u109 Z2322 109),(R Z6148 u71 71),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3030,(R (R Z6882 u64 64) u68 68),Z3030,Z3030⟩⟩,⟨⟨Z967,Z4274,Z967,Z967⟩,⟨(R u93 Z1591 93),Z5305,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2519 113),(R Z6400 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3207,(R (R Z7144 u64 64) u71 71),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3493,(R Z7540 u104 104),(R u1 Z39 1)⟩,⟨(R u88 Z1181 88),(R (R Z4912 u12 12) u76 76),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R (R Z1868 u68 68) u108 108),Z5615,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u56 Z2750 56),Z6662,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z465,Z3735,(R (R Z7711 u64 64) u104 104),Z465⟩,⟨Z1370,(R (R Z4988 u12 12) u76 76),Z1370,Z1370⟩,⟨(R Z2185 u108 108),(R Z5990 u68 68),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2962,(R Z6802 u68 68),Z2962,Z2962⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4063 u12 12) u76 76),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1486 93),Z5143,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2356 109),Z6210,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3051,(R Z6954 u70 70),Z3051,Z3051⟩⟩,⟨⟨Z993,Z4374,Z993,Z993⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5357,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u113 Z2552 113),Z6438,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3263,(R Z7207 u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3540,Z7582,(R u1 Z99 1)⟩,⟨(R u29 Z1255 29),(R (R Z4931 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1967,Z5705,Z1967,Z1967⟩,⟨(R Z2786 u120 120),Z6692,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z507 u76 76),Z3797,(R Z7742 u104 104),(R Z507 u76 76)⟩,⟨Z1401,(R (R Z5007 u12 12) u76 76),Z1401,Z1401⟩,⟨(R Z2236 u108 108),(R (R Z6026 u64 64) u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2985,(R (R Z6831 u68 68) u104 104),Z2985,Z2985⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4094 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1502 29),Z5196,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6260,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3083,(R Z7039 u71 71),Z3083,Z3083⟩⟩,⟨⟨(R u88 Z1028 88),Z4502,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1736,Z5388,Z1736,Z1736⟩,⟨(R u49 Z2590 49),Z6518,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3319,(R Z7257 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3614,(R Z7604 u64 64),(R u1 Z195 1)⟩,⟨Z1321,(R (R Z4950 u12 12) u76 76),Z1321,Z1321⟩,⟨(R u39 Z2032 39),Z5773,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z6731 u68 68) u71 71),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z556,Z3850,(R Z7793 u64 64),Z556⟩,⟨Z1420,(R (R Z5036 u12 12) u76 76),Z1420,Z1420⟩,⟨(R u44 (R Z2268 u12 12) 44),(R Z6092 u70 70),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3003,(R Z6853 u68 68),Z3003,Z3003⟩⟩,⟨⟨Z931,Z4130,Z931,Z931⟩,⟨(R u93 Z1536 93),Z5255,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2496 49),Z6364,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7097 u71 71),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u93 Z1088 93),Z4582,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1799,Z5471,Z1799,Z1799⟩,⟨(R u56 Z2639 56),Z6552,(R u56 Z2639 56),(R u56 Z2639 56)⟩,⟨Z3355,(R Z7374 u104 104),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3455,Z7519,(R u65 Z23 65)⟩,⟨Z1161,Z4702,Z1161,Z1161⟩,⟨Z1831,Z5571,Z1831,Z1831⟩,⟨(R u113 Z2713 113),(R Z6608 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z406,Z3680,(R Z7697 u104 104),Z406⟩,⟨Z1351,(R (R Z4973 u12 12) u76 76),Z1351,Z1351⟩,⟨(R u44 Z2138 44),(R (R Z5958 u68 68) u71 71),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u113 Z2921 113),(R Z6766 u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z695 u16 16),Z3883,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1463 u76 76),Z5072,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u109 Z2326 109),(R Z6158 u71 71),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3034,(R (R (R Z6893 u70 70) u71 71) u104 104),Z3034,Z3034⟩⟩,⟨⟨Z972,Z4294,Z972,Z972⟩,⟨(R u93 Z1595 93),Z5317,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2524 49),Z6410,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3233 u64 64),(R (R Z7150 u71 71) u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3500,(R Z7544 u104 104),(R u1 Z43 1)⟩,⟨(R u88 Z1228 88),(R (R Z4918 u12 12) u76 76),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u109 Z1905 109),Z5646,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2768,(R Z6672 u64 64),Z2768,Z2768⟩⟩,⟨⟨Z478,Z3758,(R Z7722 u64 64),Z478⟩,⟨Z1380,(R (R Z4992 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2189,(R (R Z5998 u68 68) u104 104),Z2189,Z2189⟩,⟨Z2968,(R Z6807 u68 68),Z2968,Z2968⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R (R Z4070 u12 12) u76 76),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u93 Z1490 93),Z5155,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2361 109),Z6222,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3056,(R (R Z6984 u70 70) u104 104),Z3056,Z3056⟩⟩,⟨⟨Z1003,Z4422,Z1003,Z1003⟩,⟨(R u88 (R u80 Z1652 80) 88),Z5368,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u113 Z2556 113),(R Z6448 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3296,Z7216,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3566,Z7586,(R u1 Z103 1)⟩,⟨(R u93 Z1287 93),(R (R Z4936 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z1974 u70 70) u104 104),Z5712,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R u56 Z2791 56),(R Z6700 u64 64),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R Z511 u76 76),Z3823,Z7761,(R Z511 u76 76)⟩,⟨Z1406,(R (R Z5014 u12 12) u76 76),Z1406,Z1406⟩,⟨(R Z2240 u108 108),(R Z6046 u70 70),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2989,(R Z6836 u68 68),Z2989,Z2989⟩⟩,⟨⟨Z904,(R (R Z4101 u12 12) u76 76),Z904,Z904⟩,⟨(R u29 Z1506 29),Z5205,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2411 109),Z6276,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3091,(R Z7059 u71 71),Z3091,Z3091⟩⟩,⟨⟨Z1042,Z4515,Z1042,Z1042⟩,⟨Z1751,Z5403,Z1751,Z1751⟩,⟨(R u113 Z2604 113),Z6524,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3324,Z7288,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z264,Z3618,(R (R Z7611 u64 64) u104 104),Z264⟩,⟨Z1328,(R (R Z4954 u12 12) u76 76),Z1328,Z1328⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5778,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z6738 u68 68) u71 71),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R Z560 u76 76),Z3856,(R Z7806 u104 104),(R Z560 u76 76)⟩,⟨Z1428,(R (R Z5041 u12 12) u76 76),Z1428,Z1428⟩,⟨(R u45 Z2301 45),(R Z6106 u71 71),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3009,(R (R Z6859 u68 68) u104 104),Z3009,Z3009⟩⟩,⟨⟨Z936,Z4190,Z936,Z936⟩,⟨(R u29 Z1556 29),Z5265,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2506 113),(R Z6372 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7103 u71 71),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1102,Z4614,Z1102,Z1102⟩,⟨(R Z1813 u103 103),Z5494,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u56 Z2647 56),Z6562,(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3373,Z7490,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3462,Z7528,(R u65 Z27 65)⟩,⟨(R Z1169 u24 24),(R (R Z4904 u12 12) u76 76),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u44 Z1835 44),Z5585,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2734,(R Z6620 u104 104),Z2734,Z2734⟩⟩,⟨⟨Z429,Z3704,Z7702,Z429⟩,⟨Z1356,(R (R Z4978 u12 12) u76 76),Z1356,Z1356⟩,⟨(R u44 Z2151 44),(R Z5968 u68 68),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u113 Z2939 113),(R (R Z6778 u64 64) u68 68),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z741,(R (R Z3899 u12 12) u76 76),Z741,Z741⟩,⟨(R u29 Z1470 29),Z5096,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2331 45),Z6170,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3042,(R Z6903 u70 70),Z3042,Z3042⟩⟩,⟨⟨Z983,Z4322,Z983,Z983⟩,⟨(R (R Z1628 u24 24) u64 64),Z5329,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2528 49),(R Z6418 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3242,(R Z7165 u71 71),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3512,(R Z7556 u64 64),(R u65 Z70 65)⟩,⟨(R u88 (R u72 Z1233 72) 88),(R (R Z4922 u12 12) u76 76),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨Z1936,Z5666,Z1936,Z1936⟩,⟨Z2778,Z6680,Z2778,Z2778⟩⟩,⟨⟨Z491,Z3763,(R Z7726 u64 64),Z491⟩,⟨Z1386,(R (R Z4997 u12 12) u76 76),Z1386,Z1386⟩,⟨(R u44 Z2199 44),(R Z6010 u68 68),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2973,(R Z6812 u68 68),Z2973,Z2973⟩⟩,⟨⟨Z830,(R (R Z4077 u12 12) u76 76),Z830,Z830⟩,⟨(R u93 Z1494 93),Z5173,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2365 109),Z6238,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u44 Z3066 44),(R Z7006 u70 70),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R Z1011 u24 24),Z4446,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5376,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2576 49),Z6499,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3306,Z7225,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3582,Z7594,(R u65 Z130 65)⟩,⟨Z1304,(R (R Z4940 u12 12) u76 76),Z1304,Z1304⟩,⟨(R u39 Z1983 39),Z5733,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u56 Z2796 56),(R Z6712 u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z530,Z3830,(R Z7770 u104 104),Z530⟩,⟨Z1410,(R (R Z5019 u12 12) u76 76),Z1410,Z1410⟩,⟨(R u44 Z2247 44),(R Z6064 u70 70),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2993,(R (R Z6840 u68 68) u104 104),Z2993,Z2993⟩⟩,⟨⟨Z908,(R (R Z4111 u12 12) u76 76),Z908,Z908⟩,⟨(R u29 Z1510 29),Z5217,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2435,Z6286,Z2435,Z2435⟩,⟨Z3100,(R Z7084 u71 71),Z3100,Z3100⟩⟩,⟨⟨(R u29 Z1056 29),Z4534,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1757,Z5426,Z1757,Z1757⟩,⟨(R u113 Z2614 113),(R Z6530 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3328,Z7318,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z269 u8 8),Z3633,Z7625,(R Z269 u8 8)⟩,⟨Z1335,(R (R Z4959 u12 12) u76 76),Z1335,Z1335⟩,⟨Z2083,Z5787,Z2083,Z2083⟩,⟨(R u56 Z2846 56),(R (R Z6744 u68 68) u71 71),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z564,Z3866,(R Z7815 u104 104),Z564⟩,⟨(R Z1438 u12 12),(R (R Z5046 u12 12) u76 76),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u109 Z2314 109),(R Z6120 u71 71),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3020,(R Z6870 u68 68),Z3020,Z3020⟩⟩,⟨⟨Z944,Z4210,Z944,Z944⟩,⟨(R u29 Z1566 29),Z5276,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2510 113),Z6384,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3182 u64 64),(R Z7122 u71 71),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z1117 u24 24),Z4620,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1818,Z5511,Z1818,Z1818⟩,⟨Z2668,Z6578,Z2668,Z2668⟩,⟨Z3405,Z7495,Z3405,Z3405⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3422,(R Z7500 u64 64),(R u1 Z8 1)⟩,⟨(R u88 Z1125 88),Z4671,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1824,Z5541,Z1824,Z1824⟩,⟨Z2678,Z6588,Z2678,Z2678⟩⟩,⟨⟨(R u39 Z315 39),Z3642,Z7630,(R u39 Z315 39)⟩,⟨Z1344,(R (R Z4965 u12 12) u76 76),Z1344,Z1344⟩,⟨(R u109 Z2115 109),Z5846,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R Z6753 u68 68),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3876,Z7844,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1446,(R (R Z5055 u12 12) u76 76),Z1446,Z1446⟩,⟨(R u109 Z2319 109),(R (R Z6138 u71 71) u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3026,(R Z6879 u68 68),Z3026,Z3026⟩⟩,⟨⟨Z959,Z4258,Z959,Z959⟩,⟨(R u93 Z1582 93),Z5296,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2515 113),Z6394,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3200,(R Z7139 u71 71),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3488,Z7536,(R u1 Z36 1)⟩,⟨(R u88 Z1175 88),(R (R Z4909 u12 12) u76 76),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5610,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u56 Z2747 56),Z6656,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R u65 Z447 65),Z3730,(R Z7708 u104 104),(R u65 Z447 65)⟩,⟨Z1362,(R (R Z4984 u12 12) u76 76),Z1362,Z1362⟩,⟨Z2182,(R Z5986 u68 68),Z2182,Z2182⟩,⟨Z2953,(R (R Z6798 u68 68) u104 104),Z2953,Z2953⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4058 u12 12) u76 76),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1483 29),Z5110,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2337 45),Z6194,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3048,(R Z6950 u70 70),Z3048,Z3048⟩⟩,⟨⟨Z989,Z4350,Z989,Z989⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5342,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u113 Z2549 113),Z6432,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3259,Z7204,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3531,Z7564,(R u1 Z90 1)⟩,⟨(R u88 (R u72 Z1244 72) 88),(R (R Z4927 u12 12) u76 76),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨Z1945,Z5695,Z1945,Z1945⟩,⟨(R Z2783 u120 120),(R Z6686 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z504,Z3774,(R Z7731 u64 64),Z504⟩,⟨Z1395,(R (R Z5003 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2232,(R Z6020 u68 68),Z2232,Z2232⟩,⟨Z2982,(R (R Z6817 u64 64) u68 68),Z2982,Z2982⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4085 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1499 93),Z5186,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2386 45),Z6254,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3079,(R Z7023 u70 70),Z3079,Z3079⟩⟩,⟨⟨(R u88 Z1022 88),Z4490,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1712,Z5383,Z1712,Z1712⟩,⟨(R u49 Z2587 49),Z6512,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R Z3316 u120 120),Z7245,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3593,Z7601,(R Z165 u12 12)⟩,⟨Z1316,(R (R Z4946 u12 12) u76 76),Z1316,Z1316⟩,⟨(R u39 Z1998 39),Z5754,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u39 Z2807 39),(R (R Z6722 u68 68) u70 70),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z551,Z3847,Z7783,Z551⟩,⟨Z1415,(R (R Z5026 u12 12) u76 76),Z1415,Z1415⟩,⟨(R u44 Z2263 44),(R Z6084 u70 70),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z2998,(R Z6850 u68 68),Z2998,Z2998⟩⟩,⟨⟨Z926,(R (R Z4118 u12 12) u76 76),Z926,Z926⟩,⟨(R u93 Z1533 93),Z5247,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2492 49),Z6358,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3105,(R Z7091 u71 71),Z3105,Z3105⟩⟩,⟨⟨(R u93 Z1077 93),Z4565,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1765,Z5462,Z1765,Z1765⟩,⟨Z2628,Z6546,Z2628,Z2628⟩,⟨Z3351,(R Z7352 u64 64),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3451,Z7516,(R u65 Z19 65)⟩,⟨(R Z1146 u70 70),Z4687,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1828,Z5550,Z1828,Z1828⟩,⟨(R u49 Z2682 49),(R Z6598 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u39 Z319 39),Z3651,Z7694,(R u39 Z319 39)⟩,⟨Z1348,(R (R Z4969 u12 12) u76 76),Z1348,Z1348⟩,⟨(R u109 Z2128 109),Z5942,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u49 Z2901 49),(R Z6761 u68 68),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z688,Z3880,(R Z7848 u64 64),Z688⟩,⟨Z1457,Z5068,Z1457,Z1457⟩,⟨(R u109 Z2323 109),(R Z6150 u71 71),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3031,(R (R Z6887 u70 70) u71 71),Z3031,Z3031⟩⟩,⟨⟨Z969,Z4277,Z969,Z969⟩,⟨(R u93 Z1592 93),Z5306,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2521 113),Z6406,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3208,(R (R Z7146 u71 71) u104 104),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3495,(R Z7541 u104 104),(R u1 Z40 1)⟩,⟨(R u88 Z1183 88),(R (R Z4914 u12 12) u76 76),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),Z5616,(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨Z2751,Z6664,Z2751,Z2751⟩⟩,⟨⟨Z466,Z3739,Z7718,Z466⟩,⟨Z1375,(R (R Z4989 u12 12) u76 76),Z1375,Z1375⟩,⟨(R Z2186 u108 108),(R Z5992 u68 68),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2964,(R Z6803 u68 68),Z2964,Z2964⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4065 u12 12) u76 76),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1487 93),Z5146,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2357 109),Z6212,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3052,(R Z6955 u70 70),Z3052,Z3052⟩⟩,⟨⟨Z997,Z4378,Z997,Z997⟩,⟨(R u88 (R u80 Z1649 80) 88),Z5358,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u113 Z2553 113),Z6440,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3291,Z7211,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3542,Z7583,(R u1 Z100 1)⟩,⟨(R u29 Z1267 29),(R (R Z4932 u12 12) u76 76),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z1971 u104 104),Z5708,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2787,Z6694,Z2787,Z2787⟩⟩,⟨⟨(R Z508 u76 76),Z3799,(R (R Z7747 u64 64) u104 104),(R Z508 u76 76)⟩,⟨Z1402,(R (R Z5009 u12 12) u76 76),Z1402,Z1402⟩,⟨(R Z2237 u108 108),(R (R Z6028 u64 64) u68 68),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2986,(R Z6833 u68 68),Z2986,Z2986⟩⟩,⟨⟨Z883,(R (R Z4095 u12 12) u76 76),Z883,Z883⟩,⟨(R u29 Z1503 29),Z5197,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6270,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3085,(R Z7040 u71 71),Z3085,Z3085⟩⟩,⟨⟨Z1030,Z4506,Z1030,Z1030⟩,⟨Z1737,Z5389,Z1737,Z1737⟩,⟨(R u49 Z2591 49),Z6519,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3320,(R Z7270 u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3615,(R Z7606 u104 104),(R u1 Z200 1)⟩,⟨Z1322,(R (R Z4951 u12 12) u76 76),Z1322,Z1322⟩,⟨(R u56 (R u39 Z2033 39) 56),Z5774,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R Z2835 u120 120),(R (R Z6734 u68 68) u71 71),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z557,Z3852,(R Z7803 u104 104),Z557⟩,⟨Z1422,(R (R Z5037 u12 12) u76 76),Z1422,Z1422⟩,⟨(R u45 Z2297 45),(R Z6094 u70 70),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3005,(R Z6854 u68 68),Z3005,Z3005⟩⟩,⟨⟨Z932,Z4146,Z932,Z932⟩,⟨Z1553,Z5258,Z1553,Z1553⟩,⟨(R u49 Z2497 49),Z6366,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7098 u71 71),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1091,Z4583,Z1091,Z1091⟩,⟨Z1800,Z5472,Z1800,Z1800⟩,⟨(R u56 Z2640 56),Z6554,(R u56 Z2640 56),(R u56 Z2640 56)⟩,⟨Z3357,(R (R Z7376 u64 64) u104 104),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3456,Z7520,(R u65 Z24 65)⟩,⟨Z1165,Z4706,Z1165,Z1165⟩,⟨(R u44 Z1832 44),Z5576,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2719 113),(R Z6610 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3682,Z7699,(R u1 Z408 1)⟩,⟨Z1353,(R (R Z4974 u12 12) u76 76),Z1353,Z1353⟩,⟨Z2146,(R (R Z5960 u68 68) u71 71),Z2146,Z2146⟩,⟨(R u113 Z2928 113),(R Z6768 u68 68),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z709 80),Z3884,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R Z1464 u76 76),Z5078,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u109 Z2328 109),(R Z6162 u71 71),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3035,(R (R Z6895 u70 70) u71 71),Z3035,Z3035⟩⟩,⟨⟨Z979,Z4302,Z979,Z979⟩,⟨Z1604,Z5320,Z1604,Z1604⟩,⟨(R u49 Z2525 49),Z6412,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3234 u64 64),(R (R (R Z7151 u64 64) u71 71) u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3503,(R (R Z7545 u64 64) u104 104),(R u1 Z44 1)⟩,⟨(R u88 Z1229 88),(R (R Z4919 u12 12) u76 76),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u109 Z1906 109),Z5653,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2769,Z6674,Z2769,Z2769⟩⟩,⟨⟨(R Z481 u12 12),Z3759,Z7723,(R Z481 u12 12)⟩,⟨Z1381,(R (R Z4993 u12 12) u76 76),Z1381,Z1381⟩,⟨(R u44 Z2191 44),(R (R Z6000 u68 68) u104 104),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z2969,(R Z6808 u68 68),Z2969,Z2969⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z4071 u12 12) u76 76),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u93 Z1491 93),Z5156,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2362 109),Z6226,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u44 Z3060 44),(R (R Z6991 u64 64) u70 70),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨Z1004,Z4430,Z1004,Z1004⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5372,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2557 113),Z6494,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3297,Z7217,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3572,(R Z7587 u64 64),(R u1 Z104 1)⟩,⟨(R u93 Z1292 93),(R (R Z4937 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z1975 u70 70),Z5715,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R u56 Z2792 56),Z6704,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z512,Z3826,(R Z7762 u64 64),Z512⟩,⟨Z1407,(R (R Z5015 u12 12) u76 76),Z1407,Z1407⟩,⟨Z2241,(R Z6052 u70 70),Z2241,Z2241⟩,⟨Z2990,(R Z6837 u68 68),Z2990,Z2990⟩⟩,⟨⟨Z905,(R (R Z4102 u12 12) u76 76),Z905,Z905⟩,⟨(R u29 Z1507 29),Z5207,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2420 109),Z6280,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3093,(R (R Z7060 u71 71) u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u29 Z1044 29),Z4519,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1753,Z5409,Z1753,Z1753⟩,⟨(R u113 Z2605 113),Z6526,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3325,Z7311,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z265,Z3619,Z7618,Z265⟩,⟨Z1329,(R (R Z4955 u12 12) u76 76),Z1329,Z1329⟩,⟨(R u56 Z2042 56),Z5781,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R Z2839 u103 103),(R (R Z6739 u68 68) u71 71),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z561 u76 76),Z3857,(R (R Z7807 u64 64) u104 104),(R Z561 u76 76)⟩,⟨Z1431,(R (R Z5042 u12 12) u76 76),Z1431,Z1431⟩,⟨(R u45 Z2305 45),(R Z6108 u71 71),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3012,(R (R Z6860 u68 68) u104 104),Z3012,Z3012⟩⟩,⟨⟨Z941,Z4194,Z941,Z941⟩,⟨(R u29 Z1557 29),Z5272,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2507 113),Z6378,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3158,(R Z7104 u71 71),Z3158,Z3158⟩⟩,⟨⟨Z1105,Z4615,Z1105,Z1105⟩,⟨(R Z1814 u103 103),Z5500,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2652,Z6564,Z2652,Z2652⟩,⟨Z3375,Z7491,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3463,(R Z7530 u64 64),(R u65 Z28 65)⟩,⟨(R Z1170 u24 24),(R (R Z4905 u12 12) u76 76),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u44 Z1836 44),Z5588,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u56 Z2736 56),(R Z6624 u104 104),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u65 Z434 65),Z3706,Z7703,(R u65 Z434 65)⟩,⟨Z1357,(R (R Z4979 u12 12) u76 76),Z1357,Z1357⟩,⟨(R u44 Z2152 44),(R Z5974 u68 68),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2942,(R Z6793 u68 68),Z2942,Z2942⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4050 u12 12) u76 76),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1473 29),Z5097,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2332 45),Z6178,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3043,(R Z6904 u70 70),Z3043,Z3043⟩⟩,⟨⟨Z984,Z4326,Z984,Z984⟩,⟨(R (R Z1629 u16 16) u64 64),Z5330,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2529 49),(R Z6420 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3244,(R Z7168 u71 71),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3517,Z7559,(R u65 Z71 65)⟩,⟨(R u88 (R u72 Z1235 72) 88),(R (R Z4923 u12 12) u76 76),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z1937,Z5669,Z1937,Z1937⟩,⟨Z2779,Z6681,Z2779,Z2779⟩⟩,⟨⟨Z492,Z3764,Z7727,Z492⟩,⟨Z1388,(R (R Z4999 u12 12) u76 76),Z1388,Z1388⟩,⟨Z2209,(R Z6012 u68 68),Z2209,Z2209⟩,⟨Z2975,(R Z6813 u68 68),Z2975,Z2975⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4078 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1495 93),Z5175,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2382,Z6240,Z2382,Z2382⟩,⟨Z3067,(R (R Z7008 u64 64) u70 70),Z3067,Z3067⟩⟩,⟨⟨(R Z1015 u24 24),Z4450,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5377,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2577 49),Z6500,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R Z3312 u120 120),Z7238,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3585,(R Z7596 u64 64),(R (R Z139 u68 68) u71 71)⟩,⟨Z1307,(R (R Z4941 u12 12) u76 76),Z1307,Z1307⟩,⟨(R u39 Z1984 39),Z5736,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u56 (R u39 Z2797 39) 56),(R (R (R Z6713 u68 68) u70 70) u71 71),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z531,Z3832,(R Z7771 u104 104),Z531⟩,⟨Z1411,(R (R Z5020 u12 12) u76 76),Z1411,Z1411⟩,⟨(R u44 Z2248 44),(R (R Z6072 u70 70) u104 104),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z2994,(R Z6842 u68 68),Z2994,Z2994⟩⟩,⟨⟨Z920,(R (R Z4113 u12 12) u76 76),Z920,Z920⟩,⟨(R u93 Z1527 93),Z5225,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6288,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3101 u108 108),(R Z7085 u71 71),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u29 Z1057 29),Z4546,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1759,Z5433,Z1759,Z1759⟩,⟨(R u113 Z2615 113),(R Z6531 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3333,Z7323,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),Z3635,(R Z7626 u64 64),(R Z270 u8 8)⟩,⟨Z1336,(R (R Z4960 u12 12) u76 76),Z1336,Z1336⟩,⟨(R u45 Z2084 45),Z5788,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u56 Z2852 56),(R (R Z6745 u68 68) u71 71),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z618,Z3868,(R (R Z7816 u64 64) u104 104),Z618⟩,⟨(R Z1439 u12 12),(R (R Z5048 u12 12) u76 76),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u109 Z2315 109),(R Z6126 u71 71),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3021,(R (R Z6873 u64 64) u68 68),Z3021,Z3021⟩⟩,⟨⟨Z953,Z4229,Z953,Z953⟩,⟨(R u29 Z1567 29),Z5283,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2511 113),Z6386,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3183,(R Z7124 u71 71),Z3183,Z3183⟩⟩,⟨⟨(R Z1118 u24 24),Z4649,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u44 Z1820 44),Z5526,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2669,Z6580,Z2669,Z2669⟩,⟨Z3412,Z7496,Z3412,Z3412⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34562 ok34562)
