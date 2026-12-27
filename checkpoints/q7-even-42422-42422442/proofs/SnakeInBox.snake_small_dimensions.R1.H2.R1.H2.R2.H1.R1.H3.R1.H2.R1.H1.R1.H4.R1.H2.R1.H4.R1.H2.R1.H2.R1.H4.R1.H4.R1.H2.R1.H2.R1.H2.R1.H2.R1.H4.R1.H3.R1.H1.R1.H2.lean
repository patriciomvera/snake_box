import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s32051 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2056435) (lf 8560226076996030562318) (lf 57349)) (node (lf 18143888187405) (lf 117660831105064) (lf 18143888187405) (lf 18143888187405)) (node (lf 2056383) (lf 954862082686615592) (lf 2056383) (lf 2056383)) (node (lf 5973401673) (lf 118757658394656) (lf 5973401673) (lf 5973401673))) (node (node (lf 13356032135) (lf 3260709) (lf 1044926379994693664) (lf 13356032135)) (node (lf 30239724216359) (lf 112158642372675) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412670170696942895236) (lf 8264952088618760306734) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8523604055) (lf 1130534362850115672) (lf 8523604055) (lf 8523604055))) (node (node (lf 5435940877) (lf 3424597) (lf 9076861023945032040484) (lf 5435940877)) (node (lf 12819226791) (lf 900803496679899160) (lf 12819226791) (lf 12819226791)) (node (lf 1679563) (lf 900825487046672448) (lf 1679563) (lf 1679563)) (node (lf 7449944167) (lf 7969732104954111623176) (lf 7449944167) (lf 7449944167))) (node (node (lf 100615985504407) (lf 918823944382414872) (lf 9076897092324469669996) (lf 100615985504407)) (node (lf 30239992635415) (lf 900805695703154716) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430134419) (lf 1130537656016338952) (lf 14430134419) (lf 14430134419)) (node (lf 1941713) (lf 1098955282677235724) (lf 1941713) (lf 1941713)))) (node (node (node (lf 1204363) (lf 3162371) (lf 7674584206371291693076) (lf 1204363)) (node (lf 86441664234464075638292494) (lf 94568939749420) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12953559221) (lf 963880277192015912) (lf 12953559221) (lf 12953559221)) (node (lf 119311441666201) (lf 1130517866685792292) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 109960357789828) (lf 3457325) (lf 1098986069003108384) (lf 109960357789828)) (node (lf 57727112241161) (lf 10939777148) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166964805) (lf 918829989951537198) (lf 48933166964805) (lf 48933166964805)) (node (lf 1013431976714764496) (lf 5239505895649074839560) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 10134659219) (lf 3375457) (lf 9076897053841562697766) (lf 10134659219)) (node (lf 3557187603) (lf 6346391615862070296604) (lf 3557187603) (lf 3557187603)) (node (lf 130305886871749) (lf 8265105225299742343240) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040911015) (lf 8707691939896383438856) (lf 16040911015) (lf 16040911015))) (node (node (lf 7896026205551489900678) (lf 783715955829489692) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135802102669463) (lf 783713199668396062) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704738771141) (lf 972862741059141644) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727329415253) (lf 8560117989505461846028) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 4630814725) (lf 3326217) (lf 738672804677025814) (lf 4630814725)) (node (lf 35736342749209) (lf 100066497904694) (lf 35736342749209) (lf 35736342749209)) (node (lf 8523341855) (lf 123153758814248) (lf 8523341855) (lf 8523341855)) (node (lf 1810635) (lf 1130517868027969592) (lf 1810635) (lf 1810635))) (node (node (lf 42334217674763) (lf 3391803) (lf 1108019656671526944) (lf 42334217674763)) (node (lf 1417261) (lf 810731499300388888) (lf 1417261) (lf 1417261)) (node (lf 48933703852041) (lf 900818889976905780) (lf 48933703852041) (lf 48933703852041)) (node (lf 1990887) (lf 6789041405042750504968) (lf 1990887) (lf 1990887))) (node (node (lf 99516071190675) (lf 3309933) (lf 9002902928456405270596) (lf 99516071190675)) (node (lf 64325255864357) (lf 85770228793372) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027415751) (lf 963886876946251860) (lf 14027415751) (lf 14027415751)) (node (lf 16040943787) (lf 9076734907762302648328) (lf 16040943787) (lf 16040943787))) (node (node (lf 48929945329673) (lf 85770363232284) (lf 48929945329673) (lf 48929945329673)) (node (lf 31339772715033) (lf 8264961087021922041886) (lf 31339772715033) (lf 31339772715033)) (node (lf 65426780905495) (lf 1130533258372415502) (lf 65426780905495) (lf 65426780905495)) (node (lf 65428660084791) (lf 9076861010750892507148) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 4764803079) (lf 3424537) (lf 9076861016248450646038) (lf 4764803079)) (node (lf 1400995) (lf 918844280247222307) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 900814491796176940) (lf 1630403) (lf 1630403)) (node (lf 6510321693) (lf 1130517868967493702) (lf 6510321693) (lf 6510321693))) (node (node (lf 7527046286980775231620) (lf 3211591) (lf 8707745998485074772004) (lf 7527046286980775231620)) (node (lf 15906349229) (lf 7379508360984463310872) (lf 15906349229) (lf 15906349229)) (node (lf 119311039013061) (lf 7527172402059630149686) (lf 119311039013061) (lf 119311039013061)) (node (lf 7315693605) (lf 7969669054559328321544) (lf 7315693605) (lf 7315693605))) (node (node (lf 7822230218758660702340) (lf 3416479) (lf 8560262136579375169606) (lf 7822230218758660702340)) (node (lf 134702591025317) (lf 7527082315773431414812) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510223433) (lf 137997836353544) (lf 6510223433) (lf 6510223433)) (node (lf 1957999) (lf 7231790286609372577804) (lf 1957999) (lf 1957999))) (node (node (lf 101715094446217) (lf 86869740642334) (lf 101715094446217) (lf 101715094446217)) (node (lf 105565532897460) (lf 963857189998084126) (lf 105565532897460) (lf 105565532897460)) (node (lf 118211661586583) (lf 85222217744406) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986815033) (lf 6125057700878335901710) (lf 7986815033) (lf 7986815033))))) (node (node (node (node (lf 548871) (lf 8523800687) (lf 675621310113693716) (lf 548871)) (node (lf 85837127663781805736280076) (lf 10939777064) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2056363) (lf 900819985864507432) (lf 2056363) (lf 2056363)) (node (lf 5973385289) (lf 138004682096672) (lf 5973385289) (lf 5973385289))) (node (node (lf 2751537159) (lf 3211559) (lf 891813885987192864) (lf 2751537159)) (node (lf 88859811120682653817520134) (lf 116556554731587) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027736542807803314182) (lf 8264961095818015064110) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1843423) (lf 1130534363923857512) (lf 1843423) (lf 1843423))) (node (node (lf 2214699017) (lf 3408215) (lf 9076626837863919976486) (lf 2214699017)) (node (lf 16040452239) (lf 918817895323631640) (lf 16040452239) (lf 16040452239)) (node (lf 1663115) (lf 954868682440998976) (lf 1663115) (lf 1663115)) (node (lf 7986864231) (lf 6789149491433807593480) (lf 7986864231) (lf 7986864231))) (node (node (lf 118209782161559) (lf 963853888912908312) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104730989123407855638) (lf 8265060165114212745244) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327403610181) (lf 76967961649164) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986913395) (lf 7231862344203410636812) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1597587) (lf 3260675) (lf 7969741118750436147220) (lf 1597587)) (node (lf 105014031999119) (lf 95668451393582) (lf 105014031999119) (lf 105014031999119)) (node (lf 12685058205) (lf 954875276826345512) (lf 12685058205) (lf 12685058205)) (node (lf 123709622395033) (lf 1130504672680280102) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 1138699) (lf 3440943) (lf 1107994367903711264) (lf 1138699)) (node (lf 57728185999369) (lf 702645107438092312) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874311) (lf 1008901982364893230) (lf 57729796874311) (lf 57729796874311)) (node (lf 123709958062288) (lf 6124949611188743929864) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 14161207443) (lf 3162467) (lf 8707746009480191049784) (lf 14161207443)) (node (lf 12282405043) (lf 7526983236581629083676) (lf 12282405043) (lf 12282405043)) (node (lf 114912724033677) (lf 1008916276150272072) (lf 114912724033677) (lf 114912724033677)) (node (lf 9076870068535266164902) (lf 7674728314962298044424) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13745439023113) (lf 864776894858919964) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925158) (lf 86869740421150) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704470204565) (lf 1130533258238197772) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852433461) (lf 8560172032700990390284) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 13221568645) (lf 3490065) (lf 936831191234117654) (lf 13221568645)) (node (lf 35736342732825) (lf 918839882200670272) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819292335) (lf 7895990184446622285868) (lf 12819292335) (lf 12819292335)) (node (lf 1827019) (lf 1130533261190987832) (lf 1827019) (lf 1827019))) (node (node (lf 5167751181) (lf 3522875) (lf 7969741127546529169444) (lf 5167751181)) (node (lf 11068316684945203691532) (lf 954846689523728408) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 99135164195684672269221896) (lf 918833288486420532) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925315) (lf 5534689829625983565832) (lf 1925315) (lf 1925315))) (node (node (lf 86321931657349) (lf 3244399) (lf 9076734940747651481668) (lf 86321931657349)) (node (lf 93091568025198314593337380) (lf 7379472334386467536924) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 13624729743) (lf 1008923972597448790) (lf 13624729743) (lf 13624729743)) (node (lf 68726792478765) (lf 9003056017858387312648) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 48932092911641) (lf 783715955963707422) (lf 48932092911641) (lf 48932092911641)) (node (lf 35737953542169) (lf 864777998329970718) (lf 35737953542169) (lf 35737953542169)) (node (lf 103367511432038939215052822) (lf 85222083526676) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 135805928128694) (lf 6051207674188580175886) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 2617434119) (lf 3440925) (lf 891802890870751264) (lf 2617434119)) (node (lf 24741763391493) (lf 963880277192015939) (lf 24741763391493) (lf 24741763391493)) (node (lf 46734412161093) (lf 8265060173910305767468) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369933) (lf 1130534361642156102) (lf 8389369933) (lf 8389369933))) (node (node (lf 3154239499) (lf 3342663) (lf 8560226089090658467876) (lf 3154239499)) (node (lf 8707709974640019669132) (lf 7084369463003828371480) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119310502109321) (lf 900819989488533558) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906709733) (lf 828737101985218568) (lf 15906709733) (lf 15906709733))) (node (node (lf 30238650343447) (lf 3383707) (lf 8560262142076933308496) (lf 30238650343447)) (node (lf 6936804533563976614036) (lf 7896026204447548293148) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1712333) (lf 1130494775062216712) (lf 1712333) (lf 1712333)) (node (lf 1648378493627318318) (lf 8707529812508821061644) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 828746454143238280) (lf 107213926793256) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499763) (lf 86869875327006) (lf 499763) (lf 499763)) (node (lf 9076798002144061571270) (lf 1130531059885998102) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 958521) (lf 7674584203072756809742) (lf 958521) (lf 958521))))) (node (node (node (node (lf 1138821) (lf 8523849793) (lf 828743699054985236) (lf 1138821)) (node (lf 846763051944411276) (lf 810742501865848876) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362575917) (lf 100064014286888) (lf 4362575917) (lf 4362575917)) (node (lf 6510288921) (lf 135250333057056) (lf 6510288921) (lf 6510288921))) (node (node (lf 4899151881) (lf 3375401) (lf 1062950674377408544) (lf 4899151881)) (node (lf 1035923583015338118) (lf 117658683949142) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15503794375) (lf 864786794288775214) (lf 15503794375) (lf 15503794375)) (node (lf 1826975) (lf 1130534364192292972) (lf 1826975) (lf 1826975))) (node (node (lf 1224996691770441736) (lf 3178841) (lf 7674737338654227218470) (lf 1224996691770441736)) (node (lf 8781505959233624260750) (lf 954846692342661144) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535388872717) (lf 1008911878103760960) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798631) (lf 8707610875103090622472) (lf 7986798631) (lf 7986798631))) (node (node (lf 100615985488007) (lf 89620399243288) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107957927) (lf 954848891231698972) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400632900) (lf 738667312957390860) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662547) (lf 9076536751577721241612) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 7674737328758622568468) (lf 1409359877)) (node (lf 999903581552459926) (lf 918833290969448500) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592311) (lf 112158642372648) (lf 4362592311) (lf 4362592311)) (node (lf 1008925627771322520) (lf 1130517866820010022) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 13624254603) (lf 3522869) (lf 1107999865461932064) (lf 13624254603)) (node (lf 10920940896786378424328) (lf 8264843990133075312664) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 57729259986953) (lf 7822284277342989189172) (lf 57729259986953) (lf 57729259986953)) (node (lf 827459) (lf 7674476113383164837896) (lf 827459) (lf 827459))) (node (node (lf 46731190542357) (lf 3342691) (lf 8707800052675719594040) (lf 46731190542357)) (node (lf 8929043885775664726162) (lf 711654511487467548) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130305886822541) (lf 954875279644983372) (lf 130305886822541) (lf 130305886822541)) (node (lf 7047028777) (lf 9076680864566774104072) (lf 7047028777) (lf 7047028777))) (node (node (lf 31338296188951) (lf 918820090991370268) (lf 31338296188951) (lf 31338296188951)) (node (lf 9076653868811560468630) (lf 7084333437505344225310) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9002984002601856041108) (lf 85221680873486) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 134706416484532) (lf 8781587004781436207116) (lf 134706416484532) (lf 134706416484532)))) (node (node (node (lf 11074183301) (lf 3277077) (lf 7231862349700968775702) (lf 11074183301)) (node (lf 4362346521) (lf 963875879145463872) (lf 4362346521) (lf 4362346521)) (node (lf 12953575609) (lf 8264952087519248678956) (lf 12953575609) (lf 12953575609)) (node (lf 2056403) (lf 1130512371275055172) (lf 2056403) (lf 2056403))) (node (node (lf 112711552835723) (lf 3547567) (lf 7231952429390097743908) (lf 112711552835723)) (node (lf 11068532865973856010252) (lf 6420241640352802766872) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128106595147973) (lf 963869284625989684) (lf 128106595147973) (lf 128106595147973)) (node (lf 8929278100447367282850) (lf 7305577260705321746440) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 117108257235077) (lf 3482023) (lf 9003056050843736145988) (lf 117108257235077)) (node (lf 101716973740197) (lf 774704906270769180) (lf 101716973740197) (lf 101716973740197)) (node (lf 999913480043151502) (lf 698134917183275016) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 13429788191944845590572) (lf 639588115048153100) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 84628054252200188107210760) (lf 819741998096760862) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 3825639449) (lf 900806795349000222) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748119) (lf 1130512368053829652) (lf 119311441748119) (lf 119311441748119)) (node (lf 974965) (lf 828740400520101902) (lf 974965) (lf 974965)))) (node (node (node (lf 10134560903) (lf 3359007) (lf 1062939679260966944) (lf 10134560903)) (node (lf 99517413499013) (lf 954875282128011340) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115941660810297348) (lf 8265105209906579554348) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101305037) (lf 1044949473161969744) (lf 15101305037) (lf 15101305037))) (node (node (lf 10671480971) (lf 3490121) (lf 9076734923155465437220) (lf 10671480971)) (node (lf 61027123585063) (lf 7379562404179991855128) (lf 61027123585063) (lf 61027123585063)) (node (lf 128107668906121) (lf 8265105215404137693238) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443613413) (lf 972852292208558088) (lf 16443613413) (lf 16443613413))) (node (node (lf 84022336846697872777953286) (lf 702645109250031640) (lf 9076843033735778336848) (lf 84022336846697872777953286)) (node (lf 9002857884217955877012) (lf 7527136358968959959068) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14027432137) (lf 1130512367248523272) (lf 14027432137) (lf 14027432137)) (node (lf 16040960233) (lf 747674506507845644) (lf 16040960233) (lf 16040960233))) (node (node (lf 972878684850651272) (lf 100066497314856) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 94905178124558540946620442) (lf 900815587817930792) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9076798002144061472918) (lf 91262015504411) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 860249) (lf 9002749776382260445198) (lf 860249) (lf 860249))))) (node (node (node (node (lf 1138823) (lf 1024097) (lf 1107966880112705556) (lf 1138823)) (node (lf 8117414155484147122316) (lf 918828892922937388) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8389107765) (lf 105561438289960) (lf 8389107765) (lf 8389107765)) (node (lf 119311441764553) (lf 747687706351681572) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 110511187370119) (lf 3506473) (lf 936856480001851424) (lf 110511187370119)) (node (lf 22542605918217) (lf 123158389555296) (lf 22542605918217) (lf 22542605918217)) (node (lf 14430036103) (lf 8265042160611307880494) (lf 14430036103) (lf 14430036103)) (node (lf 6510288929) (lf 1130537662861443182) (lf 6510288929) (lf 6510288929))) (node (node (lf 1225023081257467912) (lf 3440987) (lf 8707908129171172032550) (lf 1225023081257467912)) (node (lf 1581229) (lf 1008889887736987672) (lf 1581229) (lf 1581229)) (node (lf 100344237589254090412032012) (lf 918844283602698312) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257863) (lf 7305739390291907379208) (lf 15638257863) (lf 15638257863))) (node (node (lf 6715326495144419672198) (lf 89620666974236) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015777091735) (lf 1008892086760243228) (lf 105015777091735) (lf 105015777091735)) (node (lf 117112149942421) (lf 1130511268005314572) (lf 117112149942421) (lf 117112149942421)) (node (lf 9224480056519836713138) (lf 9076545758776975998988) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 9003056024455457079316) (lf 2483134469)) (node (lf 2214846493) (lf 98966986276916) (lf 2214846493) (lf 2214846493)) (node (lf 4228309023) (lf 1008923970718318632) (lf 4228309023) (lf 4228309023)) (node (lf 1007699) (lf 1130534359494672422) (lf 1007699) (lf 1007699))) (node (node (lf 1155085) (lf 3473719) (lf 1099005860212703264) (lf 1155085)) (node (lf 11611234443) (lf 7084261376612771282968) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745221) (lf 7822320306140008218676) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990885) (lf 9076428662987640897544) (lf 1990885) (lf 1990885))) (node (node (lf 83418980732527781374738436) (lf 3342697) (lf 9076861034940148318264) (lf 83418980732527781374738436)) (node (lf 64325255864371) (lf 864776894657396764) (lf 64325255864371) (lf 64325255864371)) (node (lf 8707800064226900869260) (lf 1008918475173527628) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 128108541542600) (lf 7969930263337716285448) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 18143619751945) (lf 89620667662364) (lf 18143619751945) (lf 18143619751945)) (node (lf 31339772813337) (lf 7379508364282998194206) (lf 31339772813337) (lf 31339772813337)) (node (lf 65426915254343) (lf 1130511268139532302) (lf 65426915254343) (lf 65426915254343)) (node (lf 2023543) (lf 9002983962463372509196) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1105927) (lf 3227927) (lf 9076536757075279380502) (lf 1105927)) (node (lf 319523) (lf 105561438314560) (lf 319523) (lf 319523)) (node (lf 581699) (lf 7527172396562072010796) (lf 581699) (lf 581699)) (node (lf 1810525) (lf 1130533261996294212) (lf 1810525) (lf 1810525))) (node (node (lf 774704907278172292) (lf 3260741) (lf 7305793448880598712356) (lf 774704907278172292)) (node (lf 12684992677) (lf 8264925054926368129048) (lf 12684992677) (lf 12684992677)) (node (lf 114912455614601) (lf 7379562420672666271798) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047258181) (lf 8707529810309797806088) (lf 7047258181) (lf 7047258181))) (node (node (lf 117110136348821) (lf 3449251) (lf 7969930297422576746566) (lf 117110136348821)) (node (lf 103916265447589) (lf 8264925057125391384604) (lf 103916265447589) (lf 103916265447589)) (node (lf 1071978770662473870) (lf 1130484879457419272) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 15906676941) (lf 7674485122781442850828) (lf 15906676941) (lf 15906676941))) (node (node (lf 119307280507029) (lf 963857187447791646) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115288719541) (lf 8265096195010743402526) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804250415303) (lf 1130531059751780372) (lf 135804250415303) (lf 135804250415303)) (node (lf 974953) (lf 972855590743441422) (lf 974953) (lf 974953)))) (node (node (node (lf 11208351879) (lf 3490079) (lf 828753594659684384) (lf 11208351879)) (node (lf 1026915284114751620) (lf 112161125793868) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377247941) (lf 1008900882987483180) (lf 125908377247941) (lf 125908377247941)) (node (lf 14832738461) (lf 1130537660848177232) (lf 14832738461) (lf 14832738461))) (node (node (lf 11745353871) (lf 3457357) (lf 9002983975657512042532) (lf 11745353871)) (node (lf 11142328850567594852366) (lf 864774699795087384) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8560262138234951729288) (lf 100064014860342) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547813) (lf 1107960283042938888) (lf 16443547813) (lf 16443547813))) (node (node (lf 87421443301523) (lf 864774695835664408) (lf 9076861052532334362712) (lf 87421443301523)) (node (lf 31339772796951) (lf 864776898818342940) (lf 31339772796951) (lf 31339772796951)) (node (lf 14430150867) (lf 1044920334828765192) (lf 14430150867) (lf 14430150867)) (node (lf 1958121) (lf 936825693675978764) (lf 1958121) (lf 1958121))) (node (node (lf 1302683) (lf 109964249595944) (lf 1302683) (lf 1302683)) (node (lf 2056381) (lf 95665967710248) (lf 2056381) (lf 2056381)) (node (lf 5973401685) (lf 138001863180320) (lf 5973401685) (lf 5973401685)) (node (lf 13872483031964266987576) (lf 9076545759876487626766) (lf 13872483031964266987576) (lf 13872483031964266987576)))))) (node (node (node (node (node (lf 155653) (lf 2056427) (lf 9076734911060837531662) (lf 155653)) (node (lf 85835946946058649289785356) (lf 123156241842216) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1466539) (lf 1008905279020367912) (lf 1466539) (lf 1466539)) (node (lf 48934106505241) (lf 127553751547936) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 7305658333200028598407) (lf 3309861) (lf 1062940778772611104) (lf 7305658333200028598407)) (node (lf 25841275035655) (lf 112163273293900) (lf 25841275035655) (lf 25841275035655)) (node (lf 8412670172895966150788) (lf 810743598760230958) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6376054815) (lf 1130537661385048152) (lf 6376054815) (lf 6376054815))) (node (node (lf 2214715401) (lf 3473749) (lf 9076897052742051069988) (lf 2214715401)) (node (lf 11745419407) (lf 900803496814116888) (lf 11745419407) (lf 11745419407)) (node (lf 15772262603) (lf 918839885421969472) (lf 15772262603) (lf 15772262603)) (node (lf 7986815079) (lf 8560027915313891016712) (lf 7986815079) (lf 7986815079))) (node (node (lf 118208171548823) (lf 918817891968114712) (lf 118208171548823) (lf 118208171548823)) (node (lf 65424633159703) (lf 900805695837372444) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309182611) (lf 1130538755527983112) (lf 16309182611) (lf 16309182611)) (node (lf 1908945) (lf 1107962482066194444) (lf 1908945) (lf 1908945)))) (node (node (node (lf 1335435) (lf 3187075) (lf 7969732111551181389844) (lf 1335435)) (node (lf 86441664369572614550798358) (lf 94568939765804) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953559213) (lf 1008916274136809512) (lf 12953559213) (lf 12953559213)) (node (lf 123709622493385) (lf 1044925283906158628) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 900803497552822404) (lf 3506477) (lf 1107993268392067104) (lf 900803497552822404)) (node (lf 31338833158153) (lf 8456732739) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259987013) (lf 8265096203806836424750) (lf 57729259987013) (lf 57729259987013)) (node (lf 1013431976714764496) (lf 5460866824533992112136) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 12013707411) (lf 3408225) (lf 7305793459875714990136) (lf 12013707411)) (node (lf 7717953587) (lf 6641539521041959993372) (lf 7717953587) (lf 7717953587)) (node (lf 112713566560397) (lf 963880279742267464) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781959) (lf 9002839845076273135624) (lf 16577781959) (lf 16577781959))) (node (node (lf 7896026205551422750854) (lf 810737553593761820) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015642742935) (lf 864777994169024542) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311307415701) (lf 1130522263121756172) (lf 119311307415701) (lf 119311307415701)) (node (lf 68727329415221) (lf 8707691942095406694412) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 9463472261) (lf 3375377) (lf 747680004065984534) (lf 9463472261)) (node (lf 4362346527) (lf 100064014393398) (lf 4362346527) (lf 4362346527)) (node (lf 12953575607) (lf 8456732712) (lf 12953575607) (lf 12953575607)) (node (lf 2056413) (lf 1130522266074546232) (lf 2056413) (lf 2056413))) (node (node (lf 3020005381) (lf 3440955) (lf 6789149506826970382372) (lf 3020005381)) (node (lf 59926403964965) (lf 819738698689347608) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874249) (lf 7822338320538517733428) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892547) (lf 8559928836122088685576) (lf 1892547) (lf 1892547))) (node (node (lf 117108257235091) (lf 3342701) (lf 7969930296323065118788) (lf 117108257235091)) (node (lf 64325255864341) (lf 85770363011100) (lf 64325255864341) (lf 64325255864341)) (node (lf 16040730823) (lf 1008922873085821012) (lf 16040730823) (lf 16040730823)) (node (lf 9224444023324234301610) (lf 8560262102494514708488) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 48932092846101) (lf 107212853723164) (lf 48932092846101) (lf 48932092846101)) (node (lf 3825655849) (lf 7379562407478526738462) (lf 3825655849) (lf 3825655849)) (node (lf 103367511432038939215151174) (lf 1130534357884059662) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826975031351) (lf 9076897039547911536652) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1543626759) (lf 3473689) (lf 747687700647411744) (lf 1543626759)) (node (lf 1466531) (lf 918844280247222339) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 900814491930394668) (lf 1663171) (lf 1663171)) (node (lf 6241820749) (lf 1130522267014070342) (lf 6241820749) (lf 6241820749))) (node (node (lf 918828892453707908) (lf 3227975) (lf 7674737337554715590692) (lf 918828892453707908)) (node (lf 15906218125) (lf 7896017195049270280216) (lf 15906218125) (lf 15906218125)) (node (lf 128107132035269) (lf 7896107283534492270646) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564549) (lf 8559964864919107715080) (lf 7852564549) (lf 7852564549))) (node (node (lf 7822230220957683957892) (lf 3441021) (lf 9003056051943247773766) (lf 7822230220957683957892)) (node (lf 134702591025301) (lf 8264952078723155656732) (lf 134702591025301) (lf 134702591025301)) (node (lf 1513262256791060552) (lf 738675560167014408) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 69826438324271) (lf 7305577262904345001996) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 119307280490633) (lf 89620801896478) (lf 119307280490633) (lf 119307280490633)) (node (lf 101717040857240) (lf 963857190132301854) (lf 101717040857240) (lf 101717040857240)) (node (lf 135804116164759) (lf 137998775877654) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986683961) (lf 6789140487533087719438) (lf 7986683961) (lf 7986683961))))) (node (node (node (node (lf 286739) (lf 115457101795695841518534718) (lf 6789077440436839301140) (lf 286739)) (node (lf 85837127663780156267462668) (lf 8456265768) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056347) (lf 918834384642424872) (lf 2056347) (lf 2056347)) (node (lf 48933972287513) (lf 134150821412896) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 4899020807) (lf 3260711) (lf 936849882931986464) (lf 4899020807)) (node (lf 88859811120685952352403462) (lf 116561319788628) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 819750798014988334) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101321375) (lf 1099005862830047336) (lf 15101321375) (lf 15101321375))) (node (node (lf 5435924489) (lf 3424599) (lf 7674728331454972461094) (lf 5435924489)) (node (lf 96218744414351) (lf 7896161310237346398232) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679437) (lf 963875881695756352) (lf 1679437) (lf 1679437)) (node (lf 7449927751) (lf 7674593206973476683784) (lf 7449927751) (lf 7449927751))) (node (node (lf 100615985488019) (lf 963877532842246168) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104703966975552176150) (lf 918820094212669468) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48933972254741) (lf 85221546655756) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852679219) (lf 7674584201973245181964) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 7158066364012550996100) (lf 3293443) (lf 7969822183543728963604) (lf 7158066364012550996100)) (node (lf 122606218043535) (lf 864790095440904244) (lf 122606218043535) (lf 122606218043535)) (node (lf 12684992669) (lf 963882476215304232) (lf 12684992669) (lf 12684992669)) (node (lf 8265118743802991411352) (lf 1130511269750145062) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 1006739467) (lf 3457327) (lf 1044949469739221024) (lf 1006739467)) (node (lf 10920724715757726105608) (lf 6346382606463792283672) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 44535120453641) (lf 1008901982499110958) (lf 44535120453641) (lf 44535120453641)) (node (lf 123709823844560) (lf 6789032397843495747592) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 7748434236364146507923) (lf 3195235) (lf 7674737348549831868472) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 7822131141761518780444) (lf 12148170899) (lf 12148170899)) (node (lf 121510062301325) (lf 109959619510344) (lf 121510062301325) (lf 121510062301325)) (node (lf 1908841) (lf 7969876220142187741192) (lf 1908841) (lf 1908841))) (node (node (lf 31337759301653) (lf 878307490923020316) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653869361651925142) (lf 7527046288075924013086) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834406084) (lf 1130534357749841932) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727329169461) (lf 9076680866765797359628) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 10000375941) (lf 3522833) (lf 972859988789952534) (lf 10000375941)) (node (lf 53328528777241) (lf 918841539252813888) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819292319) (lf 8264925065921484406828) (lf 12819292319) (lf 12819292319)) (node (lf 2056415) (lf 1130534360702631992) (lf 2056415) (lf 2056415))) (node (node (lf 42334217805837) (lf 3350935) (lf 8560036937906308562980) (lf 42334217805837)) (node (lf 11068532865973856059428) (lf 963853888912687128) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 99135754527527676485877768) (lf 7896161325630509187124) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1925283) (lf 666607513789169672) (lf 1925283) (lf 1925283))) (node (node (lf 99516339658901) (lf 3285391) (lf 8560262135479863541828) (lf 99516339658901)) (node (lf 93091568025198314593337364) (lf 7895981168451274506268) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14966907023) (lf 1008923972731666518) (lf 14966907023) (lf 14966907023)) (node (lf 59930564993069) (lf 9076842994153359736840) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 48932092846089) (lf 810737553727979550) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362543157) (lf 7896107270340352737310) (lf 4362543157) (lf 4362543157)) (node (lf 103367511432038389123694614) (lf 1130494775867523092) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1112522164304265398) (lf 6124994650483552600078) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4764917767) (lf 3473693) (lf 936838887815544864) (lf 4764917767)) (node (lf 55528357437477) (lf 109959484866627) (lf 55528357437477) (lf 55528357437477)) (node (lf 97926681115943860034904130) (lf 918828890305691692) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6241755165) (lf 1130537660177088582) (lf 6241755165) (lf 6241755165))) (node (node (lf 3154239495) (lf 3375433) (lf 8707800041680603316260) (lf 3154239495)) (node (lf 1433647) (lf 8264961083723387158552) (lf 1433647) (lf 1433647)) (node (lf 128106595131529) (lf 7896125297933001785398) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443580645) (lf 882780298318970888) (lf 16443580645) (lf 16443580645))) (node (node (lf 47830836387863) (lf 3441023) (lf 9002983999846767853648) (lf 47830836387863)) (node (lf 9002857885867424759972) (lf 8264961085922410414108) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101206729) (lf 828747552714588168) (lf 15101206729) (lf 15101206729)) (node (lf 1958123) (lf 9076464693983683182604) (lf 1958123) (lf 1958123))) (node (node (lf 972861642219094152) (lf 95668450738216) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 499755) (lf 900814488306286632) (lf 499755) (lf 499755)) (node (lf 8191327264458147414166) (lf 1130534358420930582) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7852597337) (lf 7969732108252646506510) (lf 7852597337) (lf 7852597337))))) (node (node (node (node (lf 1204357) (lf 1040481) (lf 882786895388737556) (lf 1204357)) (node (lf 990878240020267148) (lf 819749701120606252) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362575901) (lf 900825483422728232) (lf 4362575901) (lf 4362575901)) (node (lf 5973286937) (lf 135248185573408) (lf 5973286937) (lf 5973286937))) (node (node (lf 4899282953) (lf 3408169) (lf 1098979471933243424) (lf 4899282953)) (node (lf 1035927981061849222) (lf 117656200593475) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13490512007) (lf 864786794422992942) (lf 13490512007) (lf 13490512007)) (node (lf 1843297) (lf 1130537662727225452) (lf 1843297) (lf 1843297))) (node (node (lf 1225023080049508360) (lf 3277145) (lf 8560226090190170095654) (lf 1225023080049508360)) (node (lf 12953444525) (lf 8265105198911463276568) (lf 12953444525) (lf 12953444525)) (node (lf 59928820162573) (lf 105561572999232) (lf 59928820162573) (lf 59928820162573)) (node (lf 6912794663) (lf 9002758780282980319240) (lf 6912794663) (lf 6912794663))) (node (node (lf 118208171532423) (lf 83571339976728) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107957911) (lf 954848891365916700) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762089264516544363790356) (lf 747674506507804684) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662515) (lf 7231871351402665394188) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 2483101701) (lf 3449251) (lf 8560181044298291658772) (lf 2483101701)) (node (lf 999903581552459918) (lf 954862087988478004) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362592303) (lf 963886874261880872) (lf 4362592303) (lf 4362592303)) (node (lf 778333) (lf 1130522264866586662) (lf 778333) (lf 778333))) (node (node (lf 11476787339) (lf 3359031) (lf 1098997064119549984) (lf 11476787339)) (node (lf 3154485291) (lf 702645113075236888) (lf 3154485291) (lf 3154485291)) (node (lf 48933703852101) (lf 8265006135112823734324) (lf 48933703852101) (lf 48933703852101)) (node (lf 106994141370981130044981282) (lf 8559919828922833928200) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 46732801155093) (lf 3178857) (lf 9076734934150581715000) (lf 46732801155093)) (node (lf 1482805) (lf 774704900767809564) (lf 1482805) (lf 1482805)) (node (lf 130306960629901) (lf 963882478765523020) (lf 130306960629901) (lf 130306960629901)) (node (lf 13282128667113555558440) (lf 7674737322161552801800) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 48930482233367) (lf 918841536836894748) (lf 48930482233367) (lf 48930482233367)) (node (lf 1515577) (lf 7527055295275178770462) (lf 1515577) (lf 1515577)) (node (lf 9003002017000365523092) (lf 137998239006734) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1103514964915290292) (lf 9002947933666353479692) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 13221666949) (lf 3293461) (lf 7674584207470803320854) (lf 13221666949)) (node (lf 6509830169) (lf 963877535526600768) (lf 6509830169) (lf 6509830169)) (node (lf 12953559225) (lf 7527091331768779194412) (lf 12953559225) (lf 12953559225)) (node (lf 2056395) (lf 1130517868833275972) (lf 2056395) (lf 2056395))) (node (node (lf 95118293049477) (lf 3178821) (lf 7674674287159932289060) (lf 95118293049477)) (node (lf 11611234469) (lf 8264916047727113371672) (lf 11611234469) (lf 11611234469)) (node (lf 110514274869385) (lf 1008905280899776564) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876069) (lf 7674512142180183867400) (lf 1876069) (lf 1876069))) (node (node (lf 117110136316053) (lf 3539315) (lf 9076843027138708570180) (lf 117110136316053)) (node (lf 101716973740181) (lf 6715398554930970476572) (lf 101716973740181) (lf 101716973740181)) (node (lf 1071971074081079438) (lf 1130480481410842632) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 13429720636300764741676) (lf 6051171644292049518604) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 84628054252200188107194376) (lf 864777994370547742) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4362543145) (lf 8265060166213724373022) (lf 4362543145) (lf 4362543145)) (node (lf 122610110881991) (lf 936833944576983060) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986913385) (lf 882783596853854222) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 11208302727) (lf 3408159) (lf 1071946878649925664) (lf 11208302727)) (node (lf 125906229502117) (lf 954875276826345539) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943859833552900) (lf 963864886579478572) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101304989) (lf 1130531063778312272) (lf 15101304989) (lf 15101304989))) (node (node (lf 96217938911367) (lf 3375437) (lf 8560262117887677497380) (lf 96217938911367)) (node (lf 61026049777679) (lf 7822284261949826400280) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262142083443769540) (lf 963870384137617462) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676933) (lf 1044909887320227848) (lf 15906676933) (lf 15906676933))) (node (node (lf 84023517438318590189256710) (lf 734173610880778264) (lf 9076861048134287851600) (lf 84023517438318590189256710)) (node (lf 9002857885867424645268) (lf 7822284264148849655836) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101206733) (lf 936833943771676680) (lf 15101206733) (lf 15101206733)) (node (lf 16040960209) (lf 828739301008474124) (lf 16040960209) (lf 16040960209))) (node (node (lf 237595) (lf 105564055535656) (lf 237595) (lf 237595)) (node (lf 1564861) (lf 918829986595848232) (lf 1564861) (lf 1564861)) (node (lf 9076798001593970114710) (lf 137999849668640) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 860217) (lf 9076536752677232869390) (lf 860217) (lf 860217))))) (node (node (node (node (lf 1204359) (lf 1024065) (lf 6125057704176870785044) (lf 1204359)) (node (lf 1302559) (lf 918841537910636588) (lf 1302559) (lf 1302559)) (node (lf 4094009373) (lf 105561572507688) (lf 4094009373) (lf 4094009373)) (node (lf 119311441764505) (lf 1130494776941264932) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 110511187370117) (lf 3375405) (lf 972885277557686304) (lf 110511187370117)) (node (lf 57727112241189) (lf 123156242088032) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486466154191170060422) (lf 900815591307804718) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 106389051217826615441096736) (lf 1130538762373087342) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 1204243) (lf 3473755) (lf 9003056034351061729318) (lf 1204243)) (node (lf 12886327468) (lf 1008889887871205400) (lf 12886327468) (lf 12886327468)) (node (lf 100344827939109294114947084) (lf 8265096218100487585864) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257831) (lf 7674674271766769500168) (lf 15638257831) (lf 15638257831))) (node (node (lf 7895918115861830975622) (lf 107212853018652) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135802505339063) (lf 1008892086894460956) (lf 135802505339063) (lf 135802505339063)) (node (lf 121510599237829) (lf 1130512367516958732) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007157) (lf 7231952416195958210572) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630618117) (lf 3178761) (lf 9076843000750429503508) (lf 4630618117)) (node (lf 35736342749213) (lf 98964502765620) (lf 35736342749213) (lf 35736342749213)) (node (lf 8523341879) (lf 117656066375720) (lf 8523341879) (lf 8523341879)) (node (lf 104576584825608356753915930) (lf 1130537658029604902) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 3020005387) (lf 3506487) (lf 1108013059601661984) (lf 3020005387)) (node (lf 15772000427) (lf 8264852997332330070040) (lf 15772000427) (lf 15772000427)) (node (lf 48933166948361) (lf 7896107282434980642868) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876163) (lf 639585916024897544) (lf 1876163) (lf 1876163))) (node (node (lf 83418980840614172431630340) (lf 3178861) (lf 7674737355146901635140) (lf 83418980840614172431630340)) (node (lf 64324987412501) (lf 918820090991149084) (lf 64324987412501) (lf 64324987412501)) (node (lf 8707854109071898132620) (lf 112158642765900) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1925227) (lf 8560226073697495678984) (lf 1925227) (lf 1925227))) (node (node (lf 31338296188949) (lf 85770229014556) (lf 31338296188949) (lf 31338296188949)) (node (lf 3825655861) (lf 8264952079822667284510) (lf 3825655861) (lf 3825655861)) (node (lf 48934106488855) (lf 1130512367651176462) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800663) (lf 8707908114877520871436) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1006706695) (lf 3277079) (lf 7674674279463350894614) (lf 1006706695)) (node (lf 417827) (lf 105564056043584) (lf 417827) (lf 417827)) (node (lf 614467) (lf 7822320301741961707564) (lf 614467) (lf 614467)) (node (lf 6510321749) (lf 1130534361507938372) (lf 6510321749) (lf 6510321749))) (node (node (lf 918820095354028164) (lf 3293509) (lf 7674728330355460833316) (lf 918820095354028164)) (node (lf 11611185293) (lf 783709906368053272) (lf 11611185293) (lf 11611185293)) (node (lf 128107668906183) (lf 7896071254737473241142) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047258149) (lf 9002677715489687502856) (lf 7047258149) (lf 7047258149))) (node (node (lf 6641530511650192507012) (lf 3187075) (lf 8560226107782356140102) (lf 6641530511650192507012)) (node (lf 103916265447573) (lf 783712105525526556) (lf 103916265447573) (lf 103916265447573)) (node (lf 1712209) (lf 698140414741495816) (lf 1712209) (lf 1712209)) (node (lf 15906676909) (lf 9076437672385918910476) (lf 15906676909) (lf 15906676909))) (node (node (lf 101715094462601) (lf 1008895937332641822) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107974297) (lf 954849990743326750) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311441649815) (lf 1130533258775068692) (lf 119311441649815) (lf 119311441649815)) (node (lf 974937) (lf 1044913185855111182) (lf 974937) (lf 974937)))) (node (node (node (lf 13355835527) (lf 3522847) (lf 891803990382395424) (lf 13355835527)) (node (lf 1026919682161262724) (lf 112158508154947) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8412670172896167502018) (lf 94566456721452) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1826911) (lf 1130538760359821392) (lf 1826911) (lf 1826911))) (node (node (lf 783713206178758790) (lf 3244369) (lf 9076770951952484466724) (lf 783713206178758790)) (node (lf 11142328850567594819598) (lf 7822320290746845429784) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8560262142083443769480) (lf 7896107289032050409536) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15369543845) (lf 6125057697579801018376) (lf 15369543845) (lf 15369543845))) (node (node (lf 100615582834835) (lf 878307490654584856) (lf 9076861061328427384936) (lf 100615582834835)) (node (lf 31339772698647) (lf 7527172387765978988572) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309199059) (lf 1130531058946473992) (lf 16309199059) (lf 16309199059)) (node (lf 1958097) (lf 972854491231813644) (lf 1958097) (lf 1958097))) (node (node (lf 1269907) (lf 112161125400616) (lf 1269907) (lf 1269907)) (node (lf 1564851) (lf 864790088797028392) (lf 1564851) (lf 1564851)) (node (lf 48934106603545) (lf 138001997414432) (lf 48934106603545) (lf 48934106603545)) (node (lf 1024123) (lf 7674674275065304383502) (lf 1024123) (lf 1024123)))))) (node (node (node (node (node (lf 286725) (lf 8389566573) (lf 8560262105793049591822) (lf 286725)) (node (lf 85837127537679366701088780) (lf 10939760680) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1466523) (lf 98964368425000) (lf 1466523) (lf 1466523)) (node (lf 5973401625) (lf 138004279394336) (lf 5973401625) (lf 5973401625))) (node (node (lf 1122313) (lf 3326245) (lf 1107976775717404704) (lf 1122313)) (node (lf 56628003282983) (lf 963886874261880899) (lf 56628003282983) (lf 56628003282983)) (node (lf 1630279) (lf 7527091332868290822190) (lf 1630279) (lf 1630279)) (node (lf 8523603999) (lf 1130538760896692312) (lf 8523603999) (lf 8523603999))) (node (node (lf 5435940873) (lf 3539285) (lf 8560118003799113007142) (lf 5435940873)) (node (lf 16040452263) (lf 8265060162915189489688) (lf 16040452263) (lf 16040452263)) (node (lf 13758980235) (lf 918839885556187200) (lf 13758980235) (lf 13758980235)) (node (lf 7047274567) (lf 8707601867903835865096) (lf 7047274567) (lf 7047274567))) (node (node (lf 100615582834823) (lf 918841536568459288) (lf 100615582834823) (lf 100615582834823)) (node (lf 93694038668630720082395158) (lf 7822338307344378200092) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8929188018558074372242) (lf 1130481581190922252) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 130857723298000) (lf 6125057699778824273932) (lf 130857723298000) (lf 130857723298000)))) (node (node (node (lf 1597579) (lf 3195139) (lf 8560027921910960783380) (lf 1597579)) (node (lf 86441664369572614550798350) (lf 1008901984982138926) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12953559197) (lf 109959484866600) (lf 12953559197) (lf 12953559197)) (node (lf 123709622493337) (lf 1130531060825522212) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 109961364447366) (lf 3359023) (lf 936857579513495584) (lf 109961364447366)) (node (lf 57728185999397) (lf 13087260796) (lf 57728185999397) (lf 57728185999397)) (node (lf 40136939708425) (lf 963865986091106350) (lf 40136939708425) (lf 40136939708425)) (node (lf 123709958095064) (lf 630578716770140168) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 14161191059) (lf 3514795) (lf 7674728341350577111096) (lf 14161191059)) (node (lf 3691405331) (lf 6715326497336932417564) (lf 3691405331) (lf 3691405331)) (node (lf 121510062301381) (lf 963880279876485192) (lf 121510062301381) (lf 121510062301381)) (node (lf 16577781927) (lf 9076626821371245559816) (lf 16577781927) (lf 16577781927))) (node (node (lf 1253401) (lf 819744752848519196) (lf 1253401) (lf 1253401)) (node (lf 135801968320663) (lf 900806791724859422) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704738771093) (lf 1044920335097200652) (lf 134704738771093) (lf 134704738771093)) (node (lf 8389566549) (lf 9002839847275296391180) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 10000343173) (lf 3408145) (lf 828744798566613014) (lf 10000343173)) (node (lf 6509830175) (lf 900825483422752832) (lf 6509830175) (lf 6509830175)) (node (lf 12953575599) (lf 6715398563727063498796) (lf 12953575599) (lf 12953575599)) (node (lf 1810587) (lf 1044936279022436408) (lf 1810587) (lf 1810587))) (node (node (lf 3020136461) (lf 3473723) (lf 7231871364596804927524) (lf 3020136461)) (node (lf 59927477723173) (lf 864774695634141208) (lf 59927477723173) (lf 59927477723173)) (node (lf 57730333745161) (lf 8265060178308352278580) (lf 57730333745161) (lf 57730333745161)) (node (lf 1892515) (lf 9002650693891923230728) (lf 1892515) (lf 1892515))) (node (node (lf 99516339626131) (lf 3162479) (lf 8560226106682844512324) (lf 99516339626131)) (node (lf 64324987297813) (lf 6420241642551826022428) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027382927) (lf 1008922873220038740) (lf 14027382927) (lf 14027382927)) (node (lf 1941613) (lf 9002983960264349253640) (lf 1941613) (lf 1941613))) (node (node (lf 31338296188937) (lf 89620801191966) (lf 31338296188937) (lf 31338296188937)) (node (lf 3825655833) (lf 7822284265248361283614) (lf 3825655833) (lf 3825655833)) (node (lf 103366625961301253300994070) (lf 1130537656418992142) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 135805928259798) (lf 6051198666989325418510) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 2617368583) (lf 3375389) (lf 828752495148040224) (lf 2617368583)) (node (lf 1351717) (lf 918844288233209928) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 7822338316140471222316) (lf 1728707) (lf 1728707)) (node (lf 8389369941) (lf 1130531063107223622) (lf 8389369941) (lf 8389369941))) (node (node (lf 1171471) (lf 3260743) (lf 7969885242734605287460) (lf 1171471)) (node (lf 103915460010125) (lf 8264952076524132401176) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912455598217) (lf 8265042165009354391606) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852564517) (lf 738665108095631368) (lf 7852564517) (lf 7852564517))) (node (node (lf 7822230220957885309060) (lf 3473789) (lf 9076861042636729712710) (lf 7822230220957885309060)) (node (lf 134702859460773) (lf 810733703155580956) (lf 134702859460773) (lf 134702859460773)) (node (lf 14027432137) (lf 1130493675550572552) (lf 14027432137) (lf 14027432137)) (node (lf 69826438291503) (lf 7674512144379207122956) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 119309428007061) (lf 86869874860062) (lf 119309428007061) (lf 119309428007061)) (node (lf 105565532897432) (lf 1008893186271871006) (lf 105565532897432) (lf 105565532897432)) (node (lf 135804653068487) (lf 1130504671606538262) (lf 135804653068487) (lf 135804653068487)) (node (lf 958569) (lf 7231862345302922264590) (lf 958569) (lf 958569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1040509) (lf 7969669061156398088212) (lf 77978150488493595035746308)) (node (lf 103914386137229) (lf 13087260712) (lf 103914386137229) (lf 103914386137229)) (node (lf 9224227824150015983770) (lf 963870381587218472) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 5973385241) (lf 138005084799008) (lf 5973385241) (lf 5973385241))) (node (node (lf 2751537157) (lf 3309863) (lf 972878680487821344) (lf 2751537157)) (node (lf 819750800901554310) (lf 116556688949315) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12027736550504384708614) (lf 819750798149206062) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1827031) (lf 1130537662458789992) (lf 1827031) (lf 1827031))) (node (node (lf 5436088333) (lf 3490135) (lf 8707745999584586399782) (lf 5436088333)) (node (lf 131403384971407) (lf 8265096191712208519192) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928551710789) (lf 963875881829974080) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449927719) (lf 7969741112153366380552) (lf 7449927719) (lf 7449927719))) (node (node (lf 118208171532435) (lf 89620399226904) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730989123407757334) (lf 918820094346887196) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327403610133) (lf 76974068596748) (lf 64327403610133) (lf 64327403610133)) (node (lf 111830139851395719213236274) (lf 8707601870102859120652) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 1089541) (lf 3318163) (lf 8560117993903508357140) (lf 1089541)) (node (lf 855771350710796430) (lf 864790088998453300) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 864795044384964764) (lf 1008918473160097832) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1008925627905638552) (lf 1130512369261789222) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 9597722763) (lf 3424565) (lf 1062963868517138464) (lf 9597722763)) (node (lf 10920940896786378440740) (lf 7084252369413516525592) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 57730333745223) (lf 95665968349230) (lf 57730333745223) (lf 57730333745223)) (node (lf 843877) (lf 7231754255613330292744) (lf 843877) (lf 843877))) (node (node (lf 1220629) (lf 3228003) (lf 8560181064089500958776) (lf 1220629)) (node (lf 16308936883) (lf 7895918118056491204636) (lf 16308936883) (lf 16308936883)) (node (lf 130306960629957) (lf 8265096220299510841420) (lf 130306960629957) (lf 130306960629957)) (node (lf 7047274537) (lf 8560172030501967134728) (lf 7047274537) (lf 7047274537))) (node (node (lf 48929945346069) (lf 900805692213452828) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076626847213796245654) (lf 8264916051025648255006) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8117540287063797563540) (lf 1098955283147685900) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 134706416615636) (lf 8560226075896518934540) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 11074117765) (lf 3178773) (lf 1107967979624333334) (lf 11074117765)) (node (lf 4362346525) (lf 954868679756505152) (lf 4362346525) (lf 4362346525)) (node (lf 12819226783) (lf 783720901618548780) (lf 12819226783) (lf 12819226783)) (node (lf 1826971) (lf 1130537659237564472) (lf 1826971) (lf 1826971))) (node (node (lf 95118293049483) (lf 3375425) (lf 9002758795676143108132) (lf 95118293049483)) (node (lf 11068532857727317475340) (lf 1008889885857480728) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912455614661) (lf 8265096207105371308084) (lf 114912455614661) (lf 114912455614661)) (node (lf 1990851) (lf 6124985639985762959368) (lf 1990851) (lf 1990851))) (node (node (lf 117108525703317) (lf 3309935) (lf 9076770969544670511172) (lf 117108525703317)) (node (lf 93091568007182266614972436) (lf 8264916049926136627228) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16040648847) (lf 117656200904790) (lf 16040648847) (lf 16040648847)) (node (lf 68726792233005) (lf 9076861008551869251592) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 84626873552489231146975240) (lf 810734798842003486) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 31339638497305) (lf 8265042151815214858270) (lf 31339638497305) (lf 31339638497305)) (node (lf 119311441748167) (lf 1130504671472320532) (lf 119311441748167) (lf 119311441748167)) (node (lf 135805122822326) (lf 738668406630514702) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 4765048839) (lf 3490077) (lf 972867685371379744) (lf 4765048839)) (node (lf 88255274378863047984037892) (lf 109959619084355) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926090784102505085681668) (lf 918828890439909420) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8389369885) (lf 1130538759688732742) (lf 8389369885) (lf 8389369885))) (node (node (lf 3154370575) (lf 3408201) (lf 8781587017975575740452) (lf 3154370575)) (node (lf 61026049810471) (lf 819738703387082776) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311039013001) (lf 8265060179407863906358) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638241477) (lf 891787497707929608) (lf 15638241477) (lf 15638241477))) (node (node (lf 47832447000599) (lf 3506559) (lf 8707908152260916215888) (lf 47832447000599)) (node (lf 9002857885867424759956) (lf 819740902544556060) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1712329) (lf 1130504670667014152) (lf 1712329) (lf 1712329)) (node (lf 1958119) (lf 675616912067182604) (lf 1958119) (lf 1958119))) (node (node (lf 972878684850667668) (lf 107214061027368) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 516147) (lf 918828887084204072) (lf 516147) (lf 516147)) (node (lf 9076798002144061571222) (lf 1130537656955863062) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7852597305) (lf 8560027918612425900046) (lf 7852597305) (lf 7852597305))))) (node (node (node (node (lf 1335429) (lf 1040449) (lf 972858889278324756) (lf 1335429)) (node (lf 990895282651873428) (lf 864785697394393132) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4094074925) (lf 918839882200645672) (lf 4094074925) (lf 4094074925)) (node (lf 103971162662587912732344344) (lf 138005219033120) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 40134926082057) (lf 3424553) (lf 1107986671322202144) (lf 40134926082057)) (node (lf 8486322024707295297670) (lf 123156242071648) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118210990497927) (lf 7822320302841473335342) (lf 118210990497927) (lf 118210990497927)) (node (lf 6510288977) (lf 1108015261108060268) (lf 6510288977) (lf 6510288977))) (node (node (lf 1225023081257484300) (lf 3359067) (lf 9076734924254977064998) (lf 1225023081257484300)) (node (lf 1433773) (lf 963853891463200792) (lf 1433773) (lf 1433773)) (node (lf 59928551661581) (lf 8265060189303468556360) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040927463) (lf 9076545756577952743432) (lf 16040927463) (lf 16040927463))) (node (node (lf 118209782210711) (lf 734173611149213724) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669491) (lf 963856090486456348) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726248130400632852) (lf 1130494775330652172) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880275) (lf 7674593209172499939340) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 8560226080294565445652) (lf 4630585349)) (node (lf 8191210140077751713934) (lf 1008905283517022260) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592287) (lf 1008922871206674472) (lf 4362592287) (lf 4362592287)) (node (lf 778323) (lf 1130531060959739942) (lf 778323) (lf 778323))) (node (node (lf 13624270987) (lf 3408183) (lf 1108004263508508704) (lf 13624270987)) (node (lf 7181033515) (lf 702645113209454616) (lf 7181033515) (lf 7181033515)) (node (lf 57729796874309) (lf 864790092823658548) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892581) (lf 8707493781512778776584) (lf 1892581) (lf 1892581))) (node (node (lf 46732801187861) (lf 3211625) (lf 9002983986652628320312) (lf 46732801187861)) (node (lf 31339638579237) (lf 783712100156768284) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854109071898132676) (lf 963882478899740748) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638257865) (lf 7969885227341442498568) (lf 15638257865) (lf 15638257865))) (node (node (lf 31337759301641) (lf 954848888547205148) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953558581) (lf 7822203200455068467230) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002018649834291348) (lf 1130494775464869902) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1103514964915290292) (lf 9076734909961325903884) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 13221798021) (lf 3162391) (lf 7969732112650693017622) (lf 13221798021)) (node (lf 6510092321) (lf 1008911876090257472) (lf 6510092321) (lf 6510092321)) (node (lf 106115624304824) (lf 8264961094718503436332) (lf 106115624304824) (lf 106115624304824)) (node (lf 1663131) (lf 1130522266879852612) (lf 1663131) (lf 1663131))) (node (node (lf 112710479093893) (lf 3195205) (lf 7969822192339821985828) (lf 112710479093893)) (node (lf 11611234445) (lf 774702707113295896) (lf 11611234445) (lf 11611234445)) (node (lf 119311039013063) (lf 1008905281033994292) (lf 119311039013063) (lf 119311039013063)) (node (lf 7315726437) (lf 7969660047360073564168) (lf 7315726437) (lf 7315726437))) (node (node (lf 99516339626117) (lf 3252619) (lf 9076861041537218084932) (lf 99516339626117)) (node (lf 134702591025331) (lf 7527055294175667142684) (lf 134702591025331) (lf 134702591025331)) (node (lf 1071978771065159822) (lf 1130481580922486792) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 15906726093) (lf 6124958620587021942796) (lf 15906726093) (lf 15906726093))) (node (node (lf 84122774184073) (lf 900806791725080606) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362543129) (lf 918821193724297246) (lf 4362543129) (lf 4362543129)) (node (lf 135804653084887) (lf 1130517865612050452) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986913369) (lf 891790796242812942) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 13355786375) (lf 3440927) (lf 1098968476816801824) (lf 13355786375)) (node (lf 810742502000967812) (lf 954875284275494988) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111747322053) (lf 963864886713696300) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832804045) (lf 1130533262801600592) (lf 14832804045) (lf 14832804045))) (node (node (lf 10671480967) (lf 3391821) (lf 8707836070477622345764) (lf 10671480967)) (node (lf 11142112669538808283150) (lf 8265006119719660945432) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7969930299079227113608) (lf 1008906380411404342) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676901) (lf 1062924286098145288) (lf 15906676901) (lf 15906676901))) (node (node (lf 84023517546404981246148614) (lf 774708756306296856) (lf 9076897076931306881104) (lf 84023517546404981246148614)) (node (lf 1499191) (lf 8265006121918684200988) (lf 1499191) (lf 1499191)) (node (lf 15101206729) (lf 1130517864806744072) (lf 15101206729) (lf 15101206729)) (node (lf 1958125) (lf 882782497342226444) (lf 1958125) (lf 1958125))) (node (node (lf 253979) (lf 109962102112296) (lf 253979) (lf 253979)) (node (lf 1548467) (lf 1008901980485435432) (lf 1548467) (lf 1548467)) (node (lf 1777753) (lf 101163324604448) (lf 1777753) (lf 1777753)) (node (lf 729145) (lf 6789149494732342476814) (lf 729145) (lf 729145))))) (node (node (node (node (lf 1335431) (lf 8389402689) (lf 6789140490831622602772) (lf 1335431)) (node (lf 18144022421519) (lf 954857689941966892) (lf 18144022421519) (lf 18144022421519)) (node (lf 8389107757) (lf 918844280247222312) (lf 8389107757) (lf 8389107757)) (node (lf 123709622509769) (lf 828752501791981604) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 83572078723204) (lf 3391789) (lf 1044942872669356064) (lf 83572078723204)) (node (lf 31338833174537) (lf 123153758814275) (lf 31338833174537) (lf 31338833174537)) (node (lf 1646665) (lf 900815591442022446) (lf 1646665) (lf 1646665)) (node (lf 123710025179345) (lf 1108019656671526939) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1543675923) (lf 3539291) (lf 9076843010646034153510) (lf 1543675923)) (node (lf 1466419) (lf 83571340443672) (lf 1466419) (lf 1466419)) (node (lf 114912724082885) (lf 954873080487510088) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577847527) (lf 7969822176946659196936) (lf 16577847527) (lf 16577847527))) (node (node (lf 7896026205551489900690) (lf 774708756574732316) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 101717107859607) (lf 85770363699228) (lf 101717107859607) (lf 101717107859607)) (node (lf 134705007239381) (lf 936833944040112140) (lf 134705007239381) (lf 134705007239381)) (node (lf 8389566579) (lf 7674674273965792755724) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 2483200005) (lf 3211529) (lf 9076861015148939018260) (lf 2483200005)) (node (lf 53328528793629) (lf 864791188510081078) (lf 53328528793629) (lf 53328528793629)) (node (lf 4228243487) (lf 117656200593448) (lf 4228243487) (lf 4228243487)) (node (lf 1827037) (lf 1130511270958104632) (lf 1827037) (lf 1827037))) (node (node (lf 5167489035) (lf 3522871) (lf 1108015258624950304) (lf 5167489035)) (node (lf 15772016811) (lf 711652312329994264) (lf 15772016811) (lf 15772016811)) (node (lf 57729259970569) (lf 8265042163909842763828) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876131) (lf 6051171642093026263048) (lf 1876131) (lf 1876131))) (node (node (lf 83418980840616371656237060) (lf 3195245) (lf 7969885260326791331908) (lf 83418980840616371656237060)) (node (lf 33538930286629) (lf 954848888546983964) (lf 33538930286629) (lf 33538930286629)) (node (lf 8707854107422429315212) (lf 8265105231896812109908) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976939) (lf 8707800026287440527368) (lf 7449976939) (lf 7449976939))) (node (node (lf 48930482233365) (lf 107212853706780) (lf 48930482233365) (lf 48930482233365)) (node (lf 35737953558553) (lf 7379517371482252951582) (lf 35737953558553) (lf 35737953558553)) (node (lf 65426915254295) (lf 1130517865209397262) (lf 65426915254295) (lf 65426915254295)) (node (lf 8523800631) (lf 9003056020057410568204) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1543577607) (lf 3326231) (lf 9076626829067826954262) (lf 1543577607)) (node (lf 1351843) (lf 105561572532288) (lf 1351843) (lf 1351843)) (node (lf 680003) (lf 7896107278036934131756) (lf 680003) (lf 680003)) (node (lf 6510321741) (lf 1130537660042870852) (lf 6510321741) (lf 6510321741))) (node (node (lf 918828891447050372) (lf 3342661) (lf 7969876235535350530084) (lf 918828891447050372)) (node (lf 15906218149) (lf 783709906502271000) (lf 15906218149) (lf 15906218149)) (node (lf 119310502125705) (lf 8265006136212335362102) (lf 119310502125705) (lf 119310502125705)) (node (lf 7852630117) (lf 675614713043927048) (lf 7852630117) (lf 7852630117))) (node (node (lf 7822122132367603810436) (lf 3219847) (lf 9002947965552190685254) (lf 7822122132367603810436)) (node (lf 134702859493557) (lf 7084360458003596869660) (lf 134702859493557) (lf 134702859493557)) (node (lf 5436448841) (lf 1130485978969063432) (lf 5436448841) (lf 5436448841)) (node (lf 15906480301) (lf 666609712812425228) (lf 15906480301) (lf 15906480301))) (node (node (lf 119307280507017) (lf 1008893184392585246) (lf 119307280507017) (lf 119307280507017)) (node (lf 106115288719513) (lf 954849990877544478) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804250415255) (lf 1130537656821645332) (lf 135804250415255) (lf 135804250415255)) (node (lf 974905) (lf 1062927584633028622) (lf 974905) (lf 974905)))) (node (node (node (lf 11208417415) (lf 3178789) (lf 936839987327189024) (lf 11208417415)) (node (lf 8412526040113556504708) (lf 112163273277516) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7822338331541218279556) (lf 7379508373079091216430) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6510338135) (lf 1130531064315183192) (lf 6510338135) (lf 6510338135))) (node (node (lf 1006739465) (lf 3375445) (lf 9003056033251550101540) (lf 1006739465)) (node (lf 11745452199) (lf 7896107267041817853976) (lf 11745452199) (lf 11745452199)) (node (lf 8560262142083443753096) (lf 8265042170506912530496) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9003074085041038983332) (lf 6789140484234552836104) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 118207768879251) (lf 900803493190197272) (lf 9076897090125446414440) (lf 118207768879251)) (node (lf 65424767508519) (lf 7822320292945868685340) (lf 65424767508519) (lf 65424767508519)) (node (lf 14295916691) (lf 1130533257969762312) (lf 14295916691) (lf 14295916691)) (node (lf 15906709713) (lf 1044912086343483404) (lf 15906709713) (lf 15906709713))) (node (node (lf 1269899) (lf 112163272884264) (lf 1269899) (lf 1269899)) (node (lf 1564843) (lf 900818886352863272) (lf 1564843) (lf 1564843)) (node (lf 6510288983) (lf 114359611818016) (lf 6510288983) (lf 6510288983)) (node (lf 1040507) (lf 7969822180245194080270) (lf 1040507) (lf 1040507)))))) (node (node (node (node (node (lf 286727) (lf 114852565098911132447113276) (lf 9076861011850404134926) (lf 286727)) (node (lf 85837127663781805736280084) (lf 13087244328) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2056371) (lf 864791188308672552) (lf 2056371) (lf 2056371)) (node (lf 6510288981) (lf 138004547862560) (lf 6510288981) (lf 6510288981))) (node (node (lf 1677795335) (lf 3162407) (lf 882806686598234144) (lf 1677795335)) (node (lf 88859811084653856798556166) (lf 116559172304980) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027664485213765386246) (lf 7896026214343152943150) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15101321431) (lf 1130533264412213352) (lf 15101321431) (lf 15101321431))) (node (node (lf 5436088335) (lf 3359063) (lf 8707691956389057855526) (lf 5436088335)) (node (lf 12819226767) (lf 918817895189413912) (lf 12819226767) (lf 12819226767)) (node (lf 1925323) (lf 8265096213702441074752) (lf 1925323) (lf 1925323)) (node (lf 7047274535) (lf 9002749773083725561864) (lf 7047274535) (lf 7047274535))) (node (node (lf 118207768879239) (lf 954846689523949592) (lf 118207768879239) (lf 118207768879239)) (node (lf 93696104730989123407855654) (lf 7896125283639350624284) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1744981) (lf 1130484879725854732) (lf 1744981) (lf 1744981)) (node (lf 1990771) (lf 6789140486433576091660) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1335443) (lf 3219847) (lf 6789149498030877360148) (lf 1335443)) (node (lf 86441664369572064459407374) (lf 95668451377198) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12685058221) (lf 109959619084328) (lf 12685058221) (lf 12685058221)) (node (lf 119311307448473) (lf 1098968476816801819) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 109961364447364) (lf 3408175) (lf 1044943972181000224) (lf 109961364447364)) (node (lf 57727112224777) (lf 5829873772398985314328) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933703852103) (lf 963865986225324078) (lf 48933703852103) (lf 48933703852103)) (node (lf 123709958095056) (lf 6051162634893771505672) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 12013723795) (lf 3539297) (lf 8560172056890246201400) (lf 12013723795)) (node (lf 7717969971) (lf 7084261378811794538524) (lf 7717969971) (lf 7717969971)) (node (lf 130306155323589) (lf 1008916276016054344) (lf 130306155323589) (lf 130306155323589)) (node (lf 15503777959) (lf 7305793433487435923464) (lf 15503777959) (lf 15503777959))) (node (node (lf 18143619768341) (lf 864780749122306076) (lf 18143619768341) (lf 18143619768341)) (node (lf 7010591510958326464662) (lf 1008893184392364062) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510330671253) (lf 1130531059214909452) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389566517) (lf 7674728317161321299980) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 11074084997) (lf 3457297) (lf 891795194289324054) (lf 11074084997)) (node (lf 2214830105) (lf 900827140743299136) (lf 2214830105) (lf 2214830105)) (node (lf 12953575583) (lf 7527055302971760164908) (lf 12953575583) (lf 12953575583)) (node (lf 1827027) (lf 1130531062167699512) (lf 1827027) (lf 1827027))) (node (node (lf 5167620109) (lf 3506491) (lf 7674593222366639472676) (lf 5167620109)) (node (lf 59926403915789) (lf 900803493189976088) (lf 59926403915789) (lf 59926403915789)) (node (lf 99135754527527676485877828) (lf 918833288352202804) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990891) (lf 9076437670186895654920) (lf 1990891) (lf 1990891))) (node (node (lf 117108525670547) (lf 3211631) (lf 9002947964452679057476) (lf 117108525670547)) (node (lf 93089501971846011145191444) (lf 6715389547731715719196) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16040730767) (lf 116556689277012) (lf 16040730767) (lf 16040730767)) (node (lf 68726792478797) (lf 8707908112678497615880) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 48930482233353) (lf 774708756708950046) (lf 48930482233353) (lf 48930482233353)) (node (lf 35737953542185) (lf 8265006123018195828766) (lf 35737953542185) (lf 35737953542185)) (node (lf 103367511432038939215151126) (lf 698140415546802196) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135805928259766) (lf 675618011578810382) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 4764852231) (lf 3391773) (lf 882795691481792544) (lf 4764852231)) (node (lf 29140078370853) (lf 954873077803057219) (lf 29140078370853) (lf 29140078370853)) (node (lf 1613893) (lf 7896125292435443646508) (lf 1613893) (lf 1613893)) (node (lf 6241820701) (lf 1130533262130511942) (lf 6241820701) (lf 6241820701))) (node (node (lf 2080497675) (lf 3293511) (lf 7969930278730879074340) (lf 2080497675)) (node (lf 130303739076749) (lf 810731504132325400) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906181) (lf 900819989354315830) (lf 128107668906181) (lf 128107668906181)) (node (lf 6778560549) (lf 747672307484590088) (lf 6778560549) (lf 6778560549))) (node (node (lf 1237015) (lf 3539325) (lf 9076897071433748742214) (lf 1237015)) (node (lf 134702322458773) (lf 7527091322972686172188) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101206733) (lf 747672307484549128) (lf 15101206733) (lf 15101206733)) (node (lf 1648386740300103782) (lf 8559955859918876213260) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 119309428007049) (lf 94568939094056) (lf 119309428007049) (lf 119309428007049)) (node (lf 105565532881048) (lf 1008893186406088734) (lf 105565532881048) (lf 105565532881048)) (node (lf 135804116066455) (lf 1130517865746268182) (lf 135804116066455) (lf 135804116066455)) (node (lf 958553) (lf 7305649321597894688782) (lf 958553) (lf 958553))))) (node (node (node (node (lf 1106053) (lf 8523849825) (lf 738671705165398036) (lf 1106053)) (node (lf 121506572181645) (lf 783720904101576748) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362575925) (lf 1008906378532012072) (lf 4362575925) (lf 4362575925)) (node (lf 6510288969) (lf 135247849324571) (lf 6510288969) (lf 6510288969))) (node (node (lf 2751668233) (lf 3326247) (lf 1044936275599491104) (lf 2751668233)) (node (lf 1035927981531652258) (lf 117656066375747) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14430052551) (lf 8265006131814288850990) (lf 14430052551) (lf 14430052551)) (node (lf 14967038111) (lf 1130538761970434152) (lf 14967038111) (lf 14967038111))) (node (node (lf 5436088329) (lf 3539287) (lf 9076680881059448520742) (lf 5436088329)) (node (lf 131403384938639) (lf 954846692208443416) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162629) (lf 1008911877969543232) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986798663) (lf 8560036922513145774088) (lf 7986798663) (lf 7986798663))) (node (node (lf 118209782145171) (lf 83571205759000) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104730988573316399126) (lf 8265096193911231774748) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 64327135043605) (lf 137998104789004) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 9002749775282748817420) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 872488965) (lf 3326211) (lf 9002839851673342902292) (lf 872488965)) (node (lf 999886538786652302) (lf 900818886352986164) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564735) (lf 112158508154920) (lf 1564735) (lf 1564735)) (node (lf 977398781112287384) (lf 936839992360697894) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 11476770955) (lf 3473717) (lf 1098992666072973344) (lf 11476770955)) (node (lf 89464347826474012186542088) (lf 7379400274593406222360) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 48933166964745) (lf 8264961099116549947444) (lf 48933166964745) (lf 48933166964745)) (node (lf 876645) (lf 7305541231908302716936) (lf 876645) (lf 876645))) (node (node (lf 29139004497941) (lf 3309923) (lf 8560226100085774745656) (lf 29139004497941)) (node (lf 16308953267) (lf 8264852999531353325596) (lf 16308953267) (lf 16308953267)) (node (lf 121509793800333) (lf 954875279510765644) (lf 121509793800333) (lf 121509793800333)) (node (lf 7047258185) (lf 8707745983091911983112) (lf 7047258185) (lf 7047258185))) (node (node (lf 18143619768329) (lf 918823944650850332) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076653869361651826838) (lf 6715398556030482104350) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834406036) (lf 1130537656284774412) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 134706416615604) (lf 8707800028486463782924) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 13221601413) (lf 3195157) (lf 6789140491931134230550) (lf 13221601413)) (node (lf 6509830173) (lf 954870336271843392) (lf 6509830173) (lf 6509830173)) (node (lf 11806208975238779568160) (lf 7379508371979579588652) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1728715) (lf 1130538758749208632) (lf 1728715) (lf 1728715))) (node (node (lf 112710479093899) (lf 3408193) (lf 9076545771971115532324) (lf 112710479093899)) (node (lf 11068532865973856059404) (lf 83571205537816) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 119310502125765) (lf 954862085505450036) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990819) (lf 6789068426640514777096) (lf 1990819) (lf 1990819))) (node (node (lf 99516071190661) (lf 3342703) (lf 8707908145663846449220) (lf 99516071190661)) (node (lf 93091568025198314593222676) (lf 774704906136551452) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1071978771065159878) (lf 123153759043680) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 13429788191944845590604) (lf 9076897037348888281096) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 84628054252200188107210772) (lf 819744752982736926) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3825639465) (lf 900806795214782494) (lf 3825639465) (lf 3825639465)) (node (lf 135804250415315) (lf 1130511268542185492) (lf 135804250415315) (lf 135804250415315)) (node (lf 1112522164304265398) (lf 747675606019473422) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 9597689991) (lf 3522845) (lf 1044925280483049504) (lf 9597689991)) (node (lf 88255274414891845003001860) (lf 954875276826345507) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 8265096202707324796972) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305045) (lf 1130522267685158992) (lf 15101305045) (lf 15101305045))) (node (node (lf 96217938911371) (lf 3457353) (lf 9002947946860493013028) (lf 96217938911371)) (node (lf 34637770711055) (lf 819738703521300504) (lf 34637770711055) (lf 34637770711055)) (node (lf 128107132035209) (lf 8265096208204882935862) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241445) (lf 936823494652723208) (lf 15638241445) (lf 15638241445))) (node (node (lf 47832447049751) (lf 734172511369134104) (lf 9003056057440805912656) (lf 47832447049751)) (node (lf 9002839869819446395028) (lf 7379562406379015110684) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1843409) (lf 1130511267736879112) (lf 1843409) (lf 1843409)) (node (lf 1958063) (lf 738667307118886924) (lf 1958063) (lf 1958063))) (node (node (lf 972878684850667656) (lf 98966985670696) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 417835) (lf 1008900880973791272) (lf 417835) (lf 417835)) (node (lf 9076770979996205891734) (lf 137999715434528) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852466233) (lf 8707601871202370748430) (lf 7852466233) (lf 7852466233))))) (node (node (node (node (lf 1597573) (lf 8523620417) (lf 1098959680723746836) (lf 1597573)) (node (lf 990895282651873420) (lf 900814488306475052) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4094074909) (lf 1008911876090232872) (lf 4094074909) (lf 4094074909)) (node (lf 123709622509781) (lf 747687700647411739) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 79791760605869319544422404) (lf 3457321) (lf 891820483057057824) (lf 79791760605869319544422404)) (node (lf 31338833174565) (lf 123153624596547) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503909063) (lf 7896107279136445759534) (lf 15503909063) (lf 15503909063)) (node (lf 53332287299617) (lf 1130538762238869612) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1225023081257484296) (lf 3391835) (lf 8560262118987189125158) (lf 1225023081257484296)) (node (lf 1581231) (lf 963853891597418520) (lf 1581231) (lf 1581231)) (node (lf 100344827939109294114947140) (lf 918844283468480584) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577798375) (lf 7231952413996934955016) (lf 16577798375) (lf 16577798375))) (node (node (lf 118209782145159) (lf 711654507528044572) (lf 118209782145159) (lf 118209782145159)) (node (lf 105015777091751) (lf 963856090620674076) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311307530389) (lf 1130504670935449612) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577880243) (lf 8707610877302113878028) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 9002983966861419020308) (lf 1409392645)) (node (lf 18144022470681) (lf 98966986260532) (lf 18144022470681) (lf 18144022470681)) (node (lf 4228309039) (lf 116556554731560) (lf 4228309039) (lf 4228309039)) (node (lf 1007711) (lf 1130533259983028262) (lf 1007711) (lf 1007711))) (node (node (lf 7453250302387237781643) (lf 3424567) (lf 1062977062656868384) (lf 7453250302387237781643)) (node (lf 11745468587) (lf 711652306692849688) (lf 11745468587) (lf 11745468587)) (node (lf 44535120437257) (lf 7527172400960118521908) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925349) (lf 9002641686692668473352) (lf 1925349) (lf 1925349))) (node (node (lf 83417800140907063963435012) (lf 3309929) (lf 8707908139066776682552) (lf 83417800140907063963435012)) (node (lf 31339638579221) (lf 810733698323644444) (lf 31339638579221) (lf 31339638579221)) (node (lf 8117504253868195217548) (lf 1008918475039309900) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15638241481) (lf 8560181037701221892104) (lf 15638241481) (lf 15638241481))) (node (node (lf 48929945346057) (lf 1008895937198424092) (lf 48929945346057) (lf 48929945346057)) (node (lf 31339772813353) (lf 8264925058224903012382) (lf 31339772813353) (lf 31339772813353)) (node (lf 1761367) (lf 1130504671069667342) (lf 1761367) (lf 1761367)) (node (lf 134705476960436) (lf 8560262104693537964044) (lf 134705476960436) (lf 134705476960436)))) (node (node (node (lf 7231862348606289805445) (lf 3211543) (lf 8560027923010472411158) (lf 7231862348606289805445)) (node (lf 303139) (lf 105564056027200) (lf 303139) (lf 303139)) (node (lf 565315) (lf 8265006130714777223212) (lf 565315) (lf 565315)) (node (lf 9224371956932425629850) (lf 1130531062973005892) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 112711552966797) (lf 3227973) (lf 8560118002699601379364) (lf 112711552966797)) (node (lf 15906218155) (lf 774702707247513624) (lf 15906218155) (lf 15906218155)) (node (lf 128107132035271) (lf 98964503232564) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852597349) (lf 8559955857719852957704) (lf 7852597349) (lf 7852597349))) (node (node (lf 117108525670533) (lf 3375481) (lf 9076897070334237114436) (lf 117108525670533)) (node (lf 134702322573477) (lf 7822203199355556839452) (lf 134702322573477) (lf 134702322573477)) (node (lf 1071978771065127054) (lf 698139315229851656) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 15906726061) (lf 6789041407241773760524) (lf 15906726061) (lf 15906726061))) (node (node (lf 101715094462613) (lf 918821190502998046) (lf 101715094462613) (lf 101715094462613)) (node (lf 3825541145) (lf 918821193858514974) (lf 3825541145) (lf 3825541145)) (node (lf 122610110881943) (lf 1130522263658627092) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986913337) (lf 936826793187606542) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 10134610055) (lf 3473695) (lf 1107975676205760544) (lf 10134610055)) (node (lf 1026919682631049378) (lf 1008918473160097827) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125907840344261) (lf 1008900882853265452) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832803997) (lf 1130534362313244752) (lf 14832803997) (lf 14832803997))) (node (node (lf 11745222791) (lf 3440973) (lf 8781623046772594769956) (lf 11745222791)) (node (lf 11142328850567594852390) (lf 864774699660869656) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8560226109437932765320) (lf 1008906380545622070) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547845) (lf 1098953083653980168) (lf 16443547845) (lf 16443547845))) (node (node (lf 84023517546408279848181766) (lf 810737553325326360) (lf 9003074076237361938520) (lf 84023517546408279848181766)) (node (lf 31339772796967) (lf 864776898684125212) (lf 31339772796967) (lf 31339772796967)) (node (lf 5839167571) (lf 1130522262853320712) (lf 5839167571) (lf 5839167571)) (node (lf 16040927441) (lf 891789696731185164) (lf 16040927441) (lf 16040927441))) (node (node (lf 1286299) (lf 109955995164712) (lf 1286299) (lf 1286299)) (node (lf 1548443) (lf 95665833492520) (lf 1548443) (lf 1548443)) (node (lf 48934106603593) (lf 138001057775648) (lf 48934106603593) (lf 48934106603593)) (node (lf 7047159865) (lf 8560036925811680657422) (lf 7047159865) (lf 7047159865))))) (node (node (node (node (lf 1597575) (lf 794689) (lf 7231862348601457147924) (lf 1597575)) (node (lf 86440483642843358226989070) (lf 963864884029186092) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 8389107741) (lf 954873077803057192) (lf 8389107741) (lf 8389107741)) (node (lf 123709622509721) (lf 936838892849070116) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 900803497552822404) (lf 3440941) (lf 1062957271447273504) (lf 900803497552822404)) (node (lf 57728185999399) (lf 123158389571680) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535120453701) (lf 7822338317239982850094) (lf 44535120453701) (lf 44535120453701)) (node (lf 123709890961617) (lf 1130538762775740532) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 3422740499) (lf 3318163) (lf 9076861025044543668262) (lf 3422740499)) (node (lf 3691421747) (lf 711654505716105244) (lf 3691421747) (lf 3691421747)) (node (lf 114912724082829) (lf 954873080621727816) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911047) (lf 8560117987306438590472) (lf 16040911047) (lf 16040911047))) (node (node (lf 7896026202252887867526) (lf 774704902311346204) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802102669479) (lf 774706000279437342) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510599237781) (lf 1130517865075179532) (lf 121510599237781) (lf 121510599237781)) (node (lf 7852679253) (lf 7969822179145682452492) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 4630683653) (lf 3293449) (lf 9076897043945958047764) (lf 4630683653)) (node (lf 2214846489) (lf 900819985864613942) (lf 2214846489) (lf 2214846489)) (node (lf 8523341871) (lf 123153624596520) (lf 8523341871) (lf 8523341871)) (node (lf 1810643) (lf 1130512370469748792) (lf 1810643) (lf 1810643))) (node (node (lf 42333143932939) (lf 3359035) (lf 1108016358136594464) (lf 42333143932939)) (node (lf 8633859947400709554314) (lf 711652312464211992) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333810761) (lf 900818889842688052) (lf 57730333810761) (lf 57730333810761)) (node (lf 1925351) (lf 6124958618387998687240) (lf 1925351) (lf 1925351))) (node (node (lf 86321931657363) (lf 3244397) (lf 8560181070686570725444) (lf 86321931657363)) (node (lf 31339638464533) (lf 1008892084880736284) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854109071898083468) (lf 963886876812034132) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726059) (lf 9002947931467330224136) (lf 15906726059) (lf 15906726059))) (node (node (lf 31337759285257) (lf 89620667678748) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543159) (lf 7896026205547059920926) (lf 4362543159) (lf 4362543159)) (node (lf 52232641372183) (lf 1130531059349127182) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986667575) (lf 9003074034455920082956) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 2617319431) (lf 3408153) (lf 9002983967960930648086) (lf 2617319431)) (node (lf 1368227) (lf 107215269642304) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 8265042159511796252716) (lf 1614019) (lf 1614019)) (node (lf 8389402717) (lf 1130538759554515012) (lf 8389402717) (lf 8389402717))) (node (node (lf 918828892453707914) (lf 3162439) (lf 8560172045895129923620) (lf 918828892453707914)) (node (lf 12684992653) (lf 7084360455804573614104) (lf 12684992653) (lf 12684992653)) (node (lf 128106595147913) (lf 864791192469504054) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315693637) (lf 6789077433839769534472) (lf 7315693637) (lf 7315693637))) (node (node (lf 7822230220957885309074) (lf 3391869) (lf 9076734941847163109446) (lf 7822230220957885309074)) (node (lf 101716973625493) (lf 7379508363183486566428) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510223437) (lf 85221278220296) (lf 6510223437) (lf 6510223437)) (node (lf 1067481769849749676) (lf 6051198665889813790732) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 119309428007063) (lf 89620801880094) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115288703129) (lf 8265105202209998159902) (lf 106115288703129) (lf 106115288703129)) (node (lf 135804116164807) (lf 1130538756333289492) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986815065) (lf 1107963581577822222) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 13355901063) (lf 3195173) (lf 972868784883023904) (lf 13355901063)) (node (lf 1368103) (lf 112161125810252) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 7527082325669036064814) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510338079) (lf 1130533263338471512) (lf 6510338079) (lf 6510338079))) (node (node (lf 2214715405) (lf 3391829) (lf 9076843009546522525732) (lf 2214715405)) (node (lf 11745452175) (lf 8265042148516679974936) (lf 11745452175) (lf 11745452175)) (node (lf 1663051) (lf 900825486912454720) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 7674584199774221926408) (lf 1892455) (lf 1892455))) (node (node (lf 87421443301511) (lf 900827138058944536) (lf 9076870070726705397868) (lf 87421443301511)) (node (lf 65424767508503) (lf 8265042150715703230492) (lf 65424767508503) (lf 65424767508503)) (node (lf 16309215443) (lf 1130534357481406472) (lf 16309215443) (lf 16309215443)) (node (lf 1941737) (lf 1062926485121400844) (lf 1941737) (lf 1941737))) (node (node (lf 1286173) (lf 116561319460904) (lf 1286173) (lf 1286173)) (node (lf 1564827) (lf 918833285130780712) (lf 1564827) (lf 1564827)) (node (lf 53332287348761) (lf 138002668584992) (lf 53332287348761) (lf 53332287348761)) (node (lf 1007731) (lf 8560117990604973473806) (lf 1007731) (lf 1007731)))))))
set_option maxRecDepth 524288 in
private def p32051 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c8c03a849a875b0eb41fd83aea52f010c92552958dd61ce2902c25724094a4e3d6832d0f6d4a2e12c928aa5231b34360928f8bb6126a946c6cf0d820c0c03c8290a5171c1c0348288a513222c943c94b10b50dce27880a686df0dcc1fa836ea50b1a1c35151c981024722941c56f103b1a243534817a506207440b8c42a50730fc4088c40a503010c04e801901b949fe0d09011038242320d0c1bf039640520cec1a10036067293ed27d24fe41bc151908ea4ff0a9c1549064a4fb3bcc77482a51dc93bde7658ef7068a3b9293dc25d009a09d293cc3d707a62b7a93bc5010aa149d633786230d451ede3db86b90f6149ce01080cf233d49c6167926f92ca22864a888a0a4db1e9c3d48d08a4d7155c2a780b501f549a6499895b11be48d2933c2b305f1499637d827ca4c7166432b5261815a036292fc78f0f5d4976078802aa4b70e6c1ca840ca4b311241d352578242066a802c7f3200949564658938a4a7111c22a51118e0a1c1c888426d84ae00e4163826ca4a304840b0524f815a03ea926c68d0cad492e05680dc8f9b1e3c3d947c98f921b043e651b183f246c432b507b8c7a41ea924c6890d4641ee320854e84631a441184af99a2220346874af795ee203457c46aba0f64922354c6ab0c7a1aa2464c3f111a2232245bc959116d492655c8ab104722aea55cc23f048e2cba226c44d249209541228ab8a493113455d824315e9113611f825304a22f1a119c44d0465491e3e387c5074a17aa922c3a10bd5085e0fb821682cb059412a8253049e2ab2553d24504a2090c1268aa6a48b491455682391571491611f8247164d490e05680daa483098415c802aa47f0df4144523d9076208e411923b91be122291cc01d0da148de08590aea46b1c4c244c459091148ce0878fb4a4631164036848aa45f043c0848faca45b041c761522b83ba2182914c05302b9489e12f87210da120b6446882d11ce1232912d1971075488e09485d10b094886344855090ff21fc90fc95d107948768cb8932a437237c4ad883aa43339e43e98e7aa42f130c2548d70a42b1e946ee490192b22402909c45f09d248460248480a41f1b4440087950cad483622b846ea343256c46f500b84ae09b26e3c071013d356e0dc81af038a402a6abcdc71ab6069c6ab4dc7837206bc6e34af1a3422bc23c8c8010f21482e22b86d9096a11ba904c5010a6d481e34486a28f231e4432b5205867e1b6c01e826e81c704840ae40df81be004407141158abe091408a519d88964672901c67508ea14da900c1f5087205a411151ff83f208c28f8c68303ea08fc0b582210b8e47a64198874a0f7094c1278245154d05960b28ab1049a2bd20b2c24704a22dd20afc15f00260592824c25d008e1be41b0827a814f029c00780a490c301c4052482780a611f228fc00d104e2092058c0b10a3e037226bc95910c10a56376847a810f017402f806100b6016408480871faa411c83d830304be47e485382950e4a42a43f09089073a0a3214ad1f9214e097c8f5829521120e943f090a881171b6c13640878212042c02e805b010e41242a28fc6810f0424085805f00b601640438fd720fa0c0c39391f923a247ac85583a521161f84858408782120224043808b00be016c02c91e90e4e22148f584d70a8a47e48f88fda89af1c9c8f588850606135c8f8cfd90fee3f428f5c25f23fd2216230888489af097c39383031fb6135c8f591f0a3ff0e7414951eba3d60a4a8fec883026e214e4168852a3f7176424d51f984be1c6c14851f7874a24828fac7230f1e0e843e551f3865e10328f8c46109ae1c6424d51ef80a605828f6c121033d47ae0c48ac6a3d315147e751e788be120c2b28480a3cb1bcc296847aa3c719d432b51e192ba213a4a2c95b1289477e37d805508fd477648f88daa3b7257443f49218f1e1f2a442c5db09aa126a418c12308190c064188884816f07f405b42fd86020bf420649139296244a438c92110e147663928292a3af097c14a51d582420662215c673085524864b4892082a3055c0a3802a8287050c0a8802a842b19dc10a51d38cea16b2119c69103f203e411951c783ee471a8e8c25f0e4e0a528e2c1f72389473e46c8851929621428e6c46f121a1d3a49fc955127d22c63c787ac907320e445851cb92ba23528e4c7270525243649f895511ad241e4b48906913b258444e48339066242a45dc90d124a22ea8e3c679238b109410b51c391b6247c441518b8cf2462a8e0c8ad12b221a28c6d18d11a546fe46a895d1269258e456895912c546f635a87c6a37708e45e851b981aa085a8dbc26104c610328dac88712b6234a8d9c1eb06a607ba41ac835108e0452433c8cf109325844334837906e21228d8c129046146be23184650cad46b63c787b0a35717e42bb8594a35315dc2e342b786520adc213840ca34f07cc3368206a34b161432b51a38852052c8c251a184a20934557519f842e084c2148160a33b07e40c08230a3371bdc240519990fa465e4ad88869253208c49486b29157254445548a592d222928cac1210055464e0fc8232a32315e42d7495f92c2257a8c7c8cd12db25a4438487992da249443c518d92b624a28c5c1f701ae10ae215821690db20dc436518983e603141048115230f219c4b08844842b07dc0a68214a30b07dc10a45038a0614d28c1c5070a9d) (ReplayFast.packedGroup 6 0x86c0b992ef8b6e1f22443ce211c3e0dd41ca839b259a221c229840d05fe08c6118924e910f1c5c389845904b2221a95cc11d02e94a9e14e90d307ca0dd41f383290e26116412c8e211c3e1c5c3bf839b21d64b34443c31b05d60a2c444888f12ba232c49588e925ae4bbc24545df8bbe017c02d933f218d177e2ef87119f16042483545dfa572438c9a185df21e24cec863871104b2221c829934121ce41ac0e38097107e247c446828906fa434c97e932e910f1c4412c83830512221c4ad883b254d4d0638c846126814d0e38c84611c42387c01680350062436c81086ed09a211fc240852f0a46126c2cc924ca683136c947533f9fd24c7e18191f8a57301842ef90f12676431c99f90532572177c030933b218e41ac96a8097038a434c91a88e7123e22349768375263d4cfe22c83830e1e4bb4965d2cb11cd4cee8fc9303860644467f4810320d5177e3bf85de8bcb14c423f45dfa1d64444863805f2606438c8fd90e70bbe4cec83590d3038e4bf404b45df88c21c5c7108e1f005a00d495090db0dda134424d847f0bbe179499ec52f0a46195a99dd1fb25e54c0e88890c700be1c4c98190e725aa41ac0818109038e3fa47c5809700064adc985d0530b7605cc10d8243048a493c3548317182d4c0e88890c700be4b7c96a8097034a41ac0e281b9035e434c810905326164c0a99cc58f21dd444638b825f2222438c8fd90e705264c8c1cf83a521b6434c8298457006a072c02e8097107a257446a921108e243bc2c386eb116147ee230871709b647ea888c25f0e2e01841498375073e0e948699053036a4ce404b800325be439c2dd817510b6252c4729110a67301844209337919623a4888d11121da4cd63858488a6634c8c998533385fe0b5c05982bea64f1ce42739326a663436c36f932f8efe43aa996c6e321dd4cae97d90e6a653192435353278fb6439a992c95d12561aca991c71909a24c02990d2f321a54c4638c846109b6126c94a85d926214aee95d90e6a63f069487883e320d606e48108363263b1f44877531b8f1243bc98cc5a10f594c5e2d483630f654c5624588e112ba24ac96b87c6a6271cf43b35311a1de1f44878530fa04206e4835530d91c248d2985c3a1254a414a96bc7870d661de496b523f84b2017c388923ea6130e7c149530788ae00d4238530583ae47b296ec45f25b94b8e3c792e2a60717748f652fd907a257446a92fd2606134486d8457006a11c423792110b164bd42c3851521de40848788f8b06c60e0c025905303ae4942981c719260643c43ea929521dd4c0e97a90db26031bb439c52ff8fce43ba97ac45725e94bf602f8259107e247c44682890e1a1de487652f5806a11c4908858b25ea43bc1b19020a5f71f6c87852f9909221ca90fd21f11a94bde01a9210a5eb00d423892110b0e43bc37587cca5e71fd487352f1843a41aa977c5b70f894b7602992dca5c71ecc2c385a125c54bb612c871305114bae38d91eaa5d31f2c3c792e78fd243ba972c5870b464b8e23890daa5c3097c14952df805a00d4018902121b6168c22f86ed25bb139c24052db838a41aa96cc8e725960a1a96bc73d21d94b5642092d1919623a491a5111860a47e22cec59d20d6444424e92d51dfe01d487184ad21ce484c96852d5820612c47f4807b21c544462ce91111dfe1fc487392d3a42613a4968d0ef0fda434c967c1e7014d4446835805902063fa403c807b218e444487182a1247748ec4ad89330e654b0e007801f0dee1684240529d8b4605722cec05921b6167477f8035097a41ac0818fe900f201ec03b90c72222438c82982a1258606bc94e52cd85be0b5420652c5a39623822ced0db0e56016403a807100e601bc8889053218e3fa42ce8003007e4084835821d0362434c0f080a709e646d4944c7e521dd191e323888ea4d3232c47451b5801e006c411c5a506c605820d8c25903620dec14f817125120a222ced0db00ea438c251806f1fd201cc863807120a64444875872b00b249a414f90d310463e2c835821d2592029c279859d0f631f64878459d80b201d48718073222201c482984a300de3fa4835821d2592029c8638457001e00647108e1f236a114c228822d0fca43bc2ce85b70916238418c895d258916763d8862d0d5616742d291848f631e3c31187c907b21ec28dac25908ae0164007801907ce0f941ba8329073608b45538429081a0b5406e831b0a160bac23791b505154b2e48f888ca59306940f381e121ce40842dd811d02e54b1e32485349047115c28a846f1046234a962c8d501ba142c2375269894649a4961c4a30e654b0617180dd0a1614c486d803508dd4afe00780190daa4afa2ebc2e30bad4afe87586d905c6436c2ebc53101b917462eb85d10cad4af61d090f0a577071c83552b9a0d64ade0189021024200d486d845f254200b47108e1f02063fa4056802b04c6098495a840d04520c1c92752b585be083493052b38d8e1eb2908c4570dc616242384647919623a424445f188c2134c90845ef8bde191c2f852b18c3615e42f652af8b1611c2956c45700d6128c2e092ab8e1e4aa694f8174a4271bdc2d09212a337117c8cd52a7812e4a960d7906aa5470e0c94552a1806600bc7c5417388b2122c0b9929fa50e2392387c70f0b82122a94ec9372537025c94cc91f107d371e0ee8dc6875f)) (q (ReplayFast.packedGroup 6 0x116438b8139231a16dc30d861f0c4205cc39c824515e2346a8c6c71712421f2c87786b90e72139c3bf90db21d6163c37192d7231a11c209cc71720420694389825908b2388470f837507ba0f6c3a89261063607fc3bf82eb21d60a2c444888f12ba232c495884f11d204e424585870b6e46b43e290ef0dba4b5a578c6ed0dd64ce486d488795e23bfa42ed0e3110e434c979837300e601c40378fe900b2434c97981a5218e434c829837b03c641ac810821d0ef204740b890ed10ba49a499a48db8b76236a8c1c8cb10b9221e8718eff2642434c02c918300fa431c96f92db053a221a8c1d2df21a60164829918315e2431a8c1c1b523051ab635692e4a577210446588e9090f116424352ab80ee48968888efe91b7116414e88daa3070a7404b922501492bc603c911091b71c4c97e80a586f64bb2001d0e900063bfc052871909be460c94a80a7014243bc0d281db03ce0784024804320a6439c810906b21b63e2c95e91cf055d0d360f1811f808a027a052c0031dfe43a4871845911b62bc41b980a5013a439c2758013005a011402190db20423e2c2c5811f25d60d34863806d0e26122c470895d11aa4aec236411f80063bfc87488db15e202740229021014a13ac86d837321ce414c0d6811e95e343a40018eff11b606940ed81e7255602842758af0a557000c77f90e911b6076c0f381a500922bc608f90da91b7434c46d8af10149236e86990e315e2434c46d92d520a5250603692ab25d9236e0508045204204740218f8b0092436c016806b08b241ac07f8fe90efe1de498f90eb21da431c28a86df0e7a096423788db11a6247c4ad894110421d4c05d800ca61b097c8e452d183aa028a8c1d0d30e32137c39c86eb21de460c3f790e6a30743bc86991fb23054af601680492422436a2dac045013916c62d8863f0b694aae968888e95c708747f44acb8d161a9a457d021034e41aa1a6c5b70b724af40cf411fa1ce000c77f90e308b2414c03585bb023e0964389848b11c2257446a8825109e0d3404e802d008a010c8108f8b023a162c0068139017e11b21a6c5bb08b201ac24588df12b62444470895d109e0784964902120d6047401f858b027208f430a411fa1c6439c82985bb00d643a40018eff08b2431c08f825f0e360a4c0f08375073e4084878811d25550abe01d811d0b16080409c411fa1c6439c82985bb00d643a400183b308b2431c12f871b05260dd41cf90f10bde1c3c56588e5055e1f544a5889721de216c4a88175115e047c08e834d20420d8c571530b88be120297ed2cb09154bd633b8212a5ab077497952bb8a2a4cba95bc8d512ba01b498652a78fea434a8d9c0430141460e3eb90f095e313c49794aef8e362536275930090ab00fc2c5811d08e205d446986b192b62152001c00321d1023638c86d304be472439c839f09b64caa001c08d2662000a357c37b0511179622f804f0bc9000e00192bb034a023436992db21a641ac08481af03723e2c829902102421ab402592dd02c2436c1b1932c8d5b168c2d2932d21b50e661b185a50f65000e04680032676431c14e90d320d6040c0848fe91f160e6487392fb21ce438c03086d30d621ab435780850e2e1dfc39c90eb09ea1de436e90ed21de1e3c98b9021129a414c1d087c687330a7486990e300c2388470f91b321e24a9c82981df23061c54876839907ca0f8c228842110122bbc3e8828121de2b741aa82ff08190e661cc844907260bfc206845307ce10a439a8af0a3071b4c3bf9327230643aa8d9c6d3236525362dd811d091605cc473821b123e493c4a691cd85d61da28d9c7170efe1ce487584e723071b7c86d4003a1c6018404686ad2306000c95092df21ce41ac08192b726163fa28c1c061012e460c4209337218d460e0308887a5aa025a388c5010aa9177e7f480fd1f1502360468710860f1cf43a9408d910e0234988932a811b177c443932321b64cec863829d21a6023404480850efe47ec87590e725ea236c48f8941125e22344a6830722211d461ca839b25990c1e38c8e211c3e0c1c22984510ea20bfc206839523991d4611885e706bb0e843e44307815a47ec99190db08ae1c6412c875105d60c1c18482ff21da1c3439e92d705160dd41f083e50f960d742f391b28ea30c6c2a682c121da1c3439e8767101a1d42443c5df2676431c046808f011241ac0818fe9110e438c8788713246a239c48f894d0efe1de487590ed10124c4a1ccc39907264b34056924f063608ac2298779236e10348c182bea54f1c4c22c82590706170438788e711ca247c4a5888d10b60a2c0bb82eb0436493a443c0ad21c60a748698e211c3e1c5c3bf90eb25fa439c44383a10ef24a9c2298451062e0c648db924f0456460c3e382bf0f2e1032953c77f21d643b439e829d21a60e8438b80ad08b24a9c1f09315060e0bfc8e6835d9c42387c966835d08194c5692781830f91221e38b871308b2096482988870b764c5297ec717053a434c97e83a10bba077c3e5892107ca067c1f1879708a604841b852fd8efe43ac38b829d21a6388470f9053110e4bf4229845104620bfc99f52fd8efe43ac38b80ad0e26116414e90d31c42387c95383e103ca408408e92fd060e0c2417f90ed0e7a0c541ae933f881a47363cb87c686bb10a41ae80df01b243bc285804f100a473486d52fda49e) (ReplayFast.packedGroup 6 0x3bfc001883d107e1c0c4ae891f218e235444682590e0e0a241ba9305204200c409c807f260a40840018723011a248426790ef21b61b5c2c7847188ae11c21ccd2a321e23bfc954893900061f4c87792a5012e4a8401886c10d6a0e6481052a39dfe24e41ae8723254a4a8249cc35d0006210441f88cb123e24e44468703218e1c1c951928b21e20dd4391892121de1b5c39947039082232c49c92a906ba1184001825f01021c9c24d91c9099e0e7c86d90f10db21c0c39952a186ba118477f8003012e00d401892a121b6408426785a3104e126c29892bf0b39216612c82888d5f096438386ae86bb000c1ae885925ab17743d84859800621643d852c98e7e4cca960c28d0e420c0c2a9435d827221641ae92a8a57b4c14987525584b24cd417992d890b3438c8298eff254a49549548eff00c2000c04b80350062436c810885925114aae1828552a47b1c1491e52a98e12434a934ceff0006006495f92c10b39495677f80611082232c4748003234b1c1424450ed8fe2000a478c25f11e143a601881c1012d25362dd848a929319c424d801b0a021a248d2491180be244412f90c69257170c485c63b1216256448c49258bb21ec2488c05f00ba431c82988f1873a472244cc7e121e121763e990f090b31e3c37b9316905b1c9498447098fe6000a34cc84124aa1cca2eac7d321dd132e90f8096827343c4003c7d9000743a434c8003093a1c6494a8859000e000c09c85d50d320ecc24285f5099623c449288990561001e8748003093a1a6438c85d51dfe01d494a90ef000e414c046934121e21f548734007a1d2000c24e86990e324a54877882d000e01a48748003093a1a6438c85d51dfe1ce437490eb2646436c22b86b90da64a5487780750e1247ec4884859a1de20b63f390e6823f078408f45d5800e096487486990e32000c24e929526461ce487790db0da61ae4374877908ae12ec87590ed21ce1c3439e820f21e21e2440485d48e13001c12c90e90d321c643bc90ed041e1c3439e90f105121e2444786b3119624c2363c07f2681165e2cb86568a97152c32b408d88c201fc2f3849a800f431c3638eff027243a434c87190006127494a90ef0102097c149839f21e21e241ba829105d6118424d85b723d6414c5778739011a436c3b786e908ae43b487587090e7a1da44a3894912ba255449588590d66001c00587d502ea439c0d283728d8f1a6404090e90e3204e48f5905300ba000c24e929521de097c149839f21e21e241ba829105d6118424d85b726461ce404690db0ede1ba422b90ed21d61c2439e8769128e25244ae895512562164359800b012205d234cc69900b2438c22c90e910ba3bfc038807300de414c8638fe904b21c4c36387150e2e43b487882f30b820e0c41646c7800643a442e8eff0d8e438c4a690db0942439c49ec1e706e524461c190f08d8f1a6442e8eff00e2414c03990c721a60dec871869910ba3bfc03990c70e2609640378fe900b243a43bc877f21da43ac179873d0d8e0a2a42ed0e30006129486d84af10ba439a46fc95d127920b6416828a917f1de42a945578a02195a2a9c5530c92155a34cd0e308b2000c24e90e9027222fc87384af09421a6477f90db218e01244a6806d0e26028c38b81a503b607848789053204216e408e838302ea216c4a588e5091922fe001849d10ba436c25292cf1dfd21768748003093a1de4876877f21d61cf438584590dda1ce4360871b0e2e4c6486390f121de0964404931b0dba1756359892d0ece25544a44139a1a6000c24e90e902721c5c2ea47518b4218ba363c769111e232c4a745cf8dda173a356c68d24d51a6600190e9095e128477f8aef21b5175694a92e6827304e487845cf8b464b7209cc7dd21a5020e4b488bf07e1000e00181390105083e2ec87c4827301d477f807b2221020e001805921d2438c22c885d010601c4039806f20a6431c7f48713041e0dcc87385bb091623944a5885b20d608740d9817302ee04741ba813920410d4e08e81ad0b1600fc09d420fa5e24b22041d0e900064aac041413987c60d8c97f40839dfe414c952888720a604e487190c70e263bfc42e845900b2020c87385bb0916237c4ad891120d6083c34c9020841f00c45784083910e414c09c90e3218e1c4c77f885d00b24b7c835808321e217045789021236a4c72041d06b1dfe04247c592df110e020c829813921c6431c389885d08b20164007801b1c42387c36385b70baa173c24588e111ce257448f88d5111a2bc481086ad02ba058410783530cae1d441f28451259a1404925475184b20dd43a883d905164636175831a95e3116424588e51296216c470895d109e04740b9817504720dd409b833307c51b1e38b8eff25be04e48718887218e1c4c12c885d08b2007400780191c42387c57892b5231a0e6c1ca8751081a03dc15f86c70f89463600e801907c60f943e5835308a21b1c966840d05fe0afa578ce211c3e40848c6875124c2492c33c918508a610a41f347cd8f1e1f1209cceff027201dc8884139834a438c44390c70e263bfc42e845900b2003c82980830272439c2dd848b11be256c488906b03d61a6697d90e70d3218543f3858721de1bac1b187cc8273414c0d2845925be07948359021023a04247c5813921e217043878383255104e60f29021023a41ac0d2871304b2))) (q (q (ReplayFast.packedGroup 6 0x7dc215412b83f604aa3ccc8010f310afe13082be8523097c148428f84be0a3a108c1f70421084e0fb8212843307dc10c427d84ba09f213dc25d04f509de12e827684f3097413c428d84be0a3223ec45f08f9120e22f84828e87200c3a1449b88c2126a198c26306611616232858484eb097413a422f83f208ba11ac1f9046908b60fc822c88ff117c23f447b88be11ea0bbc07d02ed0236391808c90c301f4975470984c24b22323c079263d179e04091d0872b117c8ef411b80ce01b47f040078a5211fa001c003072a438c003806d218e1c2408d439982f200aa1cac11b00060e641ca90e68bab076c43043998732000c3fb87df0fd6434c87890ef0bce47d21ccc39921a6046c82980030c8e01ac2ea90e2910f01cc12f83030521217632085548c8f001c08d839921a6000c2eac5d50c8e439a2ead2a70733175487383990236175487381e720a601ac87186af89ba029a2eac11b0baa0a2497d45d5a0a6431c2ea86af12411ec625c89248d5f01a408d800709ba4b3a2eac00321a6175482990c721a6000c03480070236191e05f8898874b00fc49243998236001c00183958f6202fe26e84610bb20eba003c11b0006438c00384ad09460e54873400780061abc05f90d30732001a05fc007017e000c871870507ae0f141d290c70c8e4bb21d2c0030fee0e948734007817e414c45790ed000e439a384c70921a60a243d8485b8c7a213e32085508bcb1bcc2f242b788920ada416c33302c102fe00180bf0d5f1fc4873428980e60a2205fc0bf000f000c38490d3000e43c43579288904b232c44746af8b4a0d8c8d643a58fc243c439285dd074a4ba2356c29f0d5d177e31f85e88b3b141429d439b8722103205fc0030fe2438c08d800321ce02fc2518395a5a6436a149c5010a7502fe95490e70526431c810800321c6177c82992890236079c00187052426436c01f80bf070643c48358af106ea4bba05fc11b2426436c01f811d03ce000c95690f10d5a0e541cd8259017d11be10d8489253e05c205fc0030236484c86d811d255a43c401f86d903ce1c1422c80bf091223844ae88d508de4b8c41686f121d502fe001811d007e1b6438284590236388470f8333091223844ae88d5104a213c237800d026e142c05f859c905b046c7108e1f0a1614542cec59d1f151ab6001870520d64bbc57845dfa1ce0e6600185df0236079c00192d50731177e1d087b08733046c038819f002602721aad21d0e650c2e02484e91b8d0a4e9548003023601cc14490f10732046c954807321c6000c0f38293093a128c051804921b50a4e08d92a903ce01cc14490f104be408400190e30e0a388470f87d321de484c86d829320a604742e08173255a0dd414683e307ca10841aa8445081a41ac1858ae28527000c08d8073051243c43e990ef03ce097c7108e1f073a0a3414983e307ca1c842108355088a103418585528bab1fdc873459da59a4a020bbc25f074a476209cc64f0be5046e0018eff02720aa4869811b00c22444871411b9dfe000c09c82a1218e046c12f80810e4e4c0c148411b80063bfc09c82a1218e097c15490d30baa3bfc952800321c61c1422c8eff0962046c2db848b11c2257446a859d1dfe000c09c90e30e0a1164258811b0b6e122c472894b10b60a8486391110b6e097c1818291051a1c841ba817704361ab22cec0031dfe04e4150859d218d1756829839d00fa0a3418192248b3b003c03c92690bbd046e08d80031dfe04e415090c700fa097c15490d3073a4c0c146448184be0e7c392828e82373bfc00181390542431c443905300063bfc09c82a1218e0aa4869828921e2046c1ccc7df21cd046e77f92a502350d7612f829305220e4417e411b9dfe000c09c82a921a60d7481081e521c6116425882a1218e0a24878870f11ca252c42d85c104be1cac70f898b15fa13dc2d1805307320a4414686b506ea120c0ba811b0056057433c92728733000c77f813905420e64863435d80063bfc09c82a1218e221c77f81a9023a000c87184b108b204e415090c704be0aa4869828921e21c3c2e088e51296216c0ba837525820a4a144c25f105904e677f80030512127425e84b1098a436c87190e708be04e402c805f00ba431c8298727251d04e677f8003051212f486d845f098a439c25890e3093a388470f8939027207942d18053104e120435c86b50dee43bc1ae85d910b90d764a4862a827324e477f8003051212f486d845f098a439c25890e3093a04e40ef85db00fe126c39190f10ea2175209cceff204224e40018289097a436c22f84c521ce12c48718e1f20a604740d481390b6e174c2ec85cd21e20d740ba885b1296222c94590c704be020439391c905220e44181830502563fa42aa80fd0a123e2c027802a82733bfc1448003097a436c25890e3093a1cbc09c845f00061c8c24d807b1fd2167407e86f30bca3e2a49cc289093a3bfc00184bd21b612c487184c521ce24e486948ff92c223fa49cc45f00061fb43f090ef21e24b0c2ec87230935249622b86d9255d219e433844e85130a24490d0ed21cd20fe22c894c8f231e4432b81290b091c0e2d3926287330c0c955435d86ea0e0c98690c68513000c144892506b90a261ae8eff2552244400187b105120d741cc905300fe4aa477f872307424af4950428986ba0e64829807f2552) (ReplayFast.packedGroup 6 0xc083906909be41bc8e887df051241da2b1c44712b1046e4118fe103621274001811b1fd613c426e84e91fda3f9c7f2856321a2185447148fb8cf2325a471c6d91c3e22ba30ac50b0a1e4a041718fee8ac707740f38fc912823f8a08dc8231f9a3f840d880030bea1a5c8128fe702361fd47f1856321e23f242dd81b30d522c4a2b1c713093a069404d81db03c23f247e285bb0916238c47288fb122618542c3858b0b1a3f947f886f70906142c2b150258362137c3f88fec9047208c0d884df117d387e47188fb11c2472c23585630b0e1a4c31648238362000c87b90d52222409487a800321f6387c0d884e9093a000c45788e9104a23840338459020e2b8c833904121b6010c48f86ad0036419441187e520e9436e8e591df201e00fc905850b0a1e439282bc50f2415409687a81a500ce127445788e511d24a1c41290ed03c6079c86d9057233e409486b811d06f605c286dc10721b5444687b81b1000643b426e906921ff041c00150fb800643b6083906ca1ab43dc001807121da07740ed90f30fe6435287bc0030fe2387a87ac10720c543c603890ed923e2b8a875c58b08d9439683890df85c64a02868d0d11ea50e4e1c9819ea1bb01a43564445888a115286dd0650d5a4102868d2b71dfd431e8d088aea18b1c14835c489234224cc86c5055a58a3bfe01d8efea0a71b8c238505182da122a0d8c1b1014d408e02490218dda11fa5e5c0730145213e38b8738875f012403a80a28363213c5e583af21b606c487680431a423f247f08fe703ce3f8c4a088bf1fd92f2e42783af036243b486d88bf0086348400181e71796000c810810720ca41bc831894186f60a7c4a050218006041c8204c97884a46125e5c10720d12576223822c909f0ebc4ae8fe721b63f247f585bb0362213a4aec3af0362436c001855323122f2c08380ed12ba1dbc64b4fe9889608b25e5cbcb020e25768ec9068875f43b403a91b28363000c1d790db12ba078c0f381b1000643ac0839067093e41a20d8c07512a2254c8359051036212d470fc10720dd0ebe00183af1c3e22fc8634e1f80ea25448104d2180e602825efc7170f990ebe5ef83af117d2f7e1d78003020e387a1d7d0ed0bca010c86d800300ea0ebc4a8895321a6126c8c486ff0d6a11fc29185550d122f7c0f1810720a52f7e0d28bdf03ce484c1d68d211fd215840838bc120ca43c48314fe9a222467c10e91e497bf408c82990551fd2047410e90c521e643fc34b85bd17bd431603184bf21ea43ec87b873d07060bcc3b481712306253a80fc679042506c68628065203e437c83390d1023a08740d85051a0ae12d482850598b5a193c29b504f80e625a2690d057209e1f8482c495d92ba01d44a890e521ba12d4879484f80063f3434b884f1a4147963f69074a3bf019412c900f1ede410408e80370156147a8ecd06d0b7641028e8d06f0fee41928e4c5a9233546e603a8950a36b1c542a950219fda40840f392131fc61fb47f851ad8a0a02da006d2870019467e82b821d20dd4626348822ea0ab415425f9056a047409425f9022a223413c10e9064a1e30dec1be9058a1df144490650ed95c6000a875cfe7093e3f9286dc00321b6010c571cae31f9a04047b750e7a37e4362872c4bf0966437a871d0d90db200fc49a91cb08e1436e03880a0a1b31b6439950d38e3e126a863cfed09523f9a835cfed096a3f92829d06f097e41b2810cfeb097e3fb27f4d0c9097e432a7c5d2cb122105de0bb90629dff14449054e218242256a70fd06f095241a257ec68b23252bc6339821295c7041c0868f529573481c344885c9317154c4b4c30512c31c84148495d92ba439424f90dc92bb12cc25390d8826f04dc428800c92b7066c0cf844b12b31a448c9495584722dfa4a9c7270935254638c849a909f481c344884e90ab06b442a4791a35e1e424a6c725248d05ce035817283631c1c0d8494b83ee467a498c41b231124be3859254855f06f415748db80da236a003c45f000d24b603c80a0923f010c04e491d80de0272411c1e510451c3e22c870e814b01b4052408b84ae022a468c253157106860e281a0840f07cc103421f83ea087a112c1f50449232e33c91b8900f1fec403426f84ae09ba104c1f30411082e0f9820a840707cc101420583e60812235c45708d511b622b846c88e7115c239422783ea089a111c1f5044508860fa822085170964145448b88b2122a143c259050d202e3fe880a891b116424643a589720e9245ec8d1117921ee468887a90df2344437484b91a2212a417c8cb105d210646588409057247c41548e7923e239a47cc95111f123be4a888ee912f254444b484792a2211a456c959115922564ac8894918b2584462482992c220a247ac96111e9231e4b488c6916725a445948fb92aa23ea410c95b10411e364a9878c8d6724c4359491b925e1aca48cc92d0d6518ee48e863a922f246431d4915923618ea463c9150c75231648b863a87e3231c1f848c391860fc2460c8c507e120a646083f0801b20a4006482190420032415c82b001920be417800c929307dc97a493980ce4cd2492c1e52369248603f9290922301b497643af88c20eba46ac25d24c909b6370826c88cb119491148af80da48d244cc2a52409209e22f8826911f117c8f2429588be0a52445c07d23d5221603f88848857)) (q (ReplayFast.packedGroup 6 0xb6c880829b0115185602382748a3f05c413f80bd200e4b3c89c80a703ba42f483083ad043a0dec8c48bbc82e31274053851f220218548aa86e7093a24949679139052e030481e803f067e09bc43e86b1017a401c03281dd217a418410e837b02e1147e060903d0c2a455401f8457093a24949679139017a401c0328259008e02846e3807520c242f48b2811d06f60874251817122f6215c377851f04f202ac16d8fc08c2b12744409173017a401c30a9101072a14a47f5cfc1104303fc85e4615818240f424e888122e62494967913924264604024803d0dca0a5c30a917b0dda20840038fc0924b12748bc892522f612b425c916522aa01d45dfc04901412496440878322e5221e41788e90919220605e90070d5b041c85e40c18d5a459403a80c122f213741a64853a3b60eec13746ad818245e40f18045109a447c35680a6909b01cc04e46ad818245e4278917b017a401c0338705093a12244748825109a01c483086ad227224943f29180909b03048bc81e30b69030602280c120c2167e03881d501390e8e8ed826e818342f40b385f5008a02f4803821d018245cc1d191650bde16ec3f8917b09de3484053911f03c244e41d6837b23122efa1d1c0c122e6011403a90da855f01d426f80a0818302f40839006817b01bc05e915521ca45ec2cf8fc100920284272885322e502f603780c1093a0e8c89c884d223e02f404e81e103ce076c85e903d22f2418444388e11102236442882af1f82167c8bd84df22ca1c4c41f4881874644e403780bd013a078481e81e722f2162c01f80c1093a0e94238917b0dce22048804887874644e403780bd013a076c83081e722f2078481e90bd018212748e591e120d20abc7e040bd909a447c060849d017a00b40238045220240f4373829b22f613c426f917922ca162c95b8470909b0e8c89c80c1093a01bc3238887060645ec393828d0db245941ba839d072e4184426809d002203ec496c69123fd2136035845703c2079c81e91790b7621521d1c0c1093a02f40378e971d2a21348808047110245ec2cf90e7053e3f0488f888706061ad4393828d04f209ec8b2832905b20b4c20683a320c201ac2b6848920aa45ca440c047018213bc377917304f20b6c7e08853821a42f2060c0bd00de029c050802d008e01140219101207a3f0437380c10baa44e4426c2a5052e45ec323911e8bab079c2ea917920c242f42c582af239e11c2060c06f017a02840239101014e21348bd8647223e0a5c89c81e722f212cc25080c0909b0a9425c913903ce45e2060d0ed22e502f603780c1017a455402484e9014102f606080bd005a011c0228043220240f47e086e71042127426e84f109da45948bd91730e0a4352410c0a7259e06940ee9139217a418419f8201023a47f4137413d90a22202060c06f22f224b481e90d122f6191c88f90e522aa00fc2c580bd008e010c8808fc10dce43d405381a5018244e419f826f110221447f5813c81831b9c2c5803f08ae09642ea9061217a047403482af109a214c42888211106236480580c108e543d624e84df08e24adc8b240bd80de028424e80bca1cb012427580a0a1a31fc48bc492d80de0114050809d093a078405e913922aa13ac3fb917a817b01bc48e80bd22f6191c88f80a109be13bc278916522f242f449690c711a641a481e81d520c217bc2dd90e507660eb41bd8c0ca0d300fc2c5846d08e2142c373929705b64402496d173021a3f0205ec91d08ae167c36c8fc10076439c834917903c6079c0ee903d2272418408e892d223e096403486ad1112472c28f80bd241924b6873906922f2167c49690d109da45ca873c6ff0e0e221c88f50698b3e41a48689172a0d341a48b2806f21b713640505069923a1c1487391a1107e41840ed90689fd7080485e4615a4261fb48c0459f8c2a02b4021806f0142127487a91010db63fac8aa845f09d2134c8bc91650e0a1ccc49991a1218e20fc88f906104be0c0c2cf828c9fd743d4880806f0086028424e86151fd645cc86d90eb223e1bfc44350f580de010c050849d0c2a3fac8b980ad05b6037413c86b508ee221c8aa90db223d1856056804300de185404e910105b649ec06e80d921e3052c2148679230918560378043013a3a54152829b2272447c0ed83030c293fae03780431fd60282876c54522c943ae02086db0e6624d48e591db241a402c28582c1252d3fae03780431d2a127426c84e509da45948aa917921ce431c88f888706061b0c7f550e780de234c1d2903d013a1fdc872c1e12271436e38390d50142027486c89351266472c8cb90c722ca13748bc83a5207a07840ea913921ba418286ac04321a3165c7e050698fee44e2416c04108e209bc2c3882ca0cf1c1c1508286a08322d41c4453f80be0a8487445398a72190429f5025807e43aa7f5c28d04be02b42cf86149fcf4824280863d0a9d0c3e187872123ad258618789608c2b0a34927844b0461167e015818b01f5165e8738efe8363167c2cb4171823a06ac0b8411b8362185408d8fe709ba40947f5483f80d620fa411c72523ed1cfe39f88229fdf22844604fe5824247ba7e4c32906d13f163928290857b0af43684e1fa58a24e230ac6150237121408d898b80e6262a489c5a90905238e3a08823815e0afa30ac1b100061854083906909ba41b230ac11b0362) (ReplayFast.packedGroup 6 0x1efc113838925b322dc43a52d78e420a3a96ac57d02554b4e4378904a5930e1410e82f492ab09144aa52c582960db2960c281070d4afe096918499c71ef467152bd8d0e187c35252af8c3e481a956c15306d94aae34486a4a5531e943d38cb8a54f19cc94152a58d164672951c31f0502230445582f6a5431c743e2529f825e081a948c15923094a3e4808590a29b11a42fb914ca51719cc64b5289863e020a931c68724c549ce9238518a4d3105433180cb24cb04d410552638c2e1a9292ac71b051d491e47c886aa4771be413b451b92ca23e428d52359092217a912c05104e9488e065874d1d6a3e341518fa2a43b1bbc13b51c58ce64712908c27704ea1ad40078290a41319cc10b520588860f7422a4115819203b4112811523fb211c43b51f780be12bc38980972436122a8dcc6ef008e09e28cad0fb09be062405150fb89be46e2876c0772329419e3898286861f01e41874087810e025a2a3c70700be419c42c831f086e0be445588c0801b003487d854721d9478601a81cb0997132c90847b1806243a490f87b0a0a7163c82951818df61384003496180f225828bfc33304dd45ee027852f08fd45e601884bb0ba945ce026827885cb1bec17251659176171a8aac87f04dd440602891e0905b1b9c41650f78d1e464a060c6fb00aa030285ec9090b8541ae027847ca0c31bec02a8482a07b0afc20647418e820afa803c035012d3f06090835f02c13d362ed84cf12a53a5e028836721a1174e1b0827a85cb0154985400d801a3a5c7e042b78a3a149409ec5d30b9a195a006c13d22f60b940068f4d056e127426184b1098a12f48b9916522f24554027852922fe0e5423e86d30d6a1bdc88085870b4622148c08033207a41841a281a9023a04ee09d826e856f41ac8b290f7200e42f415b51eb85e6419a8bfc4cd000d41ae0068f4d00c245fc09e917b0e020b948f5804f20d645528fac5a3104d47ae0068f4d00c245fc09e917b05ca479436986db128244028f2c7012475472637684e3000d444602991c8800f013c003491591f224522a5c6ed222115262a4854aa3c31bbc8efc35f04f5475e1a091d6a3b31b9c90651d78dca09ba877c6e721dd474619483aa827b1e0c876413b827a04ea8cfc70d050d44e6863883aa23f1bb42738738a1eb0eb41bd8c08a1db45cc85ec00d1e9a043c85e439181020d72172d17f001a3d34172839122f643b47e0804d22020a6487a911ea1db0e448bd800d21da3d3274bc00d1e9a042485e446f8e32136c39c4391801e00440068f4d05421c0415482a7223e44e4880805500a201348aa903d1f8212f41c8916508de41841ce828d0606467a237c00d1e9a01840d4811d01fa401c181828d01f60dd42374391801a3d3474b919e85cb0b941c88fc0a39f01f409b51c3a3060d7435a827b04f20d4416982fd081a0e5c146519f81fa401a8c1c2d906b209d2888c4d108fd43b63c1810b22e53a5e03d800d1e9a0a8488f83031d2b1c9c1484391801a3d3474b8e95021645cc07e90070f0645ec15082a9054e447c89c910100f20c0c146829107220e5c35a827b04f20d64169840c85cb00347a682e522020a6488f82a721da45ea87ac64721ea401a87dd00721ef00347a690f5820642f2876c647200e00347a68783020a45ca172c00d1e9a43d489c82e5223e0a8487650f5801a3d3415490eda2f60b6c5de42e59d2e3a5417282db04f249ec35a86b706a20d7417e8019051e0afc1cb840c85cb0d6417250e789521cca0b8c1712419436e01f833f04dd435627880471b8d01a6034837b10b1434637c827aa0d31bbc26f90558e321ce20bec17d02553fae0238073026d2ef63778278910315e492648218cea0a4a356c0410dce175419f88dd060209ba2eac58b08e105c68e5817085cb0b9413a451f8db61cca15bc54522e505ce373900b238611c20b8c9350e6504de38d86ef01834b84148827b056e09e205ec6fb04f500360b8911f00e600340b9851f22aa02f48bc84b90ba902f605e9007001a12740b8911f00e605cc05080431f8202ac023910104ae147c8aa8457014e069401680c1207a4b3c0ee9139217a418419f820100c6047409b400d801a3f0405e8821200d17563c1917a8a3f012427280a0801b02f48038171223e413c8bf800d22ca24e447091cb00e6030481e8043014205cc27784ed09ca45ec8bc83a522a911b637d827882e7003405e81711316447a006c171223e01cc05e9007001a3f0402180a109b21ab48b9400d82e2447c986837500e6030481e80bd200e02ac01b817309b2254c05080a70b6e012402381a503124554880906108ae095c031811d001a05d20b9c0bd200e04048b941718a3e45e40b880c1207a22048bd817300e243948aa803f0b16175427784df22e6459445788e1239611c423686d30dce14448808fc1008e250616d82788bab05cc03880bd200e02840218fea82e722048bd851f22f205c4060903d20c205cc8b280750e32137c872849b014e02848aa868d005a011c021858b0bda44047e085790dce307c2ea8297227105ce060903d0a3e45e40d6811d02e202f480387130b7605cc10e90bc924b01c40ed809c9103434428fc171018240f428f84e909ba13b4278915522ca45cc8bd803f115e23848e591db24163bfc2858fc111024a040f381dd2272250483048818582)))) (q (q (q (ReplayFast.packedGroup 6 0x1be49b052f789764bda829c03f20a54c560eb9314a5db107497652918cee4a42411c5dd10453d3603f8f4ca56b012c95a470f80d61c3a57ec44715f9232e0fb88caa74b109410a427d8dea09f2489c6f7122511b602a846c92a702044a948d580aa23529d1c447124d4bce97982c8a6bf19ac9af53a18d1618943524151a30a085c0568150a73f1994098841f040d4e7628085670aa91046208844e9b47199c9a6452d8cd614b26d0cda31b42195a7f4c1951fd14cb6338932ca73708948fe8116a7331a0c0b58222a72f060422583a6a72b464c4aa53938cda08229c8c5010ace14ea1f8c50107e214ea9c7c5670d4d0fc61f88554a71b19e410b50238ad20a4a296c0c704110fc6927807b0a9d0dde21882b3089e0fc4173c37705e909f602682e704f9148628086570a4a15521c6c5210a5a195a1c5c38d07da0e2a416d1cb23b620b2489c0531225155e87d868d09be1bb42f890230cea15e42ab538b80821b9c23848818cea1404440538980e204840ea819ea59720fc965806887ff01fc04683fea70f0d1413753718de64dc29c2c06d23c94e0e03f83ff8bb60ffa1aac355050d4dae2b29276925f01b4497500b80821b9c8055239803e48e294dc4e326d5220e86d81bf2536220a86dc6e721b54e0643e86b102e94dfe36c920ca6fb13349b5529d899a388e29383949c3b01349be4d7980a2487a6b5c055243d358e6b18e231c39358e6b58d631af13916029929c9c3b39141538e1c9c470aa47114d63854a0aa46b14e239af20a8c711537d8dea0b9c13c537989a602829b7c047243d07f60fd81fd26f1487e16e93168ba7487c87445a98df2174a0b1c5a902c504ee37283450275283e4d080c5141d21fe43f8898a3331bdc9b74e71a332402a717c4a509111ece2d087b29c071c6488f4e018caa07dc32281fd01be03646fec04f0a69374e07285509b4b01f46cec39d051935ce2e9827b06be16ba6a8c68504492c9e36a82a10e65193632a864d0eea4df43c08b2706063a542a74b278f021dfc3ba8d51164e380c3f88e00964f1e043bf937d0eea35449bf86450c9a1a9c0fb81f90d560954593810d1b492c9e0fb81fd03f236747388e2f1ae601bc0f080fb1ba60c541008b27167e0a6c0014d519aa24e049c193851b16042c6fe538583ee07e4553538383ee07e45538d5ea703195432680a709ba153a6a8c1e71aa24dfe9bf8d9d021237f29bfc10b021e362a6a8cd731abe04346a8537d8f024df274ac0811d294df63ba937ca53b07ec0fb929ca6fb1954326855491b712bc46d537b836e16ec8fb53798d761af401553778e0a43629bac4610a9d2c9e0238b269b4b36943f88da0a6df13849b7534580a24d129b9c0170da14dc6270852726df168423d416386ce058a9b5c6f326d54db60fd81f90bb6066a9b5c52708fd165e25a8596a6cf01841519366a6d30a749b3c1cb012d4d964048d1887ff07ec1ff840503f2066c0d181df075131669b2826c96932d240638c58a6cb220c94c8086a57316dc1ba805d03524ae29b1c5d907552c9e0fd81fd04f2097435d802a844305ac11040c18e4e0204060425584aa2c9a9b0c36104ed4d7e0658208a6bb1d543ac86d0a6b7198494f5359831a064c01553578af218642d6534586ce4d129aac08f02314d4e225868f032a47fa9a8c661049e4d329a7c44b030208b2117c68f030608ba493c68f030647fa425c44b032208b21f5c84b124d0b4610c91110a710b3616883eb059904e634681390ab11c462b48710a69b106c0628208964f093c1228b26a697451479d84a522b54d2624f84b71e31146e334851b25d94a4e94983688a1322b4284534780f617ca9a2c6f904f925260a68948a63710a498d534180f6126a4aac95526824b6a9a1c6730d4d4d0612192f4a67f05342d64187830e07ba99bc7bb25cd4cce33991a2a663205469552db99fe203468052c98f4e1ea468e51bb8c4a4b725b7c61f25b925564aa8b6f25ea20349984b6fa3762e0a4aacb6f25ea4b249538954a4e30c7c1dd80ed25b5326644d88a505e9255699b8955084a08541228c231a360c5c64c9333056649c48c2812d02964cfc65e52718cf2349c68a841d0f4a1d3493892eca67f105413387a90a124ba697482c8a677204c40c8d2aa6731c941475337848a317a99ac7ab06954cce05c80c9238e3452998c23917014cbe2129204a65b159c35148798d0a11043e18878a65710841ef8454a64f01e41465321811a254c1d4531f8c4a1aa21a4c8ad0691142620a8267079e0d3a05bc509016d4c7605c82c8a637052c10853178dea09e2934c41b24d21eac437896725d94c561ce807d23a94c462108454a5934bd498892c8a6272034580487982de202c43c8226a6234bd49538245047e2bfa987c08311360b2a984c07d05194c0e37a8276a59308fc11c8aae91830a0421c81f51186230445b88ab25914bfe14082f4a5fb1084902496392c60d2297dc66f25054bd65e7880d17a1498e3379262a5e70fbc1a452f1884a1152976c74d0cd2201a975c5010a694ba6456889ea5cf15dc2fc85c697871a1c3534b6f96de2f0c40d8bce8eaf1d6c3ab86d0a5bb15bc3544bc396de0c645e14b6f8632090c96e92a716dd1926324853aa5cb04b41a752e38de64c2a96fc83912094b761228cfca5b710e434192da96df08e45b752db82de) (ReplayFast.packedGroup 6 0x1084a1f842101521152075cc77018a2e62074cb9b018a31e2073cf091df60a9478740a986ce510421083fb085e0da40a780a901ca4c9c15a93f301ce0a049fb9063289e0a9403781d50142420407d90430ada1de405a837f28be5172073cc3f17de2cfc5d387fb083a0acca4893b281530d9c21083fb06d2054c21780a92882039c15a93f301d20a3499c8fd128b2510a074cf511f9e0a04a4a40e7a8824ffca0881f301ce4ff49f980ed01d603a413440e7976e039c13540a98842494c0549310856b3224655843b056902a6a20836708420fec217844306d2053c0a9926101b202a413582b527e6522414093dc856b32a46558bb727f64be46a8426ba8824ffca0881f3291a4ff49f980ed01d609a612b828117ca2eb44ee8be71b461fec20f82b304d209ac4328083114a0c9419382b505ee20bc3b286b2a91b51a46544367a8821be41b382790026003c023948d262116b632886430b5952565f780c5167d3b060858ec0a7e733d49f98cf71782524e432843f12da4f62a48c38110c94ff69ff80ed17ca4ff45d6841f291f21ac06282b311420b22a46c443088e0a340f881e90346186c31087ad0d824a54a44948ba89a3ba483c82a1211d5226a378c3ea90f059c0e7548591fe165291ad23503a552063339480a82f505c61a51a9923e010c8d4417f82fe4622a41c667082652060988206a8ff0a6c83c4029802e00a40ae547d87860f5c575547b883e14b2a35d46b10e951e692e9188a8ef107c8d354758922154a283c7570a0e1b429efc0ed27bd51ce32193a899e31eec678547189463ccaa37c80d188151b619483a6a8d7135c0e8496792ce201aa34c80d1955519e8ff80772325519604e891f008a0842a31c63d0c821562a30c7ad06d5517e24794498d1a153a04fc043013d38063468e00a883510418c9448a8bb1f2484240d78cee035a431c84710c5516e3928079052151661bf8fdea8ab01bca2a809ca8af01bc0509455802203eaa29c06f046151469c991870221513ea2782a3053a418aa27cee7052e3b92a26d44d053e0a74779544da1020aa4773544b91662192a24c80d277151160c09445272d05e634891ff02f2464aa23c2a520c551161d58725052201e4116544380f201f47e35441a82a0c64687543f88861152a1ec013033d50ee0398fc4a87301cc97053ef878641e28d4c01901b50e1e2fd91a885f721dc07688ab05e908d617d83ef05ea0bdc072880927de08d217dc385070e059c404823501ca0beaa1bc169071150d640a8d4ea867024430981d282b319dc0ac54318d0a480215ac2b50ec60bda09cc07d027150be0478091184550b69ec8be4a85705b43e1838aa8530bd41f78384a84f2c646548be5277a33d2a09d41319e95096450887698972eb49ec8c4a9b472eb46d18bd8a8470fec1959421a4ba464aa0fc8670405507697c93d8a8371a344a95415902a50520bcc17924b9380670085ea8c6f25b407683810c6e0892a0cc12d02a6081c1018667018a31baa0bcca3050233ba9eed3dd24aa3f3aa0ac81b1a9d504e61f8281195150465fa80ed174d503e037807703d550360ef91fe8e231a443b78710a5ab054c19592d4a81709941b7471181f21c42a04c5152249192631e8648a80f156c08b438183ea25b44528381010550163468710a7b31a149ec540398f24ecc5cd439982fe0e62a00c06f01414ffe59780ed16b120d641a8876906f20dc45153fd975a4ecc59753fb98964ecc5ac53f3a7e6315296ac17925a9497607a925ca7f30fbc1768386871f10f411240f385ea0fbc1c740ef81e603ba9e0c0ed087a4f029fbcfd1264e41e29fac8a110d54fce9d98b6a8ea724343a953f1828a055401553ef82ce0e2a9f6c675279d4fae23a8538a7d3163c87140ef81de00aa9f3d1ff2362067a196c32d0f311d0e1b5836d00a209e2283c5070e854f96195802a9a0f4a44683438185ea0e0410f4e018c9e153a32ac6450caa380429d42bda36e0af420653e3809a2ef29f0c217230a012c92553df85023f3a9eecfcd1fb60a9c14d8ebb27a63f3a9edc32d08194f660768224a7631ae435a87caa6eb4ec41b8446388c64dd28c7d18f089d4f5e0278482a7ab00840cf53d380e60a329e8c3ef05ed4f3e23a8534a79b02cc15f53cb88ea189c2d853c986a210320acc15904314f1e1a882e882a319dc0a853af8e9a4eba9e2c5650a714f0e40d8cb2a67f189c99f53c18d0608929dfc56524050a4e2b28292a77b03b40b4821ea777112c20653b99a9e206c6884941809a2502948c42925214ede0b7868304454ed6327853481af109c0ac80d704314ece336934ca763100c17447a18f424c929d7c0c9059d4eb6165882904ca0c741b553ab8ed61db436853a9885246129c3c68d0aa94e16064935485a319e41684115887a04529b4c4ef1a414b2e38992caa6cf12a49c24b278e0e2c9a9adc05f26d131662579366807300e462c47b189721ec21c8c7270721479625491e4a1cf1c1487352c58dca4e1a717c0611c5d4a7e125935a84431a0c11051eb88524b12877c417253d021e01780868a7f131429f47ff80be47aa2eac03921dd05ce0208172872700fc2ea4127824e0e4a2ebc04f0bad1e363ff878ca6bf106c9af539d8d124e729d3c68926594e4e20f9392a72319c49c851d980824762833c06d20cd4db603f936ca6c3)) (q (ReplayFast.packedGroup 6 0x3a607480ea86ef0ad475280a727a624b47b8892500e2504c00980450092067c7ae9357101a351217dc0a907be510431b842f291a03241598f0905f6469c8e380e9901a03a20a2c0b906ee051457c8da301725104223873f0c7a464c0729467051a523421782b505663b9c0889413108a1074a28889d101a4ebc5cd86791a7105160a28af892b3247c021801901b11cfe4968071123d051605c8377088e368c0fc82b513ba46dc39f93a902aa051239fc0b906ee07e42238da3056a27748db944101be1cfc34885690a0247fca33895927ce195c3ba85e10a9d25660fc91af0ad214046fe8292856b410c9fd82b48e7f07e44ee840d0e7e25624eec64b1ac2519c48f495981be02bc06c82bf009e15a4281437786ee18dea2080a907be523421790430566256420e863713b934f63068d3ca2e71e744944d4597362c6c0988d449beb1e3c8de87ac9b4702a41ef8af9a82a2be20a2c14518af1a448d79420989709fc1d34bf590ea257e26b81ce905f19ec8b983688cf70da437c836c85f3112c1d442938d22508a054c0a9277202a44068292859f107416782d1a4de201a166c32927750a4ea1a8d0e815302a421492531b4602a4214925305260be441782cd0e8a19ec0fa944112be0c74194948d056609a416882fb10e61fec20e882892bf0dac37a87428cf707d4054842916322b6458d87fb083a0acc13493d910e622749d642cd905e02a414982f90852494c33d82cd015210a4929944108aa2e9c5db83fb08861d0c5e086b505020f041479078859b02a4214845512be03b4054842924a609a441782b305260be433d83fb08860dac16882fb04ca21cc43b8875083a227445588b7059a0b2462589658172471a4afc0a90852494c14982f9105e19ec6558685015210a45fa808f12be1152166c0c90e9a0b324afc3fb08860db4644812d02d248041e0887509ae073233dc0a908522c6456c8b1b15761fec20e82b304d24f640fa8873113a20a49d7831d160a0dac33c8265263a408a17cd1eb07f64caa15ac08f187d0a4e054842924a6368c054842924a61e6ca4682930e8a20bca208df520860be405c8159019203b415982690de219ec19484430eea1e0415a887711560bd413f88b107510ad607693d92782087c69c8d4b02ce140415a93868cf703b4159826905a20bec4398877083a257c455880705ea1994a0b42f981da0acc1348959083a0b3c44d88a112da25941128633100d0a4e054842905f202e4929882f01920a4c62b8bd285270be4417948d015219ec2149253017251046fa943f01da0acc134879b05a20bec43b91fd108e19e41494c4b985a312c67642d1a7b24ef467b4293852650bca0382d0989705a414083c1285119eea208df520850fc608882c91156507217cd441015237d4a46879b0852494c8218c4b12b20acc97693f713ba02a433c94412086312c4ac82b304d203b49fd8111108625b4452822505f219ec3b0856907e118de07682690c6e5224421808f022125661348be51a9e256461f53f784d234e45e98c2d12b34f64076895885f72f94a13941305f5312e1348bad18f22fbc0768c4b12b3023c4ac524f85664bb28fed2ed234f203469c5043a7ee2c626fac42902964c6c99583fb06d21be48b94c578cf2408a4acd1fd02212086022815c8ecb4fd416740a9a0865054054425b8ad2208211acca9102232aa054c1f30152510419982351a1e323c62b87fb083e031415993b32806493c8d383f304b603940768959178d096e12d93b8846b1d9411a419980ee066211ad48d084207cc0549441046a31dc0758b1908360acc8d3831d28064ff463b82b3086e0f146fa8082a807106c432889b0406500c16451a788360dac1b68265025a469a11ad48d084207cc05487fb083e20bc06282b32766219443588a1059209941b5831d07f60ca40418437087a08d45e0541987ae023c0e9540b85660b228d3c967040508d60f987fb083e08d406282b32766219443588a1059209941b5831d1e12020a11ad44115a62fbc62a808f07820a048d3823518f1469e20f88651122469c1559403825a502a11ac437114a22cc34882348ecb1d9457c524f863a0ca4041843719b92956223932a8ecb1084a46925301525104134882f08360acc52a831d06521d94159841b03e61ff4041882910ca21cc9d9942c94ab031420d944106d60db4132896728311d966a7940317ce18dc43240a981520ddea20831a864f493c007926084b710fc3fe82b310ca21ac424886d114a020c42388a1119e0be417a825b02220b3c16487650ec6017c14c86e1006609bc43e919710b20c9c1bb8a551251516e40a8d0ea8b3143c8ec541d85320bd2a08c44723254ffe33a8534a7fb0ca467a52ed883a4bb493793aea7f74fdc047946ea7ef203458d53f39d2a154a054c26b01514f7639187c684d7111c98840a988421154054948d105e510422193f320860314135828128fa41e47b98e9525ae4c9c06f85690aa5410e5cc8f0f901a2e6a784c437087e33da77dc691233918de4b6863727b233da2e3c7bf0aee17e40b785c69b472f944eec80d17cd259e9fa82c885cf21cc43b882911560b9a417d441085f31dc4068c7886cf21bc4b340a98842494c0544325818a514215ac32928da516c1d5426b84d230fc5f78b3f18822e9ca0e93b284d310f421f8be68153) (ReplayFast.packedGroup 6 0x536616d846ca7c70b6c9f152318e2648c283cd06520f20a6477454d7858e3bd2a6ac8051e0d3ffe2128ffea9a752fc8d95401a80215629e3c0730521469e00d91a6a32319bc30b91908807109c20193c6a70f15ac90352ad86520f6c95651f980f247e22e4c7bb0b914cfe9c385528b8f1a0c2e346778cee4cfa62cc03318b1521e21c9486a9a3109492953a18cde4e82962c03d25894a7e20b929e8a8f0a842a352a3886e4a8a979c41525e5215622b8854a64301fc990547383ee0d7ca398f02a983176ca6054cf9e5612d47a154cd86d644441b454cb883608220bec14102f9532637b8482a98f16841b64ec7821e041c76350039e82040c801438f81da0e3aa62c64b0ca61552a61c68d0bd5530603f849aa97f006400780d8a7af1c9c3685387a70e126a9bac53127ad444e15382992225141e9ba847c85771b4415d8506a95b52ac79594ad1e8552f635a849aa97708cc18d484ba5ae212c14854b98042004c06e54b78a2a3de2a5ac62709f552ce27b845f08ee1b428e8c07923a152c632586530a9d05662148158a95f12f48a142cd83f20b32a55d4ab229612948b054ad89463cd2a55c4b1097a44f22c0c6f50ebd05f62c0817ca3a34c9c7e291d0a9530e5423d88270dee0dba959c6f125661d7aa53c7430d821eb2a52c6eb0dde0daa9bac05526e92da63de8b68a94710a40aa804f0421528650c80c5135d4c8e0638b20865714049ff93230a9d05f6195817ca93f197c330865d1715423e8479064a93b004400780faa8135024898549b90924d7aa4cd15922d212c479c46f38de611ea9ebc6f327ad4a4e2139292a7930fec1f98370a22f0cac1b851059fa2422c0808f729faf3f5c87991051ef12c2e3088b0aa20b03f477750f38202041475250d780ea432e02380a09faf3f5c7a8810b1d752ca606480c516512c2e2fe8b0aa187011ca004f0386b24f221dfcac3077e2b12073cf032196430c14d82a701cd432e78182a9053e039a861cefd0542430a781cf0321960a5c15180e6a197441414c8f1e9e07435c865829d1e0543260a7814124b93c068798f0105360a9c7864f019e020a8486450f3a1e63d0c14c9116a92f1bdc3d65375884e013c0299374a92b126c3608584a9231bbc42753e5885207dc8db93e50819522636086b50f59518612e82630d9e1af4a3052c1886e4b02585c60716154f5600c93d48a371d3420e851aa90f1a0c0b78226a8ff032c167546f87661152a36c6b90f8d51ae15982f6a8cb11b4981927b0a715176302945182d62fd49cc54178876505aa20c31f283950fe1218bbaa85349ec9128210a66b05aca3550278df21eba802d005266a334a802c7a72851220e01a88829fff19dc10b4ffda00a3ffc3f88ffca00b1fd48024c4b9896409c368543d9e461f9478f505ba266416c2e0912a833340b40cc43b5876a334aa11d423021a043c755543782123cfaa11cf9d02123c6a9e8c1db23fd4dce023809ca05b008400d80faa04f48e401280faa03b409c816829b20391e5e2d486f926e50cc63cb8330a4df10e49375265882e199c93253bb85020f0c9e892c096eb0a349e9807d03d120be0f981f5165d052633c814928450e161c2824d04862cba1c2cb7504722f1a19bc14b26364cac1fd882e843f07cc9dd8337041507360e68385043d50be223892ca85b0a6c79d53d9887e4f629fdc12f27f5351691d930324f623549128d44a8531e9466654279ee649ec832542381aa084a0bfd25d02fe00aa907c723241d50862ae8118a82f50c443a88b70f7a505aa0ec2b3082a20a2a0bc31f077250da403c419100d0d2e1dc834a98af1a440fb91b70cf2232c28091b118ad505697c93c09897008c00e80fa863b0fbc18e8c4b05e9250e4128942a80f0ee41c453358f52350a944c43725114b6620b812f25b243ba8e0c417040e470499a4fefa80e3fbc659540787960eec66e485d8c7a2172a01c9270f914ff601080daa7f704cc5c743b5876a33d29fbc04301b54fae2fa948686930d2446153e78f1e1f1a9edc1350f520d2a9dec7190da13fbe1df8cae867f0f2c2274337867e0cdc7f782c8a77710549dd495f915a230a186c95f10d103ae18680eaa7772194435808311420fbc19a82c8a773203466a53b78ae24faa9d6c6eb109d4cd609a9334840f105c3338135040d056e022815aa6af10e49db531d8d6a1eba05ec05501794b6643488ad068d49be0b7868307124b6411152018dd61eba8fec013003602721b3c66d083e0d9c9c951eb809a4342847d47f211d33c68f58cf119ed47ae3de87bf1a95474e7be87f11ef53fee7ce8f1b01fa3fea7d0cf0f287a03727cfcf9f0fe23e828d3c00f02b93c3e00c800f01b937f634284410445368e0218d209aa311046a844918ada1cd424884f69a8b19d429e864f0b6518de2148636856b0ad44eec04706d11d06210873f87b2115231bc14b105e4c6a304c6090c26183468d4609961a182457f40a995f20c5c0544411877a1042217c42108890e1626b887486ef11d48e942fba5b20e1215ac3690cf609e2074c80127b502a6a2080a901d20f6418d41459de63b9c14d8ee481d303a42108af881d303a457c40eb81661d02074c145288202a41ef82fb088e10bc075863d28ce464c07282b5019203a433c91a71a6d0ad614682b51d4a3dc4a32941328a23c3a075c21706ee))) (q (q (ReplayFast.packedGroup 6 0x18ba2acce7f12821562a95ce8301af1be406b4c17982e306aa87c4ed256254e260bcc17101e3062958c04709da371a956c4ed259d4a7695892ad2539477e02891dea9e339241548d7ca5631e0c6d0902725614ab681387b92a114a763c18da0a47f13b48c0c1e3014d36863ec87d11d19323614e923e81af200474b80d68ab314546d0453790120032195cc27101a309206bc5ad0f5900262ac849d06560e5400480d70f0614dc25584a51ca514de6ba849f1add00262ac849d06560e5400480d71ae2394425b87831cc10cae06b849d0c9614dc23694fb05ca1c543be875d23920caa29bc0d70a6a194c321878127c614f229ac6530c8614dc70e85348efb194c3218c8d08da14dc3be853c991b194c321875d0f0614ea06bc0d70ab20024a788d7b1cca12bc2558c8d1ce646046d3921782123812711ce8d07f2186c95687c91aa9035e2ac8009093a0fe494e80bd05ca035c71184b1098a398c2d0861b1cd64ab43e4952a9c474a741fc8d71095a35dc2d0861b1b024ab43e4953a81af00242ac929d08da12741ca80bd05ca035c90b85291c46543c6b884ad1aee1684a98550f896213147338d9b1cc616842d18e6b1ba237ec10081b9100a2aca94ed50f1ae2128c6b75217a42e35d42588e608ab34a74037864b0012194c2ac8550aa17282c1ca4559a53a01bc004877b0c96194c2ac529d808e253e24e80a0801312744a790d70011282e32986431ad6536429d494f94164ef44a78e570c96118412e86431006194c20586fb241e3a3c05e929d1cfa542c3ea8e8caa170d84958c7dd1c8d4a7650593bd129e395c37d849d04ba192c23086431006194c205920f05ca16847468d558fa23a3a505c94f093a131449dc20f05ca1f64325846104ba190c401865308161bec9078e850b4224663f28e9e841f200472a872f041e397a397c7e10fa638f48138e5c80134ef46bd872f129e35bc325846104ba190c401865308161bec9078d83093a0b949de8d7b00124ac46ba40099232253c6b794fb0c96118412e86431006194c20586fb241e360c46f8d69093a1bfc9de8d7b1aaa24ec8cb8731001221643de8a0a923309744a78d6f0df6237c6b4825929f61c7c6bf864b08c2190c40186530816483c6c186ff093a01549de8d7b2a1635d494e8d551afa24fc39e89190f1236042d487e11ad9542e24e82e5256312fc6bb85a10fa636026aad4fb0e3e35fc1ca850b08da0b0494e83071af9253e12e880110061184a8586d10e3e1bfc32586430ca6102c90788df256212d425e86d908ae127486b8d751ad2360c6bf85451aaa0bcc03282590f0235f439e8769128e253c99288250f120a1c6c0829f204e35b2a85d2b1096a12e425e8467093a1be43598d752a1639e402380750146079ca9ec7ed1c811ace37c86f50db2115c2a2953d00b201fc04080751aba35a46bb8d7d1b02355438385431afe1cf417986b32a66360a359c2590f120e0c359953f904a0a2aa9ec6b509361be486b8d771b021764a9dc7d31b054ac69de849d2562435c6bd53bd84ba1bbc9de52b1896e39cc2a290d39b7e040c7024ac3aa663a3c8138e8d0f121b8c22b807f110a176c47890d30dfe151471a8e891b7e096402f82f315860dd41458889264a1cf47438e1d01fa369a561c1df0c9610048c9819c8faf391c400864b0802101c6f481b526c638d41d3829d06f62b0c60895111d1e1f5c3dd8e8d181a1be495887acaa2320043919510a6c74c349b18952aa73538470255379c8e38f472693e91b994f5e01a905691bf200c400846127ad1e8646f87a10e9d531e17285a3298d4aee95d8096aa6b200439287c49f8301447e055339002083a9eec80127b954c63f28d80841f1c8c107552f9cba1fac72a53078db212f4983552d8fd6398aa95c7d31cd954a63f28e5c9d371f4c74d50279002409a977c83b23424bbc91851ed80ee47b289cc8011cda1f4c735902786c2409a874d13921d1549e04b81c51c09549640087c50f8e16dc1ba8f8b9f1648c29dec803100211849de5523809a0b6c9255521824207640cf551f9006194c205864b0c86397c7288461241d54769ca8df8aa371fb4741551990021eb2a8bc7ed1cf1545637d88012631058e02a8162aa27145490655078e3e53eca83550d8a8635fa803c4bd200d1f3e02f84611006200412e94fb0da21be4a89950d0f9e1764400864b0ca21f1c2f65513aa2620046f48e8f1cae3a340da87cf006a025c2ec883d1cfa472c97b55139002544c7478e570f9e12ec2ec8e7caa27200426284bd1cbe3954a88c5d90f9d543e25884bd1ca1323673e84b11aed321e64387bb1919542ea858e55096a39baa86c7ed1d3d542e25c84bf1ca50e1673d87e11c81095612a8384aa131fcc3ec8e4eaa0f150c72954f3a9e6390aa82c6f90f59540ea708df2aa031fdc73154ff9c7e01b471454fda72a37caa7dc8031002097422f86fb0da153e63f08e9aa9ef1fb474954f58fee1f7c72754f38fc23a12a78ce651cae12946bd54ef8db21b5c72e50cb80e6432aa76c4250421122624f850f0dbe1224000920ca9d70d7c93d43558e0e0d52a74c145054e0a8483154e782620c34a4054e58ce24a0aa71c24d0a5953868ff8954a9bf1a2c22391fea3c714048f154dd806a1b7c23851eb86c247aa965c29725954b46038804525a1536e1ba91971221) (ReplayFast.packedGroup 6 0xdf43dc86e3140230f43de8c0d0752489c2a746e38f72200c4008401080e1eec3df8a0d18220ea491394b086fb1be4401837d0cf70b743af437d9d0e2f7c00643438b0e1c148714001801614d433d80010a22375a13dc7350da1000633d827b0686002c29a80010a1e375a000ce9706fa1b8c2c380091046477c37a8e870002439a411ce9710a20df446c8e1d1046365a46cce490fda3a1a428ce931c3a36ba371c6d90dc63a321bece9700a24404428850f185e20141be467b84f63a5c0058e7911b219ec73948d984f6002c46c8342986720146174c2b85b64a0246cc5870e0a3a5c73c86e300121ccc000c9351266472c8d08000868709ec74b800b090a00241a18e7911b230ac27b8c0a98573a5c73c867ba20219ea605cc1f17ff1e94612497f801614d4242800912820b6c37784f7184a30743a68bea91b30d0c13d8051001614d446c8d9f05b6253613a92810296037a46cc343001614d413d88d91cea3a5c73c8515185e1e94614403b8076544a46cce971cf21bd48ef867b8fd239021a1c27b0686143c28888d90cf5239637789411b51236602888518dde250490f8da88cf714442878e970cf6214474b8e1d1c9253dc74348519b2e36bc411c7ed1b4d19ee74b800b090a00248ef835f0dea3a4caa2954309ed13e624294b086fb39344fe880310021004203825d0dde1b4438d8717075238ec74f837d18150d0e00585351bad09ee00585351baa19ec1a1827b185230bc81392148687002c6ea867b0a6a002432186510b6616b437c84f90686376233dc50f0a22376c70e8d8689f33074618861918562f7c3dd8dde86871c144a085971b0d09ee00585351baa0d0c40087ad001637541fc840706da09ec023804d1ab2042c6c3434387f2190c20386510dea1be433d8ddb1bba16cc2878c29185e1eac5ff400b80161fc41a143538fd623921a1c823001617d43c184850012192c32186511cae23642d58e8d0b12307c27c8353068621442f58de90b7630ca1a1ce471d1a0fe42038dd906da0d0c60048d9801617d406b48238f06236472b800b0bea121441184f90012190c32880d70b563a3496487ef0b121f5465c8e471d1e0d7c72a48d99046002c2fa84851002192c32887eb0fbe035c6c08e9f0542253471d4823801617d406b800b0bea1e0c32186510b56208c72b8e8d06a61fbc723485180e207549b943538b121b8c2fa84850012192c32895431bb20e4c46c885112fe17ac6f485bb06a61e9c69f497f808e2492411c00b0bea194432185ab008e002438294ef104639744bf883f1bda249441188e5001525fe00488e123960e4c6ee954311cb1fdc72648238fd6002a29ec3750b6e4e22005c00b0fca14f240bc817182d1b4e004864b0802543a005d29d0f063a3c73e8e570a7a1b4c00488010c96100441186b50dea1f143e38e870b6e17741ba8de9001635ec27695388017002c3bd8e888017391c0da803500d61b8c22c80090e161cf424588e111ca239c8e5928708e205d4005879f1235208e94e87831d1e1b4c73e8e570a7a200c400882300a209e44bf872524720c54148497f9c8e002471a897f247e35ea4bfc06d006a0a74a92871d1d1224bc6df897f1076549a4bfd1972342029448892311bd20dd42db81d923d9208e7238e570f36200c40083f90c86101c328825d06da16cc6ec827b0686163c00b804718021b446bd8725053a38d229ec6d3253a1e0c00488010802101c4118e571cfa391c7468e8f0df23a5c6ec87ad007e161c3c08e870dbe11c446991a10a7a25fc71a829d246235ec2db950292ff1be440087ad0012200c12e87252a6a3574368861b0c3206fc4bf453d90461e0c74686f90f023a1c72b86530c8625046d3853d0a2a375e618880d185d208e36988230db21fcc71e48238012192c2008dd7126a24cc49b91cb23424a64a9588231cba37946c084ed256253847064de58e0a38ba411d1a10da64a74004825d0df23a5c4118de51cbe38f46e78e4f09da35bc018c061006253fe0df80969c9f4684401880113f21b4439288af1c55379637c800910021eb42c3800188e200048d245598ca6192c32186510f0215626ebd52b0e0a1b4c0048dd70e66208e74b86f90e0a1b4c94e80091002432c7278e3d1b9a00fc3d6858708e2234c8d094ff104654d46f285b700d6122aa7fc705090a0024200840729fe38a424582a10b6e35b4a81c7c925620e9a865c0090c961004154829f1aba35a427692b12a05357674b86f90012200c400825d2196360c6ac88230e4a1eb4a9a8d5d0da2186430d81ab12fd432e27690ca9baf1fcc72646d3a53a1e0c0048dd7204e1b4c7468e9f0e0a53bc9228e3b2a9224cc9568732aa93491471d806d0e0a465c8d0848b0b6e1f241ba8911255b0a849568d808da74a743c186d30fca3a3a922c8010e4a0e7c3e346d39bae00243c186d30fca395672b8dd920a6234c8d08e550e4a22bc71a4e5590021f143e385b7073e48c471a46d38f06002440091df06be079491286d30d6a1bd41f187c5073e16dc72a87e51cae35ec7438e35006a48c447091cb05b6483428a8da69cab13b40534dd7a53a121400488010c96194472a8e85204e3a0caa48dd723be1ad43e292450f8d552624288010ca2192c4a68e332a8f4adc8295545984a307c3d58bfcaa87011c1af81e12a8347f40b0553b83be)) (q (ReplayFast.packedGroup 6 0x25043fb85808a6f1d24397870108121cf436a80090f2e24d449991cb232e251481387c10a6e35bc6c0803b20a6354c3cf8d588f83473474a4537a04e472c20486d5001214dc3ff8e2b1c7600ec8298d951b961e7e16d94ea8a6f1024380873d0a6e0964150805f10b20dd48e584090daa00243a9902727ba397c74f845729ba1e7c9924797a04e102400487530fca360474f8b27248a38ea3a9d0270e5636823a4c72f08121b5400080091ca235c43a48753239624d45938e2d248a44e23a9c0090076366c16d91eb24f639ac1af90531ba11d2601a87010daa002471f82a921b224d449b91cb253200ec9bf8d9b0a16548c6dd805b1bf60714803472f80020e1435984ed1cc61cbc3fb8e3e8e5f000482487eb1cd51ace02387610ca6192ca0045819aee135435945378a8a36d226cc8df1b95102600084090f02399a204d3bd08121e0474344098a8600243c08e910812136426a8c270a6e154674987d32a66003229bc78108c2200c329840b0c96190c12e86f9241e14da26cce7f0fd6035c74944098f020e146be80091006200412e94f1054238dc393930d0f2e0e7c749800d081213543ea8e7e88131c9c445864b08025384703438589b2435a1bece590dea1cbca8f400b800239849de8e730016000473093bd1ce6118440186530816192c321825d0df2483c81383848687200c2c0400b9cf21f4c3f58e7b2a6639ba000c00b0a6a10240008d9f090a194c32585508003002c29a800106fa10243e08e73090a214473c84f9068639d4382845900121d24912835f2a791d2636c803b23ba145473c86430ca237542d9858f18ca29bc69787490f3a246a1a1c2c106fa002c20487c11ce61b640048e75068639dc39e82db1b3e14543a9803a86871024005834305b6367a1a1c40900161f047398001090a194c32586e31c620a8414f8d751c820d0c6de80ff1bfd214636c80090ca6192c37c84f9128239d46cf85150076235c49f88d905820c1c73b86e31c620a8414f885091b31be413c9361008e39041548d7490a335d48248e408f83002c2428779296113ce4028a8a881313cc3bc87c109e600040058535090a194c32586e310a2236420495231b2a0a8414f8d530686365a204c409080236d46c2829f05b636dc93d947301bd236624286530c96374a428c4850ca6192c6d38551809a0b6c92585508f8313cc1be800b090a0024329864b0f821b8c4288e871c6a1b7c95b803a90a3192c3298485001613cc371837d02023bfc46991a10012200438792310b6e2144950950890a3000438782a1001612148138851068654c2428c7e51b891f0600587478a6a13e2387ce350fca1fcc71d90271c5119ee541880d14f916b616d8c2b04ea468c06f437d86fa13ce242800b29610df61be87791cad0df60058e5300020df46dc872f1cbe04046cc89410df239743f68e3d09e649146b782a11c5513e640186f50cf513ce824952886fb0004005848509e638f414f837c89e71cac000800b090a0d0c6b782a106fb38ac4b094b08687011c037891d0142079c279428980ce4692000c0010686366470e8e590512373c028800b0a6a0b6c4a6897e868700041448dcf1d2e3974028800b1ca614d490f8e590a2630ca144c00107f2190c09682891cb238746cc821906fa20341a18b4086fb2d0c1a1c2011bf10a2600580011ca614d40048289184a30743a6851317d60b6c6cc428980020d0c72b87050012002c24284f706fa1ad437c84f91cbe0a24a928e2a8513397472b812d05121fb4a9b44f980020d0c72b86d50e0a00240058733126614d424286530c9616b427c8e2b0dc725842a8437d8686000472b837d0e5e397a2d6d1a1232e116412c891124621f043e1892918861d1c618437d80020d0c72b86d50016394c401880104ba0df436887250e3a38ac9b38e5a86fb002c0008e530a6a27f428989411b310d0e004825d0dde0caa13dc7152961000600585350012200c400825d06860df437780010a1e30744fe827a80030df437783430dbe000401f812d0016002412e86e32a32161c2d68471204e234c46e8e41234221044288d75008e13c46e3884f1bce1c3c73d485180c253fa371c12d1006200432186510b6639e4605858f13fe09ea1bec343000200fc096800b0a6a0024321865106fa1be42d986e30e0a208c9f48e789047415c8df93768dc739cc746850f0b1e30a21bec3430dbe000401f800b0012200437187050e66438c49a85870b1e472c82b837c8dc70d0c36f8001007e002c29a84850012200412e8e730a1e30744fe920d09ee235c023893f04f20b0418393ab1d110d0e000800b0012200412e83431cea1bd41958e730e0a438c2c3858f06fb1eb473c432b9006200419587350da2281c4068a0c86870d0c06b8001025a0d0c2d6800b090a00241be872b09e6307c2c5858f1d050df6000812d068616b40058535090a002441188510b1e307c4ff84f311b223921a1c001001614d4004834306fa1b8c41188510b1e307c4ff88d911ca3a1a46cc8031002097470e86f504f6369a411c5111852163c74984f90ee23a32371c7050b2e00041a1837d0e0a00249f4885086fb2004a824343800204b400585350012190c32885b30686097432588010ca6200c00484850df20df430c89f90da21db42a7437da04e1be424288030ca620043258401080e) (q (ReplayFast.packedGroup 6 0xa8440b40d78002002c267855b2961002e2ad950b0003002c2ad800101ae3a5404084f281af083c00093bd01ae002c2ad8535020a042c6df95231b4d083e19580d70016156c29a837d1c560a8410785131b32548c0828db8841f00049de80d7010a002c2ad85350012307427e85f5041d0df600480d70656002c9eb91cb126a2c9c00093bd0e1d0d0e040896886570d0c005832b1cb214446d480d70ab614d408295231b810cae005855b0a6a0cac27c8e58865700049de800b0ab614d41bf80d7006a021400093bd0016156c19584fd0a6a482c469919706fa30c41a1837d0002035c1c18e370e0e017c42c83750f7a544400643838002097446f86f90aa10df600080d70016156c29a82a909f239248138550865700049de80d70016156c29a80090ca6307427c8e87054238dc74a8727010225a4181933e8003002c2ad853500020cac27c8e6686570004728832b1cca1b64005855b01ae021427b84570a6a0024329864b0a1e4f5c68b8a61183a234c15482a11c7e38b481386e31cd639a439e870122e50cae06b80011ca200d4005855b0a6a002412e86ef0656399c36f850f241a235c49f838305820c1c1be8e6887070004728800b0656399c28780d7006a002436f920d11a6465c37784571006200412e921d177a005c36887170e3614dc7368e2d1cd632341b08e3e81af002c2ad85350002097406b86ef277a39441958e670a1e52c41bec80310021c5433d86d0865700049de8e510dde002c2ad85350012200c400825d1c3a1dc46cd8e690a2219ec36887170e6a4d9473640d78016000406b8d710656366c0868dfa8657011c005855b0a6a190c2d640d78016156c29a832b070a035c27c8d7c8687002c2ad874681af000412e837d07061184005855b0a6a200412e80d708121fac3ef8e931d3e0d0c39187568813118440186530816192c321825d1cfe3a0c37a87d3241e3a121c1c0470016156c29a80090c96100420384dd017e10242ac8dc729c24c342888de319c237cc1c18e148ab3011c004864b080213746e394e11c0e38746c743858656002c2ad853506ff13e4743432b88c2002c2ad85350012200c40086430ca20974195837f070a395c744850f0e3e1b4437c8e8d0ab239f42d585891cfa156c32586431c0a1a8c34b8d2c8ab3192c20084dd0a9a4e5470243858012192c20083851cb6156426e854d2a39156612e88011006118438f86d10df254ba1c2c00b00ea156c1c28e9509e725a418194c4881301d426e80bf0146371c0f383aa874b079c0514385870a002c2ad85351c12041c0868dc32a4636aa1c2c00b0a1e11842ad85350012200c400864b0802097438f86d10df20e141d284dd0a9a53f21d2ce3b0c8619442d58e330b122014697438584ba200440184610e3e1b4437c800b0ab614d4004864b0c8619441c2829f183a30bc26e85ab0d4230a461687a50c0e3a0a1c2c25d1002200c230871f0da21be403a80470012192c200838509ba1534051939503ce37da1c2c7f10fca3a0a1bfc32b08c2200c400825d1af635fc38f86d10df236043e987eb1b0654cc6bb432b8016156c3b087450f09002e000800b06fe0cac1d28e65070a35ea1d2d3bd1ae213bc3bb86b31cd10cae1bf800b0812000400488031002190c328825d074a394473284570dbe1bbc1959101204e37442d98e6b20a6163c469853709e61b4229bc6ff0e2a1c5c38d8e691cda38b439e878904b224a2195c0011c7e1bbc004825d06561bbc000829d1c5a191c4a08dbb01fa366a1d2c37f277a0e9429b8e47053a38d49de8e950606434a29bc00b277a0dfc72b90271d1a14dc3f38e7c8a6f4ef4004864b080213545619538874b0dfc9de8e57001610241d290271d1a14dca998d548a6f3a3472b86430ca239f42d58589100a30da1d2c0350dbe4ef40048e47074a38d402f85371cfa4d6c8f0883d1d1a472c37c8e9700760e4c4a08f668a6f4ef40048401080e13543eb8c270bb6023461093211d1e1f0c60443a5a77a391c004825d1d2a1c9c46f83030df236fc746805b23c239f426a88850fad0dfe00083a506fe3944a838e5a86ff0e94005837f000215642c08d711c7e14dca8045598ab216061c2950c8ab3409c0008d711cd654b429bc0090c96100495884ed29c237ea1bfc00106fe14dc81387e51cd514de00087f31c7d0dfe1d2800b081200241bf90270a863a6429b8e3905422c9c3f589351d02472c26a8bff29b914de986839f1d351366150805f06a90dfe1d2800b0a6e150c26a872b001210042038e4b055213644429363074e37ac71c8c0906fe1f3a29bc3a50016150c74087f71c95136639194f8874b002c29b87490e5e1c0420480090b021e5c8e587e5074a17d426a879f05523094613893b006a4dfc3a68beb0632204460943a588121b54000800904ba1f841548733126624dc8cb9299074a397437c88df2a3e323471543a58daa002401a803b26fe0e9474186f90ab10e96004803526fe142c15481cb074a4d6c803805b09b236bca918dc489b3097437c8e9709b11f8671e8e431c9a0e9474b8dcc8f3f102436a80090c96100471e803500764dfc6cb850b2a464e546fb47978e021cf436a8009126a251c3998b2705521f04714458188121b540048d6d0b0224d439987ed0fc21fdc6c090cb1aed16066b784090daa00248e5803b1aa6) (ReplayFast.packedGroup 6 0x17c15180330ea621643ab83c5012d1d5e36d885310791d4e02f86db054600cc444888d23b64a6413783d1012d1d46171924a826f014409b45d38ba645e23a3c1df09c246643a885250a3a1742397c5a303b23f9229dd2e30a7611f2394c5a323dd1c9603591e48e1f012423e46d39f8a0eac14646cd8066017404b46c9800237ba361c12103aa011441646bb80e60d322c0c3031b390d5600082a1054e386a032c2f300ca0d5229fc8010dee4c6227cd2c9255232fa1f9c12523620fcc8c24205826208121e5c3cb208a3ba40d490108797356c76781a71dbd0e161c28ac507962b021c2c3d107aa2fea1c1c385070508ee55b8ac504762aa2231c90111ed117e31492dc88130a8c4414407a10a42fc1798fde87d70fac34d42cf88365202070c441273100a6093840c802f005c38784f8804b12a42618f26802f15bc00b8462803f112c8ff40178e1e13e4953870f09f2539438784f9080e1dec07089b30ef20c6450d80c5002e19bc29f401793fa009400b80db14fa4b7435d86cd003e18a43d6840914ca1cc47de401f93fa009400b80db1366007c4c28581005202740478ea281c3101c18c86d30d86101c35d801f002e117c01280e10ef20c5c4b48279018e0b3c397850f0ea61ca2167c0170d7609e4364875f004a038422f8faf0e8e0b3a369c9c3101a26f2361c6590a7f1c3c94184f8880f1c3c27c92dd0d86005c36680250e4a292c4d580db018e297c29f897b0da6101c2ae8a470c461874527802914a61f1409887bb1ed514fe52f92dd0d861b3422f861f0c4a18a452987c50a7e1eec7d547539f523e4c14d8f888e8f1d1c3a9829b21c214447c64753a29e1d262888fba8e8f44342888f96859f005c01280e113fa27b44cd8a0713d2032c15982cf0fca3eea397c0170d7609e4001845f0e521cbc1638a1b0a2a442c14d91448e5f3e5414d8fac8e5327f4503874d13d11c9640a881b1549101e96e8f790d3e1a746c584068a7f14fc523471f900a3b6a387c81310322a9237fc5110a1e3dfa369c24712f51ace84c94b721591a8ea9f88e8844b20d4112469789623ca233dd481026248d2329c29900051946438869a8be30f04133831f25b116f64b6838e8b77199c3d491aa8b2b081c96985948b731eac83a45b3879e41922d7c95f068d0db6210836c8b5b0f0c14091088b57143c006436d86520f641b6458194ea04c44c2436b86e207941b545598ad61aa22a8c44721ed14fe5258469149d14dea5584af098a12ec89f4535894212b479644f99532203454f44f389723cda231c68908c51336344865688e712f4a384467a8f6031c939446190d224042c9440b8a26427a204c7a514e9101e6c791ae8737163c2394397872e0e6a1c2c133025e2cf21c1cc01166e04c4560411f80e6047a1bec05d06f90dfe8cb91a120a221621bec033036a0a8c04b4353884a054213dd2a52805083e11d8249156d00ee36f803a82b3056482385bd215105662dd85b92099035e06b90130b12405a06bc58d0b16428205ec66f0d45002e24f92b728b1002602084708003035c00580091cde0004a7d80bd041e39041b08e790fd61f540ac420f8fc61fdc0acce7b0e2e39ca004c001017a1bec0ac8361041e00241ca80070efa0d4a004c00102b2083c05e83611d2e53ec00484e509c6133413d87f5041d09ee6e68e471ada38fca7a87251c5214fc150827a86a71fd43f88e46841f056400080bd01ae0d8472194fb0fba1fcc74287171cf9056600080d702b21bec8ef86430ca216bc02a91e682b300040ac80550df6479a0acc0d70002083c271837d0002083c27180d706a6035c0ac43538fda0d4c741415982b23a32107c001017a0fe4203836d02a6035c3c1820f06fa029c06b80092a620aa456381cb2a350df610787e51c99083e7468e4702b31fbc73e40d7800202f41fc840701ae056427094c682b3083c0058e7301ae002c72095172a2a000206bc00102b253ec06b8725017a0d8448c875302b30004a7d80d70e36056206bc001017a0d8406b820f02b20df427085f529f6119c1bf893b0e510dfe00080bd06c2035c10781590ef60df60059218841f000427387832a15056600094d9001639cc6d386d3242e35ea06bc001017a0d8400594fb08da1c5ca6c80d71ce61384369839505ca35ec711857302b1035e00094fb0e2e1c8c06b870f0002138405e836100120df4406820f184d0df600084e1017a0d840048c25041f1f9495640d78002536400580bd08da542c50584e920c235d4a5a862302b1002e000855b06fe002c274950a80170004a7d800b0e46156c1c1400b8016035ca7a800b29e6035e06b837f00021bec321865120920df206bc55b00021bec1bf85f12962083c000400b86fe000400584eb01ae35ac743437f81ae0004a6c8d6b1afa042c6d4427b9076536c97740d78ab60004a7d80d7277a09ea06bc0d70ab61d14329864b06fe1b8c3c2437f8ab6000406b94fb06fe0e0e38e94b086ff000406b94fb0df6117c400825d27561ca206bc0010ab6282c830950b01ae1bec22f88030ca6102c325864304ba483c26784d31aee0dfca7a8d7a81af1d142ad800129f6021406b950b0e6a13ec38f878486ff000437d80550c8619446b9437da3be16ba195c64b0c861a9a06bc00101ae083e37d845f100209749d5415982b20c640b28df31c0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x69e3d389b8834306840de81c703923b3a0d0c1a11e3a06ec76a41a1834206e48154027804e069c0d781b92019069e0138ed5034e3b82013c1bd038e06cc764401d84be0074013826303360be40cf4145a9d20514840829920dd05de3e1897a81af267406489ae8113035c12f8015003a0974011808913ce05dc1d9820d01b23dbc7b882990f8a3a944e383110139083606b808902ee0ecc4f3801504c20074011842d0f8a0c6c4e38449062225d404e808f07ce35843ea417793ce097c00a801d04ba008c14580d901ba19e40bb908f20f21e0c15e4177802a008c06c80dd13ce097c00e825d289e0abc48f8a1521e20f1c508408981ae098413181770112363c6c583a713e6110c206842104190e9e0bb8654811305dc04480150046036432982af88864bc20bbc08901ae097c00a826304ba008c14580d901ba07dc33c81770886109464b83a7236e167ca278df682ef005401180d901ba19e412f801d04c6097418d844924b20ea41579065289e05dc050906f0ae20af6872877f25d50abe00a802301b2097c00e825d04ce0abca278297123e07743fa907e855f097c00a8261003a09740118df7211e41e43ea8783123e077484586a9211a1a5451a428b84be09747b78f71052e3dca044c0d704be005400e825d01123dbc7b8828b05360a647be8ea5055e43943c1877f1eee3dd47bc800b1efd0a2e502828b07b21932145c0d7011208364f78a050d7a1b3c3d787a71f01022600a802301b210b432980150046036415e8429041a037428583db0d7a0074367825d06ea1dc480780891dca247c05081e720da1ebc83a93cb0b1a2a1c3d38a328113097412f90630d7a1b3c04482a120de1dfc3bc87af20e241cc83a86dd100a1c3439e828b12861d3a3b8c0150046036421682bd0852099c515881b146d0af600a802301b210b406e867903ee1b1435e825f003a1b3c131825d230a1dc418d8449057a37bc6f982991ac2078448f4771885a194a32aca0910222812216c1f70d7a097c00a8261003a1b3c131825d08590f6e06b86bd04be0054130801d0d9e098c12e802305d60f6c06c81f7231a10b6221842507ba0f64206809d1bde37cc6b087af053238344f787a714090f6e6c78d8b13d20c6a06bc0d7085a03244cd83db084a194e502864d903627ca2dccfcd058e3f72216c0d713cd0f6e05c899b271a27ea07dc7a51465035e05c86bd04be005400e86cf04ba035ca2789b3013a4c6c4a487b50ee203ec0648a3114e229e413385b881f71af436787b503ee284450e8a21078e1eac50a8e0d088610948db40d781f6097c12e80d720ca423c163877f2121035e06280c90172097c12e897f07b60f7418d844901ae269c085842d0f061e04a7490b7058e41ba216c25f04ba194c83e40d7802a098400e826304ba02840f081e701ae15c480f842d1346099c3268def08191936326865481af1af400a86cf04ba26bc518894904ce1ed4538848301ae41b2216d01f085925fe0648015003a02744bf83e70886114c4c0808f1ac2357c8db4981817226148e38980934f097c12e81451dca1dfca6b497f818a02e41ec89ab12fe269a07dc015003a26f44e380fb062202744ba808f1ac2357c4f48a1513560f9a4f4c4431387114c8db431184be09841ed83dd14220c6c50a8449086a103c22788cd12da1dbc18880e51aa2288a07dc0b90d7a097c00a801d0d9e097483c80fb013a4c6c4a48a110f6a287451087ab212526f612f8015003a098c12e87c520f24e5c04e47c588964d4c362825f0d9e098c4de81810f8a0ec24dec1f9002a007404e8975011e35848db8453297526ce4d9899d018e28643b8c015003a097412f944f014202e44de8015003a097412f944f014202e414b82a50ee242024d9c0c9018a26bc00a801d04ba097ca2780a1017226cc4ded063053e41bc3b8c2af21ca13bc3b885389367005400e825d04be513c05080b9052e0a94163908121060abc87284ef0ee31dc47f340fb8172097c00a801d04ba008c8479079055e4394050908709de441484580fb0a220c247f394a0935726ac12f8015003a097404e81451dca1dfc40d8ef5058e28824bfc429241225fc05449ab8172097c12e8085011e513c83c83db130a25d42148217019219e44c0499b93ce03144cc498592de03144ba497f903e206452b497b863e501a4afc0c9018e2d424a6c5351e4d036e00c800f01b524ee346848f26d50c36186947680531c2401449198ff6199446248e58ec2154a46fc55b103923662128673241223648c24151a326519c0a848d9a9be214c57e488b818a1d949a84885891e530a441c23f27b1088e5fa82228b2b199c09a859490e30e749e9409b80660a6402f8e7110b1026604d8099005505de14f817690a702b40258016874700f439990e3126a04cc1d140098dce162c004485183521b3240bd0b11fbe041477c47ff9d8e400a104c111230e08223f1c53911aa000a3f0c23928f51f7e3908305072e0a3a00bc01721d90d4e00b83528577005c15d47d7802e43223eac01727c91f4e00b93f082ff005c0bf4399802e0e623e7c01728f11e7e00b93aa82f3005c0bc4293802e0a4a3cbc01724b903be00b80ee857b005c15e4151802e05423c4c01726b1050e00b81428efb005c9ae4777802e4902368c0170da100ae00b802a8eaf12dca2c47538e0e) (ReplayFast.packedGroup 6 0xdc85d82a72032221c03c808100fa3f7c854904d0962041442890b1107a13848ed92c309b1022e02484e903ce2f2a033c007210a221c80c894f2182484c77c808b00ce214407e904d1fbe510c2c0408b806e42ec80c813d0986215c85891db011504f624e84b1215223c4986895325724132003c037217640642d49077053604f42cd8ef9000e013c7c1869921824b1443e810b01fa42c47ef90c709111a66003804f1f0616a483b803721760a6c09e859b1df2221c80c8e111c2a019c085885121621d1c8264067806e42ec36d8698800f16a483b813d0b363be444380671f06001c86086f70b424c2c27089ef821642c2003c05f006e42ec14d9019110e4b1443e810b21621384003844e80cf16a483b80372176166c77c8067006e42ec44386f70b42120c29490b113db08c44f4c1051fbd166e44384e9259d04f62d49077110e02c44d38ef88163127401b90bb053609fc02f84b1098642a48588007009e150c7c1808b10fa465c4f482868117221c80c92c504da43049b8800c800f221c7088e1526fa003404582c1058e3e0c00385290d6a41ac78780b10b3604f424d408b806e42ec14d9019007a09fc045887d232e0a1c2a189e98a8a101a4d3c49d259d16a602a85a92182253e01b87e521750d0e3838701210a0d0c85f48bfa47a00c2443d0b5006e1fc485d470b915e421229ec7eb218102ae3f9909480cf1f9486040378a7a00dc3c18e03236a447a01bc53d1fbe40647088e15216a253c77c8557009213ac3bc90a9217e1164033870b117e47249b48f83210a028401b80ab04b201c48268159023a221a45fce151c22155c45f494f8a7a22263c18085102d175e7ef93e301fa3e0a29ec5d700de01e477c90850a7a1f0483b45d78bae41dc1628ef90f834f8c7c1810b0a8d17a602a84d112a2152c44082e48baf175c32390848baf08a42a3c783216114f61628ef9053200cc376800f00ee01ec82690a926f642d427385cf25864c2c80c90c10b0e06a408e813a8a5f1dfc006444fa18e42a2114c23121760b1477c829900661bb470a844f0a5e134427390a9216a4dec826853d2032014c09085470b6e3e2c8fb8375034a4754114868f021617a47c18579256a120c62b815c8a8f08c485d82c51df20a64019852f09a242a427390b526f64134227853d2032048402f8e111c2a151c41d810b012e3e0c0d289a7256a495c0cf844b236d151e11890bb058a3be429784d12152113c863453d846242ec1628ef9053242d402f90e88a5f08c485d82c51df20a64227803300be1bb47088e1513ea042c7c1804f015a45ec985847f0056148c2be86570d1a254485490c7107621f404b89a7216a173c2d0901909b34b14860444f8dda12ac26090a908de42d2162c06f21c908c629e8f83009e08c477c806f129e01bc027829b0e0e1b6c3998933218e4de485442318a7a3e0c05685d7001a013c14d87070db603947078e111c2a384c02f803309861d4c59384d9212a24d4499893705d6476c8cb9299011609bc42c809705820b14161831f086e492c46188290a8e148c29788b7119e4d9c4bd844f2152059c0db816d00f608c485a8451099e04f467d453d8a7a042c77c453d80de012429e8bbf09d2247485a829b0ab61fdc84a81db0bde0564354869518711e8690987678fda430229ec04900de4de2244c54521510d96389806d0d86222447088590a7a48c21abc4890ece43049b0923b06ca0d5c84a82b50f3b0aa477c47678e021b6422b879d123609643e0908489133a5c91290c106be1fb484a40058a1e1cf438084b50db2115c3b3848920ae476423588e1000a00fc83b87a12032261674b90c08ecf1cf446988d7128a24fc3b3880d0e9d243682790bf212a0a9483b804726de00344f484e909da428c858850f0fda430474b90d106ca0d5c80c82b5007e0b0482b890d130927a63fb90b4937b01cc02387b493671fc485a49af8c8e205a4d5c10b08123e0c4299018934f07040db901910a641324d2c57b23c5266e31185750d4118ae1ee87c88997195c09e869d0c55090601a84bb099508ee009800f033d083e11d8241163e083c5d14241846e090459c45c98d021722106c6750419030600080c0840b199c1024137800204da2ddc1350b750e6e01f839a8a6b12bc29a49858daa0c1a239c4b508e51c864b08720822b19fc08a49818002473a130c66f04c1167e022859e84930924a4146bb89e21aea4bfc1d71f810a26254828892eb104ca7149498dd6497a4a1c0011fd522160008d6490970004712421f8836087a173c43705cd0e0621b838087db10dc9dd431d87da0c72079c43701e520469ea8fa08a0f1bcc28347218e42212a15dc79f05751f5620e93ae8f8b10dc9fc4115848a04523dac00123851e660008f028527041c879426384c60a4a197c32f0f311dc62bc861911091b764068a268cab3e743c18f9e8ca726940628a128c1b105c29640d78c1a035a326c4511fa117b60ed81e70bd90da61ef836885d31e04174460d818a031c50c458da82a4eca1b4c26304ba0da2216c81510362a821edc29b1ad10da61b4815328c10f1e30e86a88753059c2e243a78c1a539a188c0c504050be64068a94857b19fc122838e855f1e9c4e542618c464e1a106c571279d07264068a9a838f28844068a228367203450240fb8f4e03ea0d7c4b502e1)) (q (ReplayFast.packedGroup 6 0x1c5779084800f001c01b90bb0b9e42d40178ef909d600cc854827f00da1c4c968904d02b20b143bc8407014e0784246909511d20deca9f4037805e3be4003859f005e3be402a84e50066021c01b898b210900de019802f1df2015427490b502b2413403388e9104a00dc83b849d2152001c14d90dd1f161fac84a8375218207841b183e2810f00dc83b8033215200bc77c805509ca42c436d800700a601bc1189085013a167c82781e1209a42fc486872480cf00bc77c805509d242d424e803321521c14003883f0b3e413201bc007130a01540178ef909d20302019c02f1df2384470a855709a6015485d402f9c22385401b90bb006641dc04d904d005e42a403f85e8805f001c01b90bb006641dc88090951c22014c04d904d1302421414e81210b9e42d40e5825d1c2a12bc0338fdf00ee214c00b8f83016a00bc04391f7107616dc8cb891106ea068c115870305ca138c4f7409b800e00dc85d85cf216a00cc83b9101212a384404d90a911b6421409b80790bad026e00380372176173c0199077220242d484a84d122221fbc8604033800e00dc85d86ed00a6384470a80332152134498585a70b3215247ef8067806e42ec0828546806700dc85d808500660a6484280398c8e1e0c40b4033800e00dc85d85cf216a12bc0308485006600e48268159036e4aea01cc039210a001c01b90bb0b9e42d40428861212a019c860911109c626ba01cc007006e42ec2e790b5095e02c401986ed00a6384470a937b0e26413407190b12392138c94d851d1f064c2c00687030dc209b4163803910fa026c0d2919706ea03f48338fdf05d608ac0cc40e38066001c01b90bb0b9e038c85a40b18066001c01b90bb0b9e42d437680530a9611fc85484e3216202c4842829901c74dec82681051fbe01dc11440b1806e42ec045c6471111019e372803318b20d041519154806f001c02a80371226430403384e10181019e05890b0806f00dc84280850116019c03c8816816300dc84281051fbe01e4033408b80aa127400384e10a52149c85a8f83001a022c83b82a7007206940db80b12099022e292852900aa138423b8475006e4214042800700a6019c8ef801b00fa07bc4a5815c806f015407184770116001c01b91df20ed00de01b9299126e0a843838055093a147a071c055000e244c86087eb216a168c2709061216227b483b403780be0a8402a849d010a001c01b90770066025c0d2811f09c242d40db904d024a02c6090805308ea14a4292894b01c500de0458037000d022e02a849d000e42543a990770162022c7c182db268a1d9a058c0071076465c86e87ed209a43040908913268a462c0b1408b805e1274085935b2162138485a4067800e014c708806705520a9c84a87b520ed019e0338969217d019e04590a90e0a021402a849d0e56001c0298e11016242d427d87f7212a1ed483b813d1f06019c82681b7107e486c366406784be001c0298121262a0e7414680ef00cd04f605890b5000e14a4092c9130a7902c60308055000e168c27090b123ca042c36a8f8326ea0032045c055099e26ca02ac007222243043f680072222430402a907705ca168c0604055a12a001c7088e1501163be4058908500aa131425884c3216a42a485885a32836254c2e685450a861484413405580aa001c88890c1024a168c6054125800e444406090c08163001c88890c10162079406040b1800e444486080b101831fac85a40b18162022c77c800700a6384470a85a3104e4c2c35a80c10962130c85490b1056e126a060c00700a6168c971800d104e022c77c805f0e0e01547088e15158e047c06085290a3a14940928f83099609b4854887d06fe0484826411fa16208c440b40b181163be402a8007003602c4854807b00fe413408f90b50182205a08fc4c5036e2b1a060c0530b461ca4413815d06b614a429282168163006c02f870700660154003911121821b5c2588ac713da42c40588fdf00ee41340db837f216a21f48bf8728816324bc3bd90be8117001c0f080a680ab001c0589095006e41dc153829b1df2047c84240378df6477a003c0372176001c84a808b00aa02c6154829f1df242140248d2080ab001c84a803721761d9c04580552152001c84a8887006e42ec80c92130b423be417284b1006221fc83b408b80aa42a40039095110e00dc85d9019093a13a477c82a900c222fa02ac007212a221c01b90bb099e015483b82e50b421d9a02ac887000e425401b90bb00aa1e8477c405580aa001c84a80372176022c84280b10ea5022e0039095203206fc01b90bb113221f43588887099e3d344a9904d0b6e017408e817506ea4c3202ac007212a221c01b90bb2032384438287070e0242a484290bf099e03047a68953209e0c1483b904d0b6e3be42f3889900ba06a408e83752701001e01b90bb000e00f638283432151001e4438e11000e42140458ef9007a41dc02a86fb0f6a250403c8f8300cf03f47ef403d910e001c842808b1df200dc85d86db054e019c7c1848912d242fc09e803d099e138485490b100c2479209ec0372176221c0458ef9054e406409e84c310ae42c48ed8529258a4664860403d800e4214443808b1df212244b490bf006e42ec15380671f061794006873d0db6406401e825713ee147c49a91db264a4b14137878721820ccc37b87b28913) (ReplayFast.packedGroup 6 0x42ec84a890d0f39006600490bb000e428c7088e150032003c03c807301023f7c77c90a9055242548c1803905b60b4c7c187df00ce00ea01cd18304ea09e41a886b50d6e0bf414782bf072d004637a82dd243e09dc008800f06b20d441ae82fd0d7e0afc1cb828c805f001c851800921761b6401e95230ea2401c83b804b0746406200ec02f003a002485d87f300aa4252017c781003b002485d80072146007477c80350072472c9bf90b10a22415c7c1800d00a21fcc3f2909521820174017907680bb0d8413e40518012014485d40558ab6002485d80072146007477c80350072472c9bf91db001a143401d8f830fca43048f59077054e402c28d8c2480a30a9c70e90768073007477c80092176001c85188e1128e00e415482a1054e1cb484a908520ee00dc7088e151d2a0e44175830505b20d6485f93030ed21cf4006403d80be017484288f1209900e649a80072146002485d803121b100de71790a88063002401e90ba805f472c8ed91d92716402c285858705824aca00ec009217626cc00490bb259e02aa005d36f0019002600e8ef90012406401881e1014e00bc842805120ee007477c8009203200c40f08039000e428c27784df216242a445788e10016472c00691d90baa142c86f8f828063002480c805120ee00e400e8ef9005e421400390a3212a0a5c01b90b50062137c85492cb06ca4132018c05120ee00bc8429095052e002480c8039003a3be49688030806f014483b802f210a425414b801d1df2002480c8045007213c46e38031a1ea4132004c02f210a014483b8039003a3be400390a30012425414b90db0d5a21f485a91a109e200dc0434009805e421402890770072007477c8007214600c485a800911a6468402a84df010d015601c805120ee001c8518031216a00248ee858b025a00c485a802f210a014483b800721461b9c01c825908ae1e0c3bc877f216242fc00686a90d2a1c3439e8d1b123616c405487872401014601c801d1df2001c85186ef008e41a48548051216a13c402a901900c6079c82480a30e724304037871520a63f7c033ce1f217d018e00e8ef900a242d486a904d09e246e401c802f210a42541d6837b18120c641e98cd880ab007477c8051216a13c48c04051803a3be483490a9007200bc842800721460154880904900a2406202ac7f521290146aa390c08073001c8518039216a12cc2a34039893a014483b86ef007241548544039800e00e485140518062425424e8007214600dc8548039893e151a01bc007214601040179085052e007477c80750e321b1c1a69295209a406486081ab023a163c09d4031803a24f477c401d800e428c01b8779217e1dfc006873d000e428c36f802f210a1c34018801d212a017c01a825908ae383c7098039220241dc14c80512182162497b824102e6234c46e81b7232e24a4180828710b21e2c13782f1283a22d44bd4051805e421400e90950072440483b90bf0efe003439e800721461b7c386825908ae01443c389290f06234c3ab90b080a30d8c9004039805e4214018800721461dfc00686df203245e446991a100be174c14c907727c63e0c07e8fdf0216022c8584031805e421400390a3216a1f0483b878321621de485f803108de42a4005852e806300bc842870d0532001c85186e7006a096422b86e90dd6003486087570a1e1cf446988d711ba24a449f83010e9e1e8c137401d805e421402f8007214600d414e8039003a223494c88e726b6025c85a81b5209a1b1c043401d805e421414e805f000e428c01a801d11a62374420935b012e42d40da904d0d8e113a00ec031215200bc842829d00be021400e80630a86205a00ec0312152007483b802f210a0a7400390a30a8a153485890bf0e1a01a482693e30d8e3e0c85a8511007640940068d79203100c600e907704ba00bc842829d00be001c8518035014a419c488904d05d60dd402a88e9108200c404b9019034a014409080670f2e0662033c02f210a0a7402f877900c50156017870a803b00bc842829d00be001c85180350dce00e42049019003a20f441d91cb23b64684805826f23ae0cd419e80552162019c045c545010f22bc8544067800e428c8ec938b2342465c01790850dce096422b8e0f1c263f7c0318773001a0b0c3a5854321521c4c833923112520bbc2bb88c90f19018e84290bf080e467a02ac00721464764285810b0eae3e0c006804b0ea227a200ec02f210a017c00390a30072102480c829d076600d4042935b06fa025c85a904d034a048436390a90f0642c440b89ab002a007441685b711c248c201cc007214600de25b854680631294018402f8f0626bc0178f830c8e3f7c3c18101216100be03980370c8e00ba01bc4ef236500be7ef8043216200dc01790a909be368a017d04d00c6001c8518e11128641dc373871b28720dd4039802f2032121424f8055216a13c41d28039014501560ac8854807300bc80c871b03da00e42789295218100de0218007214638444a190770dce1c6ca1c8073005e40648ca90a9093e247c0ee90b5006e0e4a01cc0072146127c829803791a6468449c8033a09e42fa017c02f0b6e022c77c86bb21f642d42cf8158805f00e42cf8e11128641dc826802f093a13bc26f90b1215201ac00390a3090e23848e594590a5d00be0228d20800f00bc77c80372176))) (q (q (ReplayFast.packedGroup 6 0x2a3c08ec7a50cca164207dc6230c3a17d448480fb0c66038c5428665151d03ee311861d01f61a143418a9281f724242fa81f501c62a1454780ef88ae117422d87fb0f4a4a3c48b40e388ba11640b585c481b3098452640d7811e0f340e940c195f2207c57c88191026344a05ac08f03a2218c08c40b1886e4bfa055d0ef289625ea052c45b08ba2312051c4750c4e19d40a68677007a41642be857b008e033c045873509f9008e03d8950803b0074011404b80964ff40ae409b8d22140433c805b013610041fc91ff002e461204dc1f707e6195a04cc0a9197901b603686a3115d025e04b8099155e04d457d4099825e04cc5be409796be2b840988cb88017002c429408b80160262044c00b02a1021e00588d8802f002c00b408180160d4a039c00b057501ae00594b280d3002c3eb406780161f4a032c00b02fd018e005839880c3002c3e7405f80161e7a02ec00b02f1016e005879680ab002c3c440518016050a023c00b0ef900fe00586d08057002c015403d841a193c1bb403b8c7a47fa01cc68b268500de2b392ae806b03b47a8403384ce0d3a017c4f10d51008e37f8f74803b1acc37f840a80330f3c93c40158cde266a005c02f06320c5c36586c50d7a097c00a86cf004600cc6258037003a022400580d9006a006432993df141d00666c5801908a20a2a01ac08904be271c4e48995006a273a005c02f003a00cc36786bd0d960c5c3628c4b006e109400592a7007203b44ef89e3101e276a01cca271452203c512400b84be09747e78fcd00160a5c326401d805e007421280330d9e1af436583170d8a312c01b831904ba00e45148a2313c6091411f80ed153626443399333240a4af451c87c714822a4413387bf1fe5007601780330d9e1af436583170d8a312c01b8319002a097401180d90076277c4e38995048e03144b9801d13960abc13387af1f1d007600e802e807700bc18b803300761b3c35e86cb0d8a312c01b8319047e08e4076896f133a007435e86cf04ba268c13381a70f5e3fc201dc9a10472272201cc033101a277c12292a7152900de18c8317140a27ac4e28037048a08e450192a7133100de0fa89e70566107407687fb011236c46d989f1070221949d98999084a46dc504845127b20b9c7e84033805e0c6436286cf0066022401b8a0913e21f1c3de8004806f00bc18c80330112111c0fc831704be0054011803701b200643298a0f050237cc8db845327dd00de22381f904be005421294d1236e192c3648df323fe0a644928d60806b03141408f70806700bc223869123fe00cc1278253006a26e440789be806b111c0fc842529a246dc321918503ae26344078990806700bc18c81c700664a9c0e48a94806700bc22383190d2247fc36586bd002a097401180d900662a8454d8a09137e15bca7282470d5229fc3af899103ba50349114033805e0c6400a802301b20c5c01a80330db900d622381f9236e190c94182f880670c6435e86cf04ba114c2108033136e26644d194e50f5e099c0d380d71f1d00ce1598247018a00cc01a8a37146a25dc9d094e501f64bb45184035856610fc3fe825d043e3e1c13381b2806719643369283152900be017842d14ad00c6339868b0ade1a9a017c42d101a296a00ec42106d100666c789c3051500462328656801736c46d991b6801318a49c340078c3a4a12002c009217602ac00490bb000e428c00284bd1df212e44d390b4800b002485d80ab00120074003800b002213dc85890a31df200d400290bb0062006449a893723964a649bf93d71dfe142c0068f83005e205a00cc009000e00c4851800521b242ea008c00b1df2001400e80072146002485d856b002220f441d91cb23424c1c6f290a909aa123c85a86070bf230e2008c00b1df2001400e80092176001c851801109aa15142478493216a3f7c02d87b1200e40640d281b71c424132008c0072146002c77c8005001242ec85480612189002e00280072146002485d86d90022003400590b10a1e006439981af0b2e24d4499802d007e01047c191cb232e406483b82db08d64d1430a90c10b3e0d7c2c4904d212a42d486e81e3109a421200cc00921761c1c3808033210900460088775217d004600390a326de41dc0208005003a002485d86d90e0205c4399850b126a24cc8e591db2342251480582c1001642c42cb8f83008643ac78780dd1fbe008c49c80652152421426e87272872213485a829108921fac1c982eb218240643b486f103c21b0c39d86d10f260eaa005c01d0012006485d4005800a0034008800b1df1006627689b28023006484280092176384470a82a9054e42540089076801700140068019210a007400490bb000e428c039800b20ee0a9484a89b309ba13b40f390a92162247c7c185d50202234c7ef91a106064694438806b2099002e002800a8033002485d82a105363be49b79076800b007400390a3001242ec36c8005210a0a8414d829f1df241dc84a89b3008e41240f384dd09da247486090a921623f7c2878289020223847c191cb05b649ec1cd835f2031001600e80072146002485d801920ee0a9c77c89b3209e137427690bf215200148584019803a00e400390a3001242ec36c8e11003225a485f87010e7a26f43da8ef9009a3e0c01d851511a6235c8ee91a1128a24fc183874f05820d5c01b40398012) (ReplayFast.packedGroup 6 0x49409e866703e6029443980e310ca007c06c821b088206d40a1895512fa4d5c1038a3f25fa28ba0a1c13d02e2049433381f30bee072a09ed4e502f205c434080fb003e049406c8199034e298c4d885f70ce6021c0a189d7027a260a0d3c17902e21a0400f812501b2115c22e81ab03ea069c47988f7120e24040d88673010e325c4ea812d0bee164a0d8c01f024a036422e8459135a265c2fb83a929bd069e07d801f08ae116c0d341ab82f205c407d801f08ae116c07188f3034f145c28c874d0172471418c899e8333007c22b845b14f626ec8e280870172278428c81f501c623ca0bcc1250cc61994a728a7a81f703ec32c88de81f7036407d8a6d01b2203453540fb8ab603ec40e4143803e049422b845d08b2325c212812d240a164c47e890701c6170c0fa87c313a103ee077814303ca19c42ad86a90bea050c33980fb039505463fd87b902fd050e338855d150103ee0f9855d1361007e09280ef0332036422e845908b6291452885f7003e25e452e87fd0d02050c4e9868b254a28f43e185c3121205442ad80390d4e26a432c80fa82a303bc0cc8a5114ba1a0400f89790286274c9528a3d0f86049406c8a450bee117422c85c3121223fc47a845708b653949418a490cb206ac52c414383ea066452e812529ca292433181ee803f06640778a51003e26a40f981250cce04c422b80d9148a17dc22e859311fa2974071c45d08b61ff434088c6803f0494077819914a2036452285f708ae11740a1801f121223fc2c9866514b1007e077819914a22974340812501b229142fb845d08b2038c2e289d302ce05b4345801e828719cc0928199025a04cc9d48a2c824b04940cc8a5d024a05440d889c1154619bc0bc92070c4a264c0778a930ff619b40a181a682f32a8c0bc89930ab607cc3fd866d03da4e844f241ed81de2a4c06c8a6d0c02115c22e845908b61a0c0bf88c711d61f6426341798ab605e447688f5038e074ea728a8082f3036453680ef1526180c2ad817882ff117422c817e836304945464151824a2a3433992ab0ce620743398c970b46169494881f708ae116434e8a3b15461e9c72e91410a8206c2092d2a7024a20344dd401f803e28f2092c17103fe07cc0a8860103965394092415181b20544a728a62836b08dc9cc417181de07920acc4430e8105460f9866b03de074c0f6842302b2054407781f30cd607bc0e981ed08460564542866f0d1606d4352415983de03bc06c81cb02b21804302816712fa537c4aa8171240a28fa0f6c0ef01b2287c0f68a1683df03bc0cc80d9148a29440f6c6010395074e33581f301de074ca6f816702b207964068a8e82b31ff422e845b0d02242c0ac41d38cd607cc3fe80d908ba116c0a88681039618ec300886f12aa4d7a0e5c7fd08ba116422d86810f7624aa0a8c7fd01de0364534815113b106d62fa866b03e603bc06c94df02ce06fc5348a850c4a26242ae8247036a2a3a0dfc7fd0d0204da0d9c4430e7d05d6331851908c6164a08ec673039103be96e861f0c2e17d4a728175036603bc539898302f223b447f811d14f503be0d98175037e4b7430f86170bea115c22d80ef130e05e447688f5038e26d48e280b90a3219a454441c788ae116c063866b0a3103be0df92dd0bea115c22e86630396240c2c9812d2516074c07781c683a704744dd41cb836605d40df92dd0c3e17d422b845b11de23e40bc85190172031c8e28970836705d4a7281bf25ba187c30b85f501b2115c22d8a6312fa299c3318a6b023e04744d68903036647120bad4e502ea072c2ae8a7a83970364535417581b24b7430b94e502ea187c2fa81cb12fa047c95389ac8397036496e861729ca05d430f85f50aba260c08f92a7136105d60ba8a7283931a1c9c741c78cce4b7430f85f508ae11742c98131131d047622b845d023906fe0cc8a59101a29720a8c55d0d0a19ac0a841b588ae116c233415188ae117422d81f3018e05420d9c8f901721462092c125137619ac53d413788ba116409b41af809e466a0d5c517100a16420d3cacb13c9066640a881b154505fe05290bc82f3115c22c8091099105d62ae8a6682e30dd40b8416388fa11ec00794bc81f707cc46240d98ad61aa406c85f50c4618a407d881502c6264a0b9c7a90b29058e06c8a8d08ae1174333813108c2092207dc0fb02c6279401c89c082e31f243e1800482c7205406c4137814a24242e2411f8cda115c22e811e81df19b422b845d0f4a164206cc56b01f6117422c845b01b203bc4f08aa3010e537c34587fd1376059c93a81f31512199c35485f50c3a2a3c340890b0b9103be07781370d5219b422b845d0bea18a44068993023f1e94123811f273d04de0b1868b24ea04da0b1c0fb101a2792077c0fb101a279404389c081b3297452c856b01b20f1c52840d98ad603ec4e98039135207cc06c86810cca17e4077415988ba11643dd85ca82a3245428c413d8d0607d422e845b0bf6246409e414d88ba11643e185ca828707d422e845b0d061814462813d9212038a09dc379105101462828050824b19b433489b081f703ec2ac411fa51e21a207dc1f50bea1874311862901f626244c38683131e199407740fb8c3a188c07d88ff023e17d434180e3121e21ec0b58125151204de4068a8c824b07d422e845b123208fc6fe8aa2823f17d422b845d150a)) (q (ReplayFast.packedGroup 6 0xebe21382cc87570f647e4434787de0d1a0e8c08f07820742019c3d1082a00ca1d4c0b505850e0e4098382816b0c5c05a43a581922d1a1d1c385079a49e21cdc81317390e6621b828128d50e5e1cb880f049e2ad205ac33504a602d21cbc24f156502d605a83939032204c65640b590260cf440982c3022a0c1419a8383030e157c06484470d1e0e4c1bf94d1011247fc1d9820d02ce02d41a043938192157c9af886b108e4d541a0411590260c1408a8382844705a41e2822287234d7c06587648717206467c4383903231ea1c0c81919ad0dfe40c8b9c86fb106c33d437b878202921bcc43f0ffa51021bbc0c926450db65548ac9026a2b021b4c0c701922d12162c6110c1e181c57d41c3848a0b1206cc61901b106860d081c28577105c15d406d8e2601b21b2c801134905de21d8176801319cc004436389a60eba1aec06f123d05de0b6817686b7106c4454359834a0e0a1abc49f10450d4e0b3877086a304c4658415588520554108434d886210cc645434b82721a3474a8481073a17ca1a1c28120fd0d06409881918850bc617885ee867b206469d43359032204c58e4307960e2034584420d90260832182c31905850c0631e92c685fb1ae48de42f9a09e4fca178c57f0f8d0bbe247885a85cf1a348ff818d00b50a5e8478297053e511a14bd06f052e42020e1d27f1d963ba40e18ef085b307ec41841398bce4c9c96b828d267204e2162c67f0ca20af20b0d02d293a0582161c69301810afe4b1880685770c7c097834a856f131425c8f2880d71cdc03542af8c7e4ed2151c68d00e60a2e02f849704ed0a2623d86f70a0d09ee4098d4684ef14042b4854e84b30e5437680e6848349b465a87a5196108de1e28c0684630ca41d84057814e015a069d34b08e61a5c89d40cd819a034a106c6070c222c420f7c3fd28ce1dda0e9c3c32581061e409881917d1022e24a84f480571884015808b030d006e00d800f02c1048e022954080430084091903c83972c2c69e8b12838f3ecc7d3858f1ec906d61e4812f283d0146a1293d8807b4edc106803d297e0142069c0d3005504a63ca81290b09066668687bd19b505fe60687bd187905460a881b518e605c40cc817f17c24a9c5ca8241047203b46a68d5110e62124a72935f1a6505fe0b8819902fe05440da8c73010e111c952813d27422e549958cf3046e34fc6689265063e2194120841b03e60acc21b80830ffa35320dac319033308c40a8c199062e0544a7281b5033209640e58239063207bc0e981c684b305440cc81b503fe05fc22394df254a0c649d0932b01be08dc13b87b705121e047df827b03de3f0c3a6825885133e047d986a9021e077475b427d9f663e040878eb6836b09f40da419990360662143c625017909fe31292aa84fb4a9c0a842778f4e1e9466541bf81aa471a00fc1bf003d054640c815084eb2da45cb426f871e09b697c935084bf0b4c16c840c84bb329c3de8c8684b334d43de8cea84af18f49f04237846e03240638b4a846f319c0628b86840b139c3c2417f82fe53940b8417f82fe0814118cd0b102a3532102c17f162a05c4118817f1a662c540b8823717c20814120c317194908160768d4d27b221cc43b8849108e1a241028673238a1a9c05c855b034d08de0bf8d3302e2021c5ca866b018e2bf40728b15063231cc20d8209011e30ea118c247047e2e540438be0840b2e540638205035634fc1308d228457029c073417f903605fa114c80123e5007e00f891a837f007c415417f82fe203458b417f82fe06fc0cc41ef901a31d20f6cce31a490796048939a837f05c4a728171036a0c5c0df81c7901a34d20dfc24728f621944b681c703a6072c18c81be83a751ec43588a10362203465341cb901a2f8a0e3c247018e111ca6f81670632037c20f928325ba19bc2fa81c70262539c7ae83b32622057a0e3c80d1a8106fe624888318e9007600e86b2836b20345cb41b185661f520d5c0912841069e41a8d50833320346864181a0d6209c578417fa54e05c20bcc66d21dd05d63db90b282e305346a48151901a352a0a6c819102635320a1d327051a01f44ae413d8ce215cc56541378dee11ea092c44707ba4d3c0c0920503d20fd418b806f0da64e5a08fc501277d03ee24785010aca5122077c4470d1e03ec2a840d98af224ec28083770016480a06ac0cf01aa00aa051c571014502b605681eb281e010c015409b81e2026a00fc0ef01b2007c4068a9681f7002c8ff4089884a111c04440ef90260362071c4470076325a06cc01f1546206454e40a585020e2a00fc0d901c6029407d801f024a270433991c5192e02e409681d308ae117422d817481b3029409280d901de17dc53640e381c603be07780a51525038e05280e30d06047c09b813d02d6264a09ec01f014a038c08f8683026e05bc521844302ce049433381f307ba48141fa8aa302a20eaa09bc1250cce07cc09b87fb1545047e2fc812481c7029406c8a6d024a02942fb89e5014a03ec00f8125088e038ca72932b150228ec06381c7248e4992071c1251326047c55140a5803e049422b845d0ffa05c4340813d03e6199c07188fd028602942fb81bf02fe164c2c881670f8604b409a879b29be27441b689cc814b1a043fe80a51212007c09280d913aa537c0b381bf029a17ec51f92a512f9050e0b886810ffa) (q (ReplayFast.packedGroup 6 0x111c1bf81f327460c640a6838309c61d142b48efb041a070c0b383888337198415e887310924d34182838281af21a426b80d680e301c40cd433d867a0e92279c5690005084e93d9225042513be097813515910d2618f82b304ce0a041db8e1906910fb620a83ec89db099c15987fb086e0c7c1db930f100a0d22275c2b3019513965908267163d0d4620582ad06a113463dd87bf19bd10d62a68784855b04bc0998b7284db0c7c1db82ac847b08f413642ad88720ab2211c56909c90e6e01384d08197106c0654343886e0d0a15bc681266d097e2fa82b68003000412f42c5858a182215cc435084503a621280e883f70e4c640411586660452068c0d1057105260d2839a804307ec01040cf8cf24afa015c149238e033c01543a5874a2d9a230c3cf04ce4bca1f6c2b307d90d1e1a382c88847110421e8c92880345b48a285151f590fb618f83b7118100f6313803c871310dc18f867d077617f43df84e1071218e48b243a98f761efc5b6426f863e0eec230420da3fe0834137426d84da4f021bbc37716522eaa1cbc8b10e850e2ea52873883474c6c87894b91e1e068a19ec0c7080101ae34980c106660c5c03543018f763042178d4ad084614dc29a84f284f712ac8b0426f845a47fc9308648841b1924027830083cb01f497041d185e217aa035c335058610840d98115072601ac0c3843d273221d426b816b0bfe070c0e88340822b054407dc0fb072601ac08a818681f70d6c12280fb06b60e4c19e830521e219fc1bf826f070503ee07d835a8387204c1c540fb848a0ea41c9843d0cfe03ec06c8335267603b40f240fb81f6197c32d827a81f719fc1c7887711560c1407683a9087a0e0c106926703861d8407d933a83cb15840f2435b80d6061a1a1c2b325fd070e2b081c2849715a4975406b80d60e4a0ccc6c1263901ae035838081371a4421288cb013650420b8c44703f2514c4ae40ef8f760662035c0ef00d502c645988a507860fb43e280b081df295416140b58f4a2cf2035c06b05860cd4409837f08421a4c94880b529a20f64106862d0682050c1c58253068502d605a80e98cf2325c077821680d701ac1cd833480d707fc035824b072d01ae40983350d2603a4182817107064d444358847018a15a40fc86930182111c210835b0ac24cec49d80fb091e03943b5876d01d601ac088435ba6a221ac42380c50cc224c408c80e5012224ec99d40e98a02198433e85ff0ad20c141c182b326a20d6c434884909ae248c34d85610e8a17fc99d93ed1032351c0989419068103662b280d90ee101ae074808500d6017a12ec7c9000a321c3df825c89cb1db4280836500be11e6023847927fd0ae615c91ac89c70acc1ad44e1863e10dca0e904089bf0c7c21b85ae89b3105433580cb07de4b62168c2d105950bee00193030fc50bde1508fe0855b05bc17d9486850b0a1417b870105590aa61548f0721fa0a8486644cf856e133a26ace95052201e42a944d38026003c0d142a985520a6c1538f128553446c14c8f48853b134c14e829f05523c4214ed119053a3d1a15bc4d5056e10b226ac4b3097e130479644d3a26e3c84150910689a3405480481b71d9512b679d9499095a3cca267d4cf1e71132e03f819a89132eb42448bba8243048491444c9a0fe3c340dc9028839706940e544c7863e12e20b6c68102d912e641488b503a51256601831f181d12366558cf7050231021d3c169078a0e9a0e5c605039512261338ba688c316ec96f846087d30fa493744878b8e47a4a4341f183d217740f8447f863e1ff495188c3101222dc960446b84ce303a231c44b2889118620b93da8813499496985ba870f21cca4341738aee17e40b94307870e410c22c830708d6021c18c80df08c24d4ca6f8463081215bc96e861d0bba20345768b010aba1ef47da4463a4c6021c2318b1c800f15ac003446ba54e11ac406847e88c34bec1838461101a4a9c2358463863208cc2314461a54e2c740a88b0f156611fc06394df02ce111c340846125ce24244878849117a49945738421046611545678adb07660f640528aec88ff2af411c8ab288d72ad411c8abe88c72b5c3a68462800f123c83d800688c719a45888ad715ba2ad43d282b328fd113e3db8fb2870f116418c83868723008c2aa438788b2113c18b8307070e4a9c1c8880d15a90e46235840908c611fc9af8865114a106c335843f05660e44065874d157a2bf4072820905ea0a64567446b8d0a11ac5688aab071e21cc42487e115a911ae342846b08ff203456d446b871e21cc424889d26be06c4559446788360e421c3d2a715ae2b7455a83871639118e4068ab288c31eec58a445b81ca02c222ccaf7102a206c58e444f889e0c64227831708b22b4c5828b1908b62b6222ed3d9284a06c222dc7a7249d11660548ae48197032c4b3935e88af0394472444f95ea205458d443186520dc2216d14522d212ec79d4423a95a14dc4a6440b955a2bcc09a8ade803300641c244098192031c555437b915222dc1bd4407880e2d840998b84880f04bc0988cc287370e6c19e437d87ae023c1be4401818a314a19ec81306790e1e20f874d05660e420b6c16d0f860e1a1f9c26707d70a0483143c9887e202a1cdc305075219741c1814d0bfe19f41a082530abe0fac9c2437f8736203c1bf43b1863203021c0c8130701) (ReplayFast.packedGroup 6 0x2de03282550d2246741c18315070e01842138b75016e1f240be822f124e07c402d83fb13b902de2d680698f7a0dfa032cc17049a141a030c14102a6053c0a5831904aa08cc3488069269e019403081ef045e02dc06881d703aa07640a887c903d20e1c1c187ff261215b42d6906b0a0a138c8a6850c8bf720342d045f9a9124a522fbc80d0a2d01ae03593fa892b01ac24a448d80d61232183c06b060d026603580988bdf01ac80245eb80d620ba054c06b015117a6035947c84d301ac13445e580d63c222ebc06b282517560358aba8ba701ac56945cf80d62eda2e6c06b15b1172e0358ca88b9301ac69b45c780d62e622e2c06b14ed16ee0358c888b6f01ac5b545b180d632ba2d7c06b19d916a60358ce48b4f01ac66e45a580d633d22d0c06b19ed166e0358b0c8b3301ac677459780d6328a2cac06b1a85164e0358d488b2301ac5e6458f80d62cba2c5c06b17a516260358bc08b0b01ac5dd458180d633f22bec06b18a115ee0358cc48af301ac572457380d633322b3c06b196515960358cd48ac301ac575455f80d62c6a2acc06b1561155e0358b188a9b01ac57f454b80d631522a3c06b18ed150e0358bac8a8301ac634453d80d631ba29bc06b159914d60358c028a5f01ac5f7452980d62e9a293c06b187d14960358b4c8a4301ac5cd451f80d62dfa28ec06b1711146e0358b628a3301ac5c7451780d63102286c06b1869141e0358b3e8a0b01ac61644e380d6308a267c06b16b112260358be4890f01ac693447f80d62f9a235c06b1a7111160358caa886701ac63c442d80d634a2207c06b1a290fbe0358cbc87d301ac62f431188360c420e8c1d10eda38021c2c617274d083e1f3838506b2083c80843b58c4641821d4cb31049a2f221d2c85b10390e4e23e906b00923ac201fc801100600fa124c41310ce09221c4c3891666032459d4389818a031c5f6438780d6323c1268b58870701ac5b5824d19b90e0603a849a86ff01ac5cd824d1a210d6e0358be704722e6a1a0c06b18aa1f0c638421d843a0cfa12fc4cf04be0d0421684b722950d0626194ae867f01ac244433580d633f403588151a510c161828c370f4e3002182c7a50f523012176c319057d0b0e03583b4857f03043398275257a05420d1c81b034509fe13f880d102a306213fcc431036306a13ad2a7001209b618b80c084a71064334874d25da0fbc15f423d846a01aca2d423580d6353a10ac80d1905068e40a8cd680134a9c00480e380d65232004c0090346038c06084472656083603593b881c701ac00481a31df616dc0f487c90182070c0a583df01c633d498485ad187d070e0358cd28347002412981c3274a08342db831903450836035820d1999070e0e18215103608d20e1c06b038608f45f24253a65e030210ac06b042a070e03581c3274a350a0e1c245038601ac054824317c9070e0358caf17763fbc0e187bf07d209b210ac253085209d40548243042a2f6213ac06b1a0d094e03593c2841b01ac657820d177508d60358bc7041a33720e1c06b287d0026953800881e701ac69c924f18f1002603580f300120ccc2db80c129a24e9431583dd0f6e40140f481432242203424640f38012070c04380f304a632420e1c06b195203ce953806b286a01ac00483330b6e343c6a78425274a0c64a6892050f76401421f87b718ee0ecc3158cf5082a0acc74e847f187d002695380c100d60ccc0048319274a40140798bb717b22eb433282b325da2f4c33c91c7192e02e409691ab12062414450883908c22e9a079c06b274a0ccc00487b7200a0c6499780f300d6328c9388cee81e708d403580f3090e3222079c425066616dc3e481e92852070c88180f3049f01ac127423580d603b4a3441e980d633c2079c43d03ea10643fd816f063e1f0ca43887910e621dc43a8829115622dc17680f280134a9c0f4800900d608d2136c4330486463c9e041e9a54e01ac0048433081e07a45f24253902a32b20f4c243278225b4466833e801301ac00492a7195100260f48009254e01ac2128be501da07d418c8c77240a33d41bc8386849f11ac62a400980125394122c06b1a1d002603583331a1e19cc13f806b1a1e340c68480090ade33fc0c0855d08d21edc1209146847b33d4106c0ed090d07a66898425240a4a9c0e1c06b17ce32ac2468c4119ee03b413641878a0249320a4c08f1df90456099812f172503ee440815080d70b0c0a4806b062e0d6a035c06b06320e0a035c149030e1084122806b07be11141c980fb022a086c160823d06fe068e1ef842102964cac90281a303d20fec15a418787020526161814904a60cd40a4820d084a481412283170666061c1c981c327460c640a887c928520e0c1a0814304ce0a043df90ce841b0524127837e82931a4c060831702920b0a0a6c3a904e905261c9814d02920cd41998305084a083418c9429240a0d041c181c302860fca182c319029a527c1a0837f0706099c20b948f26990af61598966841b05340a48341030e0cd415e80ed10e621dc42488ab06320e0c9a8834306fe4cbc0e1414d829a08341c9414da3160532106c14d013605341c18341030e1054133820d0579086693d922504310836439889d12ca502a0cdcd670c2a385a0a6c37f082e0e4c0cd8187029a0cd494f886b11420c141c182b3018a0b241338340829b))))) (q (q (q (ReplayFast.packedGroup 6 0x57c20c87fb28ca0132024c0470182179401f85690e2203d405580a50306086c81185390cb2012424780f0809302942b480470a7223548118659031a060c01f815f01ea02ac347927700b6012402b87ab0f6e0152078c8d502be10643fd85e706c6176c026c0570f56013429780b3092a07c2026c04d0ab215842e981f306910136035808f009a3b5202bc59b0a3214f42cc850d048e17c202ac27d00aa48dc77b4055821a50da023c0c1007e07ec34781f9008e15fc0c3838d0a66091402a87752809015624780a503060304223868f01e247fc0af80552606015a122c77504ed07ee347880103f6011e3ac828b008d07ee32184470d1e408c125804f24c2464a01fc5690a021a3c0fc888106ca108c13b849708f200fa0e0c80d086503d6052820d0157171c0c1822f01560c640fd40ab83064d4c11980a5015602e40e18557048a0d3407a40ab83064d4c11981fb015602942e4875d0aae091412d82c3069a07020fdc1fb018a151a0fdc1fb0a8d080e098857283f7060c2ab81fb014a070c388841b025e080c43588a10b960acc164823784ce149a0fdc0ab0b9106ae06380c901d102ae0c1850b060e0294055851b048e15940d5831526a607ec2d8843f0632159c2098975077a219a0d5c0a503564d4c2d841ab814a146c0c1850b060e091c2be935f1092233c2b2843b035610442b341ab814a146c0c1850b060e091c2be935f10d6211c43288a5018e02c40d5853501320e641a1848f0ada115a055c1830a160c1c05285c7082e091c296866b10d2135c45693530b4a0aec11a843b077204bc12385ef28661ef42438353015508be2e382470aad083e3fe87fb046902960c1868f04360304223800b01521544119935323fe03940b38211046e09241d8822f014a091c07487bd041d029610d80a9045e002c12482370ba60d0c45488b70bd21ef40524249899e091c2e642378b6e091c2b0422f8166091c29b42118a42091c2af420f86f60d0a0c1c1830c3e083a0c1c20f0d52083c11781830a8a530c31f92bc841f4e8c06041f1882e07cc15980c501062194932405d80ba05920f7c1ef1d863fdc14c8fec83df07bc75f829b1d7907be15382f683af07442548f4283ab000c889942d1e1507460de81cb097e129c79b41cb8986130413d41c1849216520dec4ad29321314257915a835b0f9c0d641b587aa08da0d6c3a3079506862138430829f168c09040d382be083a012c14f01a611cc01241918932124c3174061a6da01820c5c68909ba216c353417f82fe1efc180417da25244c42888fa282eb0ed41ca415586e20ca41f24027804e0e6c0aa81a90382412a0aacef1035a3b720a7c0d3029e12dc24f8f36829f3cb4255913e8297190499441418a26143c7d4412b8d6a529a07ac413036903be07784d11a19035e097824701ae51da074cb4f101a2d42071c589047216da068c51b04721612066c5430472149205bc33f04721494133851a8167141c005852881630c5c07140ad8a0e08e4294409b8b1608e428e4089a4224c0c90e86150539021e4358869114222b41a34081884a50a49d287b70bde41d2034c369018a2d52032c95f018a2e32030cd571b92357c0d48de080770d641b6400b863200ec005855101ca03a49a98087062e11ac2d08433046a11142468437056632640d8403b8076021c18b880d0b9500ee18c803a808b011402194ec807700ec03040639dea3ad40868f3c80c3002c9d1935307c65342026c04d05023b340de8ee6809b16a430585988077109400580e90aa24f84320863f088e0b9c07882eb27460c1c347808928ce4d4c043806702aa528c94b804d29a20d2c01d80170c620b14264880d0bad00ee3c185450ada18c416282f11e02138a00bc48f09ee1de4a2f400b82a209d4030942f27aa002c031842501361a4440880170421002e223842508aa111c4968425088e018401d815104ea07dc2b1800b00ee325c09386432599018e030815104ea111c212823b1196257412b91fe8077085c01d863d28cd0186223892d02a209d40c5819112b6054413a818b032206fc183808701020184a7680cd252e18b40e581a107b2018c2f787b71e8a06e481b4061832202040a88275031606fc1838087084a002c10b864300d202b4032806100cd02b61ec862d039617bc3db85b51e8a3ee4085916a80cb072c316925100c617bc3db804500c901a618c800b032202040a88275031606fc1838087084a18b40e5815929a21e0c3c09429024617bc3db839d1e0243e47dc9177058e14ba032cf45038a44d201dc211042e4c1401d4017888e504400b91fe80c718b40e585ef02e9018605982cc80bb0954348919d062a01841c3838300ca02dc056806905021a448ce831500ba462498481db1ff2040c78a405d87860a04348919d062a03940789327016222440a5826300ba016c03183fd25aa04ac068826505b60aac0848f9881a3016c2c1826301ea109c867837101a2050492182e31e2a15a415780a108ee1eb20a5c42704e2433c0a08f1527a2010c1fe80d08283043c15391150f064472068c2e91f32043488a40ad84aa1a448ce838300ca0f0c18a838700c2109c3dc87c905fa05f41178183124e016c07280f107f60ff413880b106e2255c3cd93e70f1e125c15180ad05d2074430d8df4815b013c05693f7092217d43fc87310669) (ReplayFast.packedGroup 6 0x11c01b815f00fe016c3db87a7202d016e01f8333008e00dc02d807f02be1edc27c901680b700fc337803704da21a426b886512da011c580812f07a2016c34594df27d61a9202dcd2b179e011c580803f01c2025a01fc03f090d0146028940a808f0264023805b0192255422383192656313a064c04701320c6414e8c4e808f026402383330192255407892630c3e4b243db90b30fb61fd43f88005212642e41ee871728da1ce2078c0990192255402380f1063246ec62d40f1806e09b40b9831918b90326023803704da4e8c18c92a527423174131826f18b50266023803704da07cc160831701320ccc0648955274604f495294df2742054407880df04c6059c96487b704de0eec3df8dad09c23252064c099062e011c01b826d023a049461080c902e64e8460f4125806e09b40628099079e099c023811d06660b04a1383dd03d9032601b826d17e22e9461080c5087a03b43418173044a307c2ad931e81330c5c023809912aa0474064829d17f9047616080370d0e187c99686a901e2037c3c191d28193255414e8955006e09b420d8c7d177232ec06293c1087a0acc076887310ee227442383f08133011c223813d27424cac65f8cb709f2493c63e405b96de011e01b826d00b603244aa80a90132031424393b310d621a445088ad008e118427140c980b600dc13680c5088e4cac1f7841b03e6121c3fd866d01620acc27183cf04ce021ca05812d11360494944826280b70c641f4403780b619e4064811d04ea00dc0a8411d823a0a9c064411d813e002c0e48bcf039234ac04f816908860324945812d001625542128441023a0544a37945c823b032408e805a8393032402d86790392088e406806c8427498c0364169813e002c97a805b013e0324005895503da1a1c99686170c3e17d4131928b025a10e41098d2b1606347c3d28665078a05a411181cf0c6a521442f421384c610e402d809f0192002c4aa81ed0d0e4cb430f85f5251604b434282232625032604f800b12aa026427180a904260bb406480808427016c04f84e30a9a023c053800b12aa02a404c86792316084c77280c984ce0fa202dd2a700b61604058805b0b02002c2c88955081e0264076831909c60fa413380c9082a0acc164889b12da354421642ada862098a153d4e5060d0a8e40d801685170a2c3e887e520750a2e81c87d9207d09f61898c9a84930c646304097a4c6348a03fc12d2516025a036c07f00da09b4692827d1606181414582a3198204bc1e8824917a205ac1868d2a849309f458182a319820f44036826d025e3494302828b085a537c1248d2a85470a2c14ec15903d90a2e13e8b0300da091c136427d80fe0a2c4aa827c851710b4005844704da34ac18c813d18c64e849958d191a3e49a4660427d885a01b41368d2503da4a945e88d2b06320c5c631858d193901fe695881b1a0101b66928275160601fc03681ec80ff2554128800b1a0101b6216867306ea016c680800b192e4cbc6928b0317a205ac0968955184e029c1eb808f28ba3b7421e925700fe01f4776806d1dcd09ee5da823916ad080e2b78eb0804f009c183406b80d615642bc81350b3501ae03582030a3509de0788b4884db2e044068b8284c7339c4068ce883db1f2400281ed0f761efc674425b8632033212bc527079e070a12ac47f049f203400b424982ce0c32122c421075502267c3923b011220147d2423d8a8e171c2e4852704ce13620e9c5b70502133a0e5c24f0b6105de06685eb016e36440bb858f0b6e0fb428d4177856608e420d85890b0a0b24944889a82df171c11c8488802f149c2d280170aae0f0c060817707be10bc11a85d70f7a0c640e5814326724c2409c848920ba05bc2c941cb8b4a08d43de85cb01520f7c1e185ad0f924e8c24480ed04723fd42e3949d21e2492c98d417781820c642d281c3046a1ef421d820f063e03042938547082a099c13685cb056605dc25c80c503ea171c005848882ef074ca0588a1117103d60d580f50a81005e00b823c82db05b445d942a802f072c24485a5034a09140e1800b0b8e07cc18c8547046a0c5c2e58379116a05dc00b8592848b002c11780a8843b150c00580e883af1614005851a83a303d4064800b0b15072e11a85a5047e02a4a0b81c282cb05948ce8254837b06f40e881cb03ae3cd208ac12f026604544068b9083e307c40fdc3d1079e14da0f8c53507ae15e20c9c5850a520f342ea418d901a2f720c3d0f9043a42ca0c1c6710a021332043c415010e082a07ac0c9018a1472032c2c100c903c616081ab018a2dea06bcd03101a3412055c351055a2d7202bc24700ad02965bc880d16ed027e96d805b90364cc202bcb8b101a2e3202ac56f20f64a0a026c5df0d490126892912b094a3c6a023c3ef0f4e121a00bc0170016030200bd353002d00fe406842c802f02ac01f8183002e0c1c07a80470156091c0bc8869115a1e9c15d40478bf602aa01fc80d0a41005e07a80ab03061c4401f83b1002e173426782490b76165c18f83b92381005e06084470d1e47fc023803f0ad2030428080f5015602940c1868f04360634024805504ee49dc187805b009e010c9758659002e179402687790bea00942a6851f01ae138a02ac0490326030407a80a5030600fc0fd85e50ad21c44055821b03f2123c2f385e10bb6027c0c38659009b)) (q (ReplayFast.packedGroup 6 0x8ce0d280a701223a92100c31901be0c5c034802504ba203464183dd17ee0f3c7b9418d831a2f6a0f4c81517b9078674a925527a601fa0edc41f083a03a200fc763003d072e3cd91910609010e02181e725b903fe07f8b1e82e34e1c2b582ee80bb08e402e411996e6090c59540dd81ba068c11c80ff84862ce206ec1a31746093458f40af840e073c8a3405d849a2f12021c04307ba0302022c23710d6211c08c4043808605a402e40438086017402280a880bb010c1f04045857e0172021c3df063218540e5804502e2097c0f0831701624f4c140901b20c6010c7c280ff0402011a021c04324c2534c06f8fe10ae243fa022c3df063207840fb842529da011464b827511f618fc31e864302a252e406e85ed066202bc228840c8397005c18c81c1002e0f7c12f8267041905c615185a706320f7c0e5861503ce098c1ef85b10632152c0ed81e10766005c3d382530b5e23ec2db80e3018a4e8c11981710c5607a47c8426387be41b43ed87e70fe2001483a894920dd097e127851684b712742384249893a122a01bc4bb006d08f625e80368127024c01b42378aba00da113c613006d089625b8036844712d401b421b898200da10bc4b1006d084e2578036841f12ac01b4207895200da0f6c4a7006d07ae2528036839f128c01b41c9894200da0dec49f006d06d62618036834f12fc01b41a38e6200da032c95f00c9053e055840a813f139c04f412983b2053a004c2eb0011028e2f18128807b028c01e4189883a0b420bcc815103634ea0a9c4b3006d04ae0958ef3215604147ed412b825640040818f3a8257043c9164113813201fc30e861708f501de03b9346816f02dc056409f860e189414a4091812200da012c1692666037c1ef8421062e117c22a920524a600dc1fd802500d204ac08980e5013d044e2ae815302262e841e18bae822715740bc80930226211442483c3188a2d4c11c866b299505e659a8bf90472069a0a9c56f1f3904ae5d98b5517e6321411c83c31ee501a603481ab188d00960b4842107be11541fd9253240a0c5c9998153031200940bc80ed06ee027e2b781692666037c354809f03c60ad204fc2931fae040c758402588be10841ef845507f6027c01b9253062e515c2b7928325ba19bc30f812b07164d04012417981be05e47ab87dd1eb505e619e8389050205e20c4c7c905fa498c1cb4153851e2dd40a9812a82f3037c7aa8ff507860e220b4c16901820f7c214833682d303041ef80a902d205de2e38017047205ce77d848882d302a4135880d06b501960328c6c81433fec0508ec11ead012601b83a307ce029c024402783d6009a0b3c049006d04f612f84fd006d04ee15c9450824b144ca04411d848e0c640ff823d01e3091c05481c3048e02a410640ab834a02aa070c7a50f4e333a067c1150345032606483d707a60f0c57440c9836a0efa050c10502023aaa024c04926923c5c2559122813f11b4a664095812a00da04cc4fb037a00da04bc17d1f36143c7ce407f89ee009401b406d88d200da02dc2ab28162274449403382b201b42a185850a520cfc24484150886109402d940b113e22b422a9205076617543d382530066033c2c5406d862e173a02dc0b9238e0742023c507063203a428d8267082a02c415982eb0c2a171c3fd805b088648141ee83f508c617ac2c7843d008e000c086940b113625b44528083063a059c0c482270d060542023c58f0ada011a02dc5070a36099c20a82eb010a4f4c0e985b7033613b2026c2b30836031419282c9046e070a023c0b105d6029c18c80470c2a086ca2b87810f060134a69805b07ba01fc05680b700da3d4a03fcf510b723f6c7e68fd1054a14ba02dc0b10436016c036c56901e9016e7a881770159013605882eb0436515c3bd8425008a028403a804d28c6085a026c0a701620bac18c80450142109410d94570f063c3c295918503c607847fe40478162029c21083df05d6086ca2b843d03ea0c64054823902b211549e98017041e0fec31b82b504b602b407192d105660d0c20e81d3114e3fd409d8fca807f01bc7e84037813e013401f803704da011c123854c809b00fc4aa813d007e00dc1368047048e0c1a01fc03f00b604f4026803704da01b468b935f049101b6026803704da4e4c18c827680b7025c026803704da016c0bc812f0622318413e8097009a00dc136805b02f243bc3358d17040e34741e8812f25ea00fc21e838528ba348a02dc05b006e09b40268cbf27260314627947b196e02e401f875d2721016e02d806d101a011c581803704da0134036939f1a3d01b668e804d006e09b40238b01059e092202dc15900fe07b2026c06d009a084c01f404d809a025c02d803704da01b45e88d2b1982347c20f8159074e098a036c04d012e016c432896d101a32fc5e781590559013604b886909ae00fc345804d0d4e1aa43378098809b00fc02d809710d2135c026809924c601b40f68159101a32fa04cc5f5007e537c0b38047006e09b431793530bba098c00283c50f7a073c0988d1e809b00fc432805b29be059c34589070d4a19bc026806d03da054415b81591971013601f868b15fa02642a2804c813300fc9a9868b0d4a19bc9968df5063200dc13b80df1ef61f9c7c0407fa4c600fa02dc03f00fe498c02d4097807e011c153405b8446016a03fc03f0666) (ReplayFast.packedGroup 6 0x2b6021802f0632007c02881ab01be0c5c0568003262e027ea4e809e815b06ac06f810f013e527498b8f6e8087022401a8319003e01440d580df1d62010c11b4089806a0c6400f80510356037c18b804d011211b40568ead1d4a15bc75881070a1e3a84031949d262d01a675680bb0f0615d4759829f039e01a475440bb9d5a3ac42878eb50efe3acc03f829f1d2a3aa2056c319011200d430a809b004b02b418c8024815b029c9b9857500ea0e92044c035009a00bc18c801f00a206ac06f8ea70112026e18b945508be515a044c02f0632014406f803515c615bc0014035805e0c6400f80510356037c18b80b1006a02240548f6f2422487430a8f711efa0a847524089816209a418c801f00a200bc01a85eb0356037c18b86ab019a0d6c0b482b30ffa034420a940b11364a2404180e307ba05bc9278339011100d6056850709d614ba017c02f00a2007c18c809b0ade00d204dc0b1015a141c29785290a2e19aca49934c806b00d40178319003e01440d580df0d12026c11b8eb101220c1c1438025016f0c14227409b805e0c6400f80510356037c130809b013e010a059c61d02e1027e7eb810f02063d6204dc02f0632007c02881ab01be0c5ca4e902d01360f1c22f830702ba027c7ae810f1ec9027e0dc8359035205640ce8f6c813700bc18c801f00a206ac06f80439d4a117c1838247047e2c7a01ac02f0632007c02881ab062e021401a80650086117ca2a4043805e019418c8051003e06ac06f831705f2010c04d80ed163e2e7c05982b3020e027c23340b386322e7c7ca82f31f621dd47d7809f8e9a2ea204dc31900a2007c0d58085006a0c5c59a8ba117f202ec11c848f0229019618c8051003e06ac042803501be0c5c05380b717f220345fb40438632014400f81ab005e021401a80df1eb2019411b4035816202b4283852f03b614a2017c319003e01440d580df006a0134021802f016501a674a8eae805f007c18b831900a2037c0d58035009a010c0178575013601a404f40bb8aea0e9204fc6891d660a6c754814b1d2a1b8a04dc575062e026c759829b1d523a5402a409ba8aa154c26e8ab8805f013418c801f00a206ac06f87830efe016c0178eb11d6a143c75684e70d51016e05382371d61010e04d8035009a0c6400f80510356037c18b81a500b6117c11b80430f061aa4758862503c6027c012827b0f6e071a021c03508be013418c801f00a206ac06f80bb0086068c75940bb803e00d422f823700a20c640d5804d00b6026c06f8317018602ec31281a30caa1fd47db40bb84f61c3c03680ba813700d40268319003e01440d580df062e026c22f856f016d030e75582a51d6502ee7cd82a51f5102de11b86a91d621894a2b870f1eb23e9c076806d0319026e04d8035009a0c6400f80510356037c1838247047e13945918159164a0a041e080b30aea1aa41e38623165a06340b68b308167029c11b8202813700d40268319003e01440d580df062e016c18382331d4a15d4034d45500cb062c354405b8632037c752845f008608047b9404d811e024c22f8306806b0c6400f80510356037c18b80b1006a0c1c0b480b7067e10f4076804d0532016c074857d0c1a21944b693d90865016e159826705ea146ca4d88a6809b0c640b4833f00a202dc05880ed003e06ac088884312da4f64422889d0a4201342194035834a023c46880a91d4a0cfca2a803480a310940288307240a4a9c0588051060e4e94032405180a24a9c05480b1003e0c6418b81a500b603b4034809b011e14bc28b845d0a4d026e0058111022e02e42ad94ed1ffe048c0b08fd680d302c418c8843108a25b444e93d9086606c411a405b834a014495380a90162002c0ff8319043a00cc0e880b30326075c19f8589011e1054140805a80a3014495380b080a310949538051060e4e949028065863205a400b85ef101a03ca028d2a700160c6411f803304a9007e0328051060e01a418c85410a0a1714159808f08d61ff421f809b0016162c0fa80ed047e220c054887310ee15ec44e941d108e225c45583cd04ce105416583210646044414282b10556499c36a80c301760a0c00f409b8a8203d428e841b01e2091c043c12f04ce0af4188405180d20c6403281690a8214142bd82b304ce105423587fd010e03d428e940b03e6226c94485af1df6026c028858a810f11ac3fe857b0a0a0c642a083170016109400494290b16054499785af02720fb41f94069862e02c403492a716a901a60ff808700d20c1a043c3170632311c06281ff01622fcc10a823917664a949d08447190a327c995866718fe099c09a83b7010d01a6123806883b7106c07681110412210c31985bc80cb0c64953928325ba19bc12981db060e187c012815100ca097c12e880d1a5d097e062880d18d50976204880d198d01960328d31081233220edc5f50632091c12e8c311a6234ec04781db07ae19ea12ec2470bea0c644068c6b185e0df46974253a54e2e34953880d171501a610a830706320c5c03480df016208cc2ba83c70d52188c08a825d195a32845ad8c4d02b21d340708366842b0c6418b806901be02c422f82011ee6010c752809317e608dc2b78f7884031fcc3ee87e91efa00149d68f80822b04541008306822b069418c831700d2037c05882330aea097435481590c46057c7ae81150429))) (q (q (ReplayFast.packedGroup 6 0x13ca01ac319003e0094199802d003600a401e83dd005e16ca014c02d005e006c00b80250666007c18c8029007e00d401ec56928c900d618c801f0162005c012801b005e00f40168317066600d49e9828d00f20a3ca5f8ae303320bec2b8878101265354782403580821e9c01a40418a9603341f540358832010407180350b6d010621b8348807f02c401e84190ff619e49d28c97238e04b405c803f079e137c1a792e90a9500fe19985ee807b0ccc2f58679084a4e9410c87b70bde389a014c02d005e00941998319062e002c0a1802903e6074c6f8819b1c2e042493d8d928053006c9d1802d002e009420c87fb01620c6401e854b005210dc263403d801600b40178017004a10643fd80b1062e00f40e985b7086e0c7c1db9289283a224444d88a70556502c07e8342807b02c42f28319003e009400b841901621fec01780c50592226c94488a310da49942cc866d0416227c44a802d0036087c041833b03121d1401e809303460ac2017c02f005b17dc00b4029868210ca010c1c1002d006e00f80290cf2325c18c8029004a007c00b812d003614dc2e98267016210648e380b92816227c3d3850880370c6401480250666007c0058317007e048c0b0801b005a109419986790432002c46582c50bde1edc318925120be061c762401b8052002c0128333062e00fc0b0801b02460c64212801f0cf208640588043008211448e388cb037e4944010803307c500862b880ed047e3aec6d98fc700420b640db875511c63f641028502808707ec0124041809a03b411f8fd0807f04b418c8029084a0094199801f0cf2086400580b102ae051c02181f1008200fc026843d047e0364a2e8150809b14a419f8148807f00a402180250666007c2b88319084a19e410c800b062e515401f833f01b2046a01fc0290b6a04b40ab814700860104012833303e202c4076823f007d010601283330052007c0f884750b0e0c6421286790432002c05883e31ffe06fc0198059087a03b411f804d010a0d744268075039a3f4c7e68fcf1faa05ac373804104b61c4c46991a10491013611f84750ae251740a886190115010e014800b004a0ccc00f8319014e00b4021877f0f0207c402683e31ffe00cc298823f1dd63bcc1118eee809b3c7c78d81a704463c742d18f16808700b4053812d063200a40128333003e19e400581f7002e02c40f8804307c600cc21e80ed047e07340b58d6101f5010e79088051e4644441254029802e17dc014802f804a005c1338319038100a60148017004a106419980b1003e0c6401794650006010c772895923fa029c0ad900f023e01aa01ac0c50069010e08580430a0e00d42974043811e174c2ac8035a8164fd49d9402f805200941998017003e0c642b88781014e00b47728d4524764894035871f1db100b604980910a6d00a60148016804b009401680a9005e0844012802d015200bc005855f047e11fa017c80d002d0096012801f21e200b61068016804b005c0588319004a02a428d85350afa4ecc159886512da22942b293d90b0a111c3488efb2326116c2d84025802e0834995844706b6110c1274017803e0c640128017038602a4878802e802f0c6400f80250a8e149c058833304ce1054016940b113e22b400b802f274a23ec12b85ef25c900be18c801f02ee009200bc319003e151c20a852704ce02c4012802d2816228c436889b12da005c01785c7299618cc1c78172805f149c18c854704ce0ccc040402d817203148e385c6804b151c29380b10aae023c012800b091203b411f80a90386099c20a8965022220dca0540258aae171c11780c501e2106c043401f804a014418c801f015205a41178029901a084200fc025003e0c6401480b10382493c3d3820c805300940588051003e0c642e385470a4e070c12b811d0566099c18381770195009601284470632007c02881ab01be0c5c34594df28ce00b42b78acb0d5219bc01480350086099402683c708be0c1c017824700be3e043db92b302b2007411d94c880bf1e6c182842102b2067ca909116809b08dc0488307265602da021c3170632007c02880df004a06ac016856f159619bc0148035088e010c11b809100063de4183846d26563e9c90e823d245d010e18b8319003e014406f8025035600b42b78acb0cde00a401a832b29be2bf41e3845f060e010c0e2810f0372508c001897f1ec9010e7b7846d003a4c5c981870904761084166403583563a94758823708be0c1c123802f81d22cd45a082b3016a4bb2014c0250ade0cac00f831900a2037c0d5802d088e1a2ca3394df15fa07e418b804d1d6208dc1e3845f005e3a9c2368ead00d2143c755806308a600a2017c025003e15bc18c805101be06ac016804d1d6208dc22f83c71d4a1aa41958acb088e1a2ca3394df15fa0c5c01780c32846139c05d402f888e07e42298da5024e3aa4206829b01d64f34759907b0d6e11ba016c56f29be167c223868b28ce2b2c354863f0cde07741858307014e4dcc04e83c709e21374016823b00aa05643ba87b7003a1bf402f832f0742025c0dd8f5f1eca3d9c7b08f691ec60a941ab4025863200bc01a80890086026c04f80650166046c0128614813f15bc01a4043806a15bc0178319003e01440d580df062e010c056809f021e00742368f6e813f000c04f8279177a1be47d687e51f65) (ReplayFast.packedGroup 6 0x2742a440138066009418580c705ca004c06885db020602e405b812908fa11ec00786b525c200f40a2801704fd00f61838057060e024402d803d00c901467eb80dd0255004e02880fd00250146012830b018e02dc0b1847d08f604dc007823b09a61ae435a81df00a21f2c97082590159004e04e8033004a031c03e8013047614ea03ed19b09a607e406187908027077c063802505ca07641b7809d00fa0c2c00986b5276253040564013813a4c2c009800f09a607e4061865701465254056407d8616031c1728d6301ce01f497086c10d6a119498586570186134a019c0250616031c172812f009e41ac0d7852326161ae435a8465298202740468033267a030c9d8819d03be07641b780ad03ca039a056c30502fe02b2019c0c726160c2c17281f9080a07dc1fb81fd033a0dac03e81df01ce0c14019408d818e4c2c17280d10ba207e420281f707ee39140fe837100fa0f8c11581190067382c06e8e8a804b48ac03f85db011a00cc00589530162042c77d81df024a522c00b8024824b3bec0bf410b818e18ba019c0c700fe176ca9d801700c601fc2ed808d0162254c0198161033a05940168025289900ce03f85db02a2031c490846512a602349c1809d021602c4265802d024a00aca45803282cb01fc2ed808d02fe02c20b0c5db018e05ec317415f85c61e120adc09f154d017e01581b500bd05661f380191dd1055e103810d1d5d055677781539de6081c776405b8356016a0a6cf1b1e32081c78f4043829a010a036c06d037a0894776414d829a06f4111912c829b449c1039122818f031c071414b8ef20e420a4c2370111051e0598143860e03640688162827f13a4387406580ca3b4a01ec289007904e610b82071da502b68b380ad22f904d61f3823107c904be06380b720d5020600c808080c30184183412784a2091c052411f805a009477d8124823b0474012915722fa088c8ba411d823a4282057c0af023e088c0de9162823f45041039150823b42bc11190b8815f45bc057915c81ff457c8b881cf2291021e07f824d023d00de01b8087006e047479581bd1e6904963dd8104823f08e45d1411d806e083c112913c820b0ea4121823916f1037600b80dc80f307540f78101020a3acc753829b1d51002603c800882370e94004405180a20022041c083001104660e580088227044c0044117a492002208ad2210011042e0c1800880ab0154004410782ea0022081cbc3001103f60a58008800f001c00440fb8302002201cc039001103d696e8008802b005400440bd817a0022079d28b001103c69ce800881df4cb400440eda5560022075cab9001103a6578800881c74a0c00440e18d0e002206cc6250011035e311800881a3187c00440cd8c3a0022065c6890011031e3378008818b18a400440c38d160022060c6a7001102ee3508008817319cc00440b78ce2002205ac6a9001102cea728008816302c40598f4104463d2a059c23d044a45c2058d1531e6206d48a440ad840e085c7a040a98ade002204fd2a70011027619580088137207400440978856002204ac88507b635ea045c50f0a263eaa044c17901ad021e10d81ed02a63c9a004c0090181020e31482a680634a9c01882ed02d100c6054800b002e1132005c00b00620302040c3e700c501e6338859c80eb453c3a4916c80df01bc84c4037806e450c7948213227500de03a803703d6456203acf3303923ce202ec05d023101be77781eb214901b6775820f212d01ae0aa83e680d33bac1118ef280cb3b5c1038ed080c70194031822504463c7a032d1251e3608f489740639e2e06d4893405f844a427202cc14f02be090481740518d1601fc04c94a900b25032026c2171ddd011e0be8125012d00ae0158eee807b00f423d86f70e1e1bcc37d8407012208dc79f8f3d0726000c40280c7068a2d9201ec1a50ade01aa00dc01b1e8d00d6026867100a20c1c01a8251008e1a7c0538179046e00f2023c04d0ade017a01ac051008e00d49a98159154d00d60ac8035009a19c402883070cde018c14a822721361a7c84c823701ad018e01a804d0ce20144183866f00c61a7c113909b0e1e02447784063a6a601343388051060e19bc0488063014e3baa031c47d111e41ac38787851fae0116184949c806b0564026867101ae013433780470ce200d4028830700da3424048947b018e011202fc6a9009901660ba847b23ea1bdc9e4405196de0136023863d015205640b240418082013484e81bd214d01361118207212d011e339842903660302021d12f224a073c8954041a14a42640e790aa807f0a9c2af403d81223bba01acb7300da2dc2019c237005f305440a8c30805b09d40a8402ba15608f484c4021817e0082014c7bf0f76038467c402581de09340a6402192a60eb200fc307012a029c00f80211e52144c79740218a22145479e401f860e0254053801f1d62143c756401f814e0c1c04a8eb480373cec2898eb2802f0024a72801e801302c418c800905660082004c02d005e006c01283330162007c18c802907ba3bec01e80170cf200249d28c97027e0544019802b0f6e17bc0df80ed01263fc40378f06802f00d418b8319003e005c0128333003600a477d803d07ba00bc058803f0b1e03b40238569000604340878ebd064e3a9a01fc269019a1fec33680c5043e3e1c1938fe3020e)) (q (ReplayFast.packedGroup 6 0x6c3ec87e5004e3f24050812123a1009e225839d090208b47a7928d292d006e78f8f37073a120477185c11e95001600381f90026005c00480cd001e09fc22c808f0022112c05480c7004a0ca40008045075e0b5c3c28005003602cc01f4005802e09fc00780a9001203343ec87e505520194002401f8026005c00380c7001e09fc22c808f004a002406680111d2a007a012c05d07ce1edca1e401f808a112c0fc80a906520ebc00082d7086a01e2008c05d07ca1f2478f87d91e49003e00484db00650026063800f001202cc14a40098152031c00782e50082004c053805d002e002401280510022007c1cf827f016605240ea401f800e004c05380a9002e01447f4805d0022030c2f9801f0c9e2584a2440258152002400380c7001e0b94020801700263a542ec801f045609fa007c0410026029c02e8017000e02a4007800900fe018c74a85d9003f0f942258134801f010400980a70152005c00785d90e324a5422c80b3006d003e0208013014e017400b80070152059c1f283e7089606547f4805b23f208c442794910dd209fc04880b3007e007c18d82df05aa003a010d2930f6d003e0098007001646a406180a906520b343218d751afa02ec28780c71ade012c01540078166005c0168007007a02a4007877904fe522c74a89610235005602980d2801f005403a801307ce109c1f280f5018e001c010803d019602a43bc80c1013a18fc322802500d6009c0078191299201fa013c0750042004c1f283e70152001c04e80cb018218fc32280250ef2027c01e8291008609fa012c42704e60d84169807324b60cb200ac01307ce0f941d9809f005a03d406385f500420c1c09691a706be0a4400a813b02a2033401a80e2802b027c003803d002601bc3bc8042800f004c01e80cb01520094014800701da005408b80eb01725274816815d004d00a600b827f005202a401084d5002e01d401e801300922a9c018809707ce0b6c0734049807a00a4054802109aa005c0098075291605141f38271243e1e12014c0a9004a136c02b402581ea02a4012802100260c1c01e9295008200a42ec8039802e00de0a480911e821f4479f402980420094980803d002e02a40098307009200e40144025802e01d401e80a9002600dc03b80810072009203bc0a90012031c00b8013060e47d414481ac806f00f406580a9027a00dc05e847c806f02a4a4e80ea804300f406580a90d6a1db403b803700f6125c02080bd004101ee04c8113008101de3b686b5007a02a4a3a8491293a031c241403781961c5c38c854f0aa649ac327949d00ee4084020803680eb005c18d406f9752206c5d1406d85361f6488a85ab221d00f600994550152029c01e80f4804f132c0134069819e02aa033c401028201d2032c71d0f99017e99a822080bb004c00b845907ae09fa02dc01308b1014e047815880a303241f28010809f40740678458809b23144224045812a0d5442582991c69010e55381448083004c085403789ea00da01fc017011100f626e811a804304f40b18098800b0084002403980622a9a015c3f90a7e0dc200cc4dd01ae03342fa80390ada004c00c8151024647f403880831ee6422c84480e92022411408085c1029e00ac0b581e8807315b401680c3007a00e4093403d80260c1c04180ee805b004c0ad402b8aee04c409991f11645008e5eb880d17a9008601092331d71004e05480130169008608681091e81004e06880c5019602a401180fd0296008c07180b30026005c0d280c50286121406881510152008401680d90bea047c05887230f92126c77d807b00ba041442e85770d0220543b0876f0b860294419823912d60f245d84023816600cc05480130042031406c807f026e41ac011802b036a055a015c10f021a3aca011c0a90042004c011922f1e75008e01080c50046085c3f28f3e80471f948ae40138042034401680c501b206940548023005202cc14a802b0025008e0a380a9004a254401180b30152036c7eb403b81fa1552014c06d00dd00860548017018a00840598148804303f406881e7002e05440f180c501b202cc09f8021005252243e683810076010408f80fe807752241c080338ef20152014c36f21ae430c08a402181b202cc09f80d103ce005c0a881dd005a03143db80330076008487d811d0fd200a4899403381b21edc059813f03ce031405f80550ef200ca01dd05b0fd21f748ba403380861fa4057402b82a6083c0da90a6804b00ac02f80688027429402690aa80230534008912b036a44b2008c217041e44ba004c0c7004a004c01980e1032e063c004803b0172027407d801101d100ee01f8025061600cc2ed80c70026065c0c78009007a065406882e5008a013c122803a809f021c0aa4045832a03441728017154e49f41ce8144807f009418580330bb6031c0098197031e002401e8093007d00268fa81290e5e014c03380d5001100fe012803300260344063812d05ca024401f8045155213bc40a8ac1048a2b12022c0f308b100f6032803d2066083c81a4033818e18bc01980c7004a004c185804f1df600b402d847d008a014202dc0b70135013e04e8013030a031c012812f20d6032c008c04f0a464c2c0fe86b90021002697180088067031c012803300af03f4065854e807b019409c81b5206100ce7a6892102c60ffc0788465016e) (q (ReplayFast.packedGroup 4 0x4c00383e508920f9c00280f9013e02a413f800900fe002c02182ff06be01843cc400b86060002004c0f9002e004c08383030085001e000800501f2000c00b8013013e2a9c003827f00020c0ca45400781ea004c18380010006005c00280f9013e037c0038aa701ee031c05480a709d24dcc2da836f256600741818297005d001e0098aa7018e005400c80a6800b00043b780cb015200ea001c013060e03d406380010ede02a41b980030aa6136c0c8871923f64a5401c4003802603d41b98307018e00043b780a901ee005c02a84db23f617e401b400181ea005c18d8013002e1164007800900ba02a400380c7001600148fe882109d200043c282e105ba0b5c3ad8003287607849e3948905160684034400388b209fc005800307ca008480e836f00d1000e00581f9089608a43d681a100d6013c02c4001801e001400484e9002202a400380c70026002c8fe8821002e09fc066805d03f2413c3ba93c5007e019c02387d907ca0f9c201844b084e00040358065001a01b404580028023001c0058013016646a2002c01704fe004c22c808f001e002406680a9000e031c0fc801108960094194800502be4b343908044800b001c0fc8013002e0024066800f04fe11640478011089602a4063802506520004213815100ba002c00f807f000a) (ReplayFast.packedGroup 2 0x166000418a8013060e03d406385f500021dbc06580a9002e001407280f9013e2a9c06f80070766000c04280a723fa1abc06680710a9e054427f805f06ee06346c68d891eee3db408880230cc615dc2df804c8007000407a8003002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32051 : (runProg 6 (evenMask 217) (s32051,get4 s32051 0) p32051).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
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
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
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
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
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
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [12] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 57] [60] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 18] [12] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [12] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h60 h64 h72 h80 h84 h88 h103 h120 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32051 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u109 (R u93 Z3150 93) 109),Z7146,(R u1 Z3 1)⟩,⟨Z682,(R Z4292 u84 84),Z682,Z682⟩,⟨(R u93 Z1492 93),(R Z5345 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u60 Z2250 60),(R Z6322 u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨(R u65 Z130 65),Z3493,(R Z7417 u80 80),(R u65 Z130 65)⟩,⟨Z941,(R Z4619 u127 127),Z941,Z941⟩,⟨Z1762,Z5516,Z1762,Z1762⟩,⟨(R u45 Z2394 45),Z6640,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u8 Z357 8),Z3710,Z7559,(R u8 Z357 8)⟩,⟨(R u88 Z1179 88),(R Z5019 u126 126),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5716 u127 127),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2576 49),Z6799,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z544,Z4086,Z7846,Z544⟩,⟨Z1374,(R Z5155 u126 126),Z1374,Z1374⟩,⟨(R u109 Z2122 109),Z6020,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 (R u88 Z2882 88) 120),(R Z6943 u80 80),(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3317,Z7207,(R u65 Z28 65)⟩,⟨Z746,(R Z4362 u126 126),Z746,Z746⟩,⟨(R u93 Z1527 93),(R Z5376 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2277,Z6372,Z2277,Z2277⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3531,(R Z7450 u80 80),(R (R Z190 u72 72) u84 84)⟩,⟨Z999,(R (R Z4730 u126 126) u127 127),Z999,Z999⟩,⟨Z1820,(R Z5558 u127 127),Z1820,Z1820⟩,⟨(R Z2482 u128 128),Z6713,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u65 Z434 65),Z3758,Z7630,(R u65 Z434 65)⟩,⟨(R u29 Z1260 29),Z5058,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1956,Z5774,Z1956,Z1956⟩,⟨(R u113 Z2614 113),Z6834,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z563,Z4134,Z563,Z563⟩,⟨Z1396,(R Z5194 u84 84),Z1396,Z1396⟩,⟨Z2176,Z6074,Z2176,Z2176⟩,⟨Z2952,Z6986,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3359,(R Z7293 u80 80),(R u1 Z45 1)⟩,⟨Z783,(R Z4510 u127 127),Z783,Z783⟩,⟨(R u29 Z1569 29),(R (R Z5411 u84 84) u127 127),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2315 109),Z6504,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z257,Z3591,(R Z7486 u80 80),Z257⟩,⟨Z1095,(R Z4939 u84 84),Z1095,Z1095⟩,⟨Z1836,(R Z5616 u127 127),Z1836,Z1836⟩,⟨(R u113 Z2512 113),Z6737,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z488,Z3816,Z7738,Z488⟩,⟨Z1322,(R (R Z5086 u84 84) u126 126),Z1322,Z1322⟩,⟨(R u103 Z2004 103),(R Z5842 u127 127),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u113 Z2720 113),Z6861,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z580,(R Z4187 u127 127),Z580,Z580⟩,⟨Z1421,Z5253,Z1421,Z1421⟩,⟨Z2209,Z6152,Z2209,Z2209⟩,⟨Z3015,Z7029,Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3434,Z7390,(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4553,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5471 u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2333 45),Z6572,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z298,Z3644,Z7526,Z298⟩,⟨(R u88 Z1136 88),Z4981,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1855,Z5663,Z1855,Z1855⟩,⟨(R u49 Z2529 49),Z6772,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z509,Z3875,Z7776,Z509⟩,⟨Z1348,Z5118,Z1348,Z1348⟩,⟨(R u8 Z2048 8),(R Z5972 u80 80),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2787,Z6907,Z2787,Z2787⟩⟩,⟨⟨Z605,(R Z4247 u126 126),Z605,Z605⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5301 u126 126),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2230,(R Z6234 u80 80),Z2230,Z2230⟩,⟨(R u60 Z3061 60),Z7082,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u64 Z3216 64),(R Z7173 u80 80),(R u1 Z11 1)⟩,⟨Z695,(R (R Z4310 u84 84) u127 127),Z695,Z695⟩,⟨(R u93 Z1497 93),(R Z5353 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u60 Z2256 60),(R Z6336 u80 80),(R u60 Z2256 60),(R u60 Z2256 60)⟩⟩,⟨⟨(R u8 Z147 8),Z3500,(R Z7435 u80 80),(R u8 Z147 8)⟩,⟨Z960,(R Z4667 u126 126),Z960,Z960⟩,⟨(R Z1788 u39 39),Z5527,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6660,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u8 Z364 8),Z3718,Z7586,(R u8 Z364 8)⟩,⟨(R u88 Z1184 88),(R Z5028 u127 127),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5736 u126 126),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2586 49),Z6807,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z548,Z4099,Z548,Z548⟩,⟨Z1383,Z5160,Z1383,Z1383⟩,⟨Z2150,(R Z6041 u80 80),Z2150,Z2150⟩,⟨(R u49 Z2895 49),Z6949,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3323,Z7220,(R u65 Z32 65)⟩,⟨Z767,(R Z4418 u127 127),Z767,Z767⟩,⟨(R u93 Z1532 93),(R Z5383 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2286,Z6408,Z2286,Z2286⟩⟩,⟨⟨Z194,Z3539,(R Z7459 u80 80),Z194⟩,⟨Z1009,(R Z4905 u84 84),Z1009,Z1009⟩,⟨Z1824,(R Z5579 u126 126),Z1824,Z1824⟩,⟨(R (R Z2486 u80 80) u128 128),Z6718,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R u65 Z447 65),Z3765,Z7692,(R u65 Z447 65)⟩,⟨(R u93 Z1281 93),Z5064,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1963,(R Z5782 u127 127),Z1963,Z1963⟩,⟨Z2626,Z6840,Z2626,Z2626⟩⟩,⟨⟨Z567,Z4147,Z567,Z567⟩,⟨Z1408,(R (R Z5206 u84 84) u126 126),Z1408,Z1408⟩,⟨Z2182,Z6084,Z2182,Z2182⟩,⟨(R u60 Z2962 60),Z6995,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3397,(R Z7299 u80 80),(R u65 Z65 65)⟩,⟨Z789,Z4519,Z789,Z789⟩,⟨(R u93 Z1590 93),Z5425,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2319 109),Z6516,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u8 Z263 8),Z3596,Z7494,(R u8 Z263 8)⟩,⟨(R Z1116 u24 24),(R Z4945 u84 84),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1840,(R Z5624 u127 127),Z1840,Z1840⟩,⟨(R u113 Z2516 113),Z6748,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z496,Z3821,Z7746,Z496⟩,⟨Z1329,Z5092,Z1329,Z1329⟩,⟨(R u103 Z2016 103),(R Z5855 u126 126),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2743,Z6871,Z2743,Z2743⟩⟩,⟨⟨Z584,Z4198,Z584,Z584⟩,⟨Z1425,(R Z5267 u127 127),Z1425,Z1425⟩,⟨Z2214,(R Z6174 u80 80),Z2214,Z2214⟩,⟨(R (R Z3048 u124 124) u127 127),Z7054,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3454,(R Z7402 u80 80),(R u1 Z102 1)⟩,⟨Z895,Z4567,Z895,Z895⟩,⟨Z1723,Z5476,Z1723,Z1723⟩,⟨(R u45 Z2337 45),Z6588,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u8 Z303 8),Z3651,Z7540,(R u8 Z303 8)⟩,⟨Z1146,Z4991,Z1146,Z1146⟩,⟨Z1859,(R Z5671 u127 127),Z1859,Z1859⟩,⟨(R u113 Z2549 113),(R Z6782 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z518,Z3881,Z7797,Z518⟩,⟨Z1354,Z5132,Z1354,Z1354⟩,⟨(R u120 (R u103 Z2059 103) 120),Z5980,(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨(R (R Z2810 u39 39) u56 56),Z6912,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4256 u84 84),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1469 29),(R (R Z5312 u126 126) u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2236,Z6272,Z2236,Z2236⟩,⟨(R u64 (R u60 Z3065 60) 64),Z7087,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 Z3268 64),(R Z7191 u80 80),(R u65 Z20 65)⟩,⟨(R Z718 u80 80),Z4318,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1502 29),(R (R Z5362 u84 84) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u60 Z2261 60),(R Z6342 u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨(R u8 Z159 8),Z3508,(R Z7439 u80 80),(R u8 Z159 8)⟩,⟨(R Z985 u84 84),(R Z4690 u127 127),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u103 Z1797 103),(R Z5540 u126 126),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6676,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R (R u8 Z374 8) u24 24),Z3725,Z7597,(R (R u8 Z374 8) u24 24)⟩,⟨Z1200,(R Z5041 u127 127),Z1200,Z1200⟩,⟨Z1937,(R Z5746 u127 127),Z1937,Z1937⟩,⟨(R u49 Z2590 49),Z6813,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z555,(R Z4118 u127 127),Z555,Z555⟩,⟨Z1388,(R Z5176 u126 126),Z1388,Z1388⟩,⟨Z2157,Z6047,Z2157,Z2157⟩,⟨(R u113 Z2927 113),Z6957,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3328,Z7257,(R u1 Z37 1)⟩,⟨(R Z773 u80 80),Z4434,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z5389 u84 84) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2294 u124 124),Z6420,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3570,(R Z7466 u80 80),(R u65 Z227 65)⟩,⟨(R Z1015 u24 24),Z4916,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1828,Z5601,Z1828,Z1828⟩,⟨(R u49 Z2493 49),Z6723,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z472,Z3774,Z7707,Z472⟩,⟨Z1304,(R Z5072 u127 127),Z1304,Z1304⟩,⟨Z1969,(R Z5801 u127 127),Z1969,Z1969⟩,⟨(R u60 Z2648 60),Z6846,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z571,Z4155,Z571,Z571⟩,⟨Z1412,Z5224,Z1412,Z1412⟩,⟨Z2186,(R Z6110 u80 80),Z2186,Z2186⟩,⟨(R (R Z2995 u124 124) u126 126),Z7012,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3417,Z7310,(R u65 Z69 65)⟩,⟨(R u8 Z794 8),Z4531,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u88 Z1637 88),Z5438,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u109 Z2323 109),Z6536,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z283,Z3620,Z7512,Z283⟩,⟨(R Z1121 u24 24),Z4952,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1847,(R Z5641 u126 126),Z1847,Z1847⟩,⟨(R u113 Z2521 113),Z6755,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z500,Z3830,Z7756,Z500⟩,⟨Z1335,(R Z5101 u127 127),Z1335,Z1335⟩,⟨(R u103 Z2025 103),Z5954,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R Z2756 u56 56),(R Z6886 u80 80),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z590,Z4207,Z590,Z590⟩,⟨(R u60 Z1429 60),(R Z5276 u127 127),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2219,Z6200,Z2219,Z2219⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z7071 u80 80),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3460,(R Z7406 u80 80),(R u65 Z116 65)⟩,⟨Z926,Z4594,Z926,Z926⟩,⟨Z1736,Z5494,Z1736,Z1736⟩,⟨(R u109 Z2357 109),Z6606,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u103 Z341 103),Z3658,Z7544,(R u103 Z341 103)⟩,⟨Z1166,Z5002,Z1166,Z1166⟩,⟨Z1864,Z5693,Z1864,Z1864⟩,⟨(R u113 Z2553 113),(R Z6786 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z533,Z4051,Z7806,Z533⟩,⟨Z1358,Z5139,Z1358,Z1358⟩,⟨(R u120 Z2068 120),Z5996,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2867 120),(R Z6933 u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4266 u84 84),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1483 29),(R Z5330 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2240,(R Z6297 u80 80),Z2240,Z2240⟩,⟨(R u64 (R u60 Z3069 60) 64),Z7092,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 (R u60 Z3276 60) 64),(R Z7200 u80 80),(R u65 Z24 65)⟩,⟨Z722,Z4334,Z722,Z722⟩,⟨(R u29 Z1507 29),(R (R Z5371 u84 84) u126 126),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2270,Z6351,Z2270,Z2270⟩⟩,⟨⟨Z176,Z3514,(R Z7445 u80 80),Z176⟩,⟨Z992,(R Z4704 u126 126),Z992,Z992⟩,⟨(R u103 Z1809 103),Z5546,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u64 Z2454 64),Z6692,(R u64 Z2454 64),(R u64 Z2454 64)⟩⟩,⟨⟨(R (R u8 Z379 8) u24 24),Z3737,Z7618,(R (R u8 Z379 8) u24 24)⟩,⟨(R u120 (R u88 Z1242 88) 120),(R Z5049 u126 126),(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1946,(R Z5760 u127 127),Z1946,Z1946⟩,⟨(R u113 Z2604 113),Z6830,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z559,(R Z4126 u84 84),Z559,Z559⟩,⟨Z1392,(R Z5185 u126 126),Z1392,Z1392⟩,⟨Z2171,Z6064,Z2171,Z2171⟩,⟨Z2942,Z6969,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3339,Z7280,(R u1 Z41 1)⟩,⟨(R u8 Z779 8),(R Z4466 u127 127),(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u29 Z1565 29),(R Z5403 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2307 45),Z6436,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z247,Z3577,(R Z7476 u80 80),Z247⟩,⟨(R u93 Z1076 93),Z4926,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1832,Z5610,Z1832,Z1832⟩,⟨(R u113 Z2508 113),Z6729,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z481,Z3800,Z7725,Z481⟩,⟨Z1311,(R Z5077 u84 84),Z1311,Z1311⟩,⟨Z1973,(R Z5810 u127 127),Z1973,Z1973⟩,⟨(R (R Z2678 u84 84) u124 124),Z6856,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z576,(R Z4182 u126 126),Z576,Z576⟩,⟨Z1416,Z5237,Z1416,Z1416⟩,⟨Z2197,Z6132,Z2197,Z2197⟩,⟨Z2999,Z7019,Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z88,Z3425,Z7318,Z88⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4547 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5464,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2329,Z6552,Z2329,Z2329⟩⟩,⟨⟨(R Z294 u72 72),Z3637,Z7522,(R Z294 u72 72)⟩,⟨(R u88 Z1132 88),Z4974,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1851,Z5653,Z1851,Z1851⟩,⟨(R u49 Z2525 49),Z6759,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z504,Z3861,Z7769,Z504⟩,⟨Z1344,Z5110,Z1344,Z1344⟩,⟨(R u103 Z2029 103),Z5964,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u120 Z2772 120),Z6893,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z595,Z4231,Z595,Z595⟩,⟨Z1440,Z5293,Z1440,Z1440⟩,⟨Z2223,Z6212,Z2223,Z2223⟩,⟨(R u64 (R u60 Z3057 60) 64),(R Z7075 u80 80),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3465,(R Z7412 u80 80),(R u65 Z126 65)⟩,⟨(R Z932 u84 84),(R Z4614 u126 126),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1755,(R Z5502 u127 127),Z1755,Z1755⟩,⟨(R u109 Z2364 109),Z6620,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u103 Z346 103),Z3675,Z7549,(R u103 Z346 103)⟩,⟨(R Z1172 u24 24),(R Z5011 u127 127),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1868,(R (R Z5707 u126 126) u127 127),Z1868,Z1868⟩,⟨(R u113 Z2557 113),(R Z6791 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z539,Z4079,Z7825,Z539⟩,⟨Z1363,(R Z5147 u127 127),Z1363,Z1363⟩,⟨(R u109 Z2110 109),Z6006,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 (R u88 Z2873 88) 120),(R Z6938 u80 80),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4276 u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1488 93),(R (R Z5339 u84 84) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u60 Z2245 60),(R Z6312 u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3076 60),Z7105,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u109 (R u93 Z3151 93) 109),Z7150,(R u1 Z5 1)⟩,⟨Z692,(R Z4294 u84 84),Z692,Z692⟩,⟨(R u93 Z1493 93),(R Z5347 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2251,(R Z6326 u80 80),Z2251,Z2251⟩⟩,⟨⟨Z139,Z3495,(R Z7418 u80 80),Z139⟩,⟨Z942,(R Z4620 u127 127),Z942,Z942⟩,⟨Z1763,(R Z5519 u126 126),Z1763,Z1763⟩,⟨(R u45 Z2395 45),Z6644,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u8 Z358 8),Z3712,Z7564,(R u8 Z358 8)⟩,⟨(R u88 Z1180 88),(R Z5020 u127 127),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u109 Z1905 109),(R Z5723 u126 126),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2577 49),Z6800,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z545,Z4087,Z545,Z545⟩,⟨Z1380,(R Z5156 u127 127),Z1380,Z1380⟩,⟨(R u109 Z2128 109),Z6024,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u120 (R u88 Z2885 88) 120),(R Z6944 u80 80),(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3318,Z7208,(R u65 Z29 65)⟩,⟨Z747,(R Z4366 u127 127),Z747,Z747⟩,⟨(R u93 Z1528 93),(R Z5377 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2279,Z6378,Z2279,Z2279⟩⟩,⟨⟨(R Z191 u84 84),Z3533,(R Z7451 u80 80),(R Z191 u84 84)⟩,⟨Z1003,(R (R Z4731 u126 126) u127 127),Z1003,Z1003⟩,⟨Z1821,Z5567,Z1821,Z1821⟩,⟨(R Z2483 u80 80),Z6714,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u65 Z440 65),Z3759,Z7688,(R u65 Z440 65)⟩,⟨(R u29 Z1261 29),Z5060,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1957,(R Z5777 u126 126),Z1957,Z1957⟩,⟨(R u113 Z2615 113),Z6836,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z564,Z4138,Z564,Z564⟩,⟨Z1403,(R Z5197 u84 84),Z1403,Z1403⟩,⟨Z2177,Z6076,Z2177,Z2177⟩,⟨Z2953,Z6987,Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3392,(R Z7294 u80 80),(R u65 Z62 65)⟩,⟨(R u8 Z785 8),(R Z4511 u127 127),(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u93 Z1580 93),(R (R (R Z5417 u84 84) u126 126) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2316 109),Z6508,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u8 Z259 8),Z3593,Z7490,(R u8 Z259 8)⟩,⟨Z1102,(R Z4940 u84 84),Z1102,Z1102⟩,⟨Z1837,Z5618,Z1837,Z1837⟩,⟨(R u113 Z2513 113),Z6742,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z489,Z3817,Z7741,Z489⟩,⟨Z1323,(R (R Z5087 u84 84) u127 127),Z1323,Z1323⟩,⟨(R u103 Z2009 103),(R Z5845 u126 126),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2731,Z6863,Z2731,Z2731⟩⟩,⟨⟨Z581,(R Z4188 u127 127),Z581,Z581⟩,⟨(R u60 Z1422 60),Z5258,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2210,Z6156,Z2210,Z2210⟩,⟨Z3018,Z7034,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3436,(R Z7398 u80 80),(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4555,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5472 u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2334 45),Z6576,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z299 u72 72),Z3645,Z7531,(R Z299 u72 72)⟩,⟨(R u88 Z1137 88),Z4985,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1856,Z5666,Z1856,Z1856⟩,⟨(R u49 Z2530 49),Z6773,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z510,Z3876,Z7784,Z510⟩,⟨Z1349,Z5122,Z1349,Z1349⟩,⟨(R (R Z2051 u39 39) u56 56),Z5974,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨Z2802,Z6908,Z2802,Z2802⟩⟩,⟨⟨Z606,(R Z4250 u127 127),Z606,Z606⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5302 u127 127),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2231,(R Z6236 u80 80),Z2231,Z2231⟩,⟨(R u60 Z3062 60),Z7084,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3237,Z7177,(R u1 Z15 1)⟩,⟨Z696,(R (R Z4311 u84 84) u127 127),Z696,Z696⟩,⟨(R u93 Z1498 93),(R Z5354 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2257,(R Z6338 u80 80),Z2257,Z2257⟩⟩,⟨⟨(R u8 Z148 8),Z3503,(R Z7436 u80 80),(R u8 Z148 8)⟩,⟨Z962,(R Z4668 u126 126),Z962,Z962⟩,⟨Z1789,(R Z5530 u126 126),Z1789,Z1789⟩,⟨(R u109 Z2412 109),Z6662,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u8 Z366 8),Z3719,Z7589,(R u8 Z366 8)⟩,⟨Z1186,Z5036,Z1186,Z1186⟩,⟨Z1924,(R Z5741 u126 126),Z1924,Z1924⟩,⟨(R u49 Z2587 49),Z6810,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z550,Z4100,Z550,Z550⟩,⟨Z1384,(R Z5163 u126 126),Z1384,Z1384⟩,⟨Z2151,(R Z6042 u80 80),Z2151,Z2151⟩,⟨(R u49 Z2902 49),Z6951,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3325,Z7241,(R u65 Z34 65)⟩,⟨Z768,Z4426,Z768,Z768⟩,⟨(R u93 Z1534 93),(R Z5384 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2290,Z6412,Z2290,Z2290⟩⟩,⟨⟨(R u1 Z195 1),Z3540,(R Z7462 u80 80),(R u1 Z195 1)⟩,⟨(R Z1010 u24 24),Z4906,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1825,(R Z5580 u127 127),Z1825,Z1825⟩,⟨(R (R Z2487 u80 80) u128 128),Z6720,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z455,Z3767,Z7697,Z455⟩,⟨(R u93 Z1286 93),Z5066,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1965,(R (R Z5788 u126 126) u127 127),Z1965,Z1965⟩,⟨Z2628,Z6841,Z2628,Z2628⟩⟩,⟨⟨Z568,Z4148,Z568,Z568⟩,⟨Z1409,Z5213,Z1409,Z1409⟩,⟨Z2183,Z6088,Z2183,Z2183⟩,⟨Z2965,Z6999,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3399,(R Z7300 u80 80),(R u65 Z66 65)⟩,⟨Z790,Z4520,Z790,Z790⟩,⟨(R u93 Z1591 93),Z5426,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2320 109),Z6520,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z267,Z3613,Z7495,Z267⟩,⟨(R Z1117 u24 24),(R Z4946 u84 84),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1843,Z5632,Z1843,Z1843⟩,⟨(R u113 Z2517 113),(R Z6749 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z497,Z3823,Z7748,Z497⟩,⟨Z1330,Z5096,Z1330,Z1330⟩,⟨(R u103 Z2021 103),(R Z5856 u127 127),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2744,Z6872,Z2744,Z2744⟩⟩,⟨⟨Z585,Z4202,Z585,Z585⟩,⟨(R u60 Z1426 60),Z5271,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2215,Z6184,Z2215,Z2215⟩,⟨(R Z3049 u124 124),Z7055,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3455,(R Z7403 u80 80),(R u1 Z103 1)⟩,⟨Z896,(R Z4583 u126 126),Z896,Z896⟩,⟨Z1733,(R Z5479 u126 126),Z1733,Z1733⟩,⟨(R u45 Z2338 45),Z6592,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u8 Z306 8),Z3652,Z7541,(R u8 Z306 8)⟩,⟨Z1148,Z4997,Z1148,Z1148⟩,⟨Z1860,Z5674,Z1860,Z1860⟩,⟨(R u113 Z2550 113),(R Z6783 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z519,Z3883,Z7800,Z519⟩,⟨Z1355,Z5133,Z1355,Z1355⟩,⟨(R u103 Z2061 103),Z5986,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u120 (R u103 Z2816 103) 120),Z6915,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4258 u84 84),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1470 29),(R Z5317 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2237,Z6280,Z2237,Z2237⟩,⟨(R u60 Z3066 60),Z7088,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 (R u60 Z3270 60) 64),(R Z7192 u80 80),(R u65 Z21 65)⟩,⟨(R Z719 u80 80),Z4322,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1503 29),(R Z5363 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u60 Z2262 60),(R Z6343 u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨(R u8 Z160 8),Z3509,(R Z7441 u80 80),(R u8 Z160 8)⟩,⟨(R Z986 u84 84),(R Z4691 u127 127),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u103 Z1798 103),(R Z5541 u127 127),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2435,Z6680,Z2435,Z2435⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z3729,Z7606,(R (R u8 Z376 8) u24 24)⟩,⟨(R u88 Z1229 88),Z5042,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1940,(R (R Z5752 u126 126) u127 127),Z1940,Z1940⟩,⟨(R u49 Z2591 49),Z6815,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z556,(R Z4119 u127 127),Z556,Z556⟩,⟨Z1389,(R Z5177 u127 127),Z1389,Z1389⟩,⟨Z2158,Z6049,Z2158,Z2158⟩,⟨(R u113 Z2928 113),Z6961,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3333,Z7259,(R u1 Z38 1)⟩,⟨(R Z774 u80 80),Z4442,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1555 29),(R Z5397 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2297 45),Z6424,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3572,(R Z7471 u80 80),(R u65 Z232 65)⟩,⟨(R u29 Z1044 29),(R Z4919 u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1829,Z5603,Z1829,Z1829⟩,⟨(R u49 Z2505 49),Z6725,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z475,Z3793,Z7710,Z475⟩,⟨Z1307,(R Z5073 u84 84),Z1307,Z1307⟩,⟨Z1970,(R Z5805 u126 126),Z1970,Z1970⟩,⟨(R Z2651 u56 56),Z6848,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z572,Z4156,Z572,Z572⟩,⟨Z1413,Z5226,Z1413,Z1413⟩,⟨Z2187,(R Z6112 u80 80),Z2187,Z2187⟩,⟨(R Z2996 u124 124),Z7013,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3418,Z7312,(R u65 Z70 65)⟩,⟨(R u8 Z795 8),Z4532,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u88 Z1643 88),Z5445,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u109 Z2325 109),Z6540,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z290,Z3632,Z7514,Z290⟩,⟨(R u88 Z1122 88),Z4961,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1848,(R Z5645 u126 126),Z1848,Z1848⟩,⟨Z2522,Z6756,Z2522,Z2522⟩⟩,⟨⟨Z501,Z3841,Z7757,Z501⟩,⟨Z1336,Z5103,Z1336,Z1336⟩,⟨(R u103 Z2026 103),Z5956,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R Z2757 u56 56),Z6887,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z591,Z4211,Z591,Z591⟩,⟨(R u60 Z1431 60),Z5280,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2220,Z6202,Z2220,Z2220⟩,⟨(R u60 Z3054 60),(R Z7072 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3462,(R Z7407 u80 80),(R u65 Z117 65)⟩,⟨Z927,Z4595,Z927,Z927⟩,⟨Z1737,(R Z5497 u126 126),Z1737,Z1737⟩,⟨(R u109 Z2359 109),Z6608,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z343,Z3671,Z7546,Z343⟩,⟨Z1167,Z5005,Z1167,Z1167⟩,⟨Z1865,(R Z5696 u126 126),Z1865,Z1865⟩,⟨(R u113 Z2554 113),(R Z6787 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z534,Z4054,Z7810,Z534⟩,⟨Z1359,Z5141,Z1359,Z1359⟩,⟨(R u120 Z2070 120),Z5998,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2869 120),(R Z6935 u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4270 u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1484 93),(R Z5331 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2241,(R Z6300 u80 80),Z2241,Z2241⟩,⟨(R u64 (R u60 Z3070 60) 64),Z7093,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 (R u60 Z3277 60) 64),Z7202,(R u65 Z25 65)⟩,⟨Z724,Z4336,Z724,Z724⟩,⟨(R u29 Z1508 29),(R (R Z5372 u84 84) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2272,Z6352,Z2272,Z2272⟩⟩,⟨⟨Z182,Z3527,(R Z7446 u80 80),Z182⟩,⟨Z993,(R Z4706 u127 127),Z993,Z993⟩,⟨Z1815,(R Z5549 u126 126),Z1815,Z1815⟩,⟨Z2457,Z6696,Z2457,Z2457⟩⟩,⟨⟨Z406,Z3738,Z7620,Z406⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),(R Z5050 u127 127),(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨Z1948,Z5769,Z1948,Z1948⟩,⟨(R u113 Z2605 113),Z6831,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z560,(R Z4128 u84 84),Z560,Z560⟩,⟨Z1393,(R Z5186 u127 127),Z1393,Z1393⟩,⟨Z2173,Z6068,Z2173,Z2173⟩,⟨Z2946,Z6982,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3351,Z7281,(R u1 Z42 1)⟩,⟨Z780,(R Z4467 u127 127),Z780,Z780⟩,⟨(R u29 Z1566 29),(R (R Z5406 u84 84) u126 126),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2312 45),Z6440,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u8 Z250 8),Z3578,(R Z7477 u80 80),(R u8 Z250 8)⟩,⟨(R u93 Z1077 93),Z4932,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1833,Z5611,Z1833,Z1833⟩,⟨(R u113 Z2509 113),(R Z6733 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z483,Z3810,Z7733,Z483⟩,⟨Z1317,(R Z5079 u84 84),Z1317,Z1317⟩,⟨Z1974,(R (R Z5816 u126 126) u127 127),Z1974,Z1974⟩,⟨Z2681,Z6857,Z2681,Z2681⟩⟩,⟨⟨Z577,(R Z4183 u126 126),Z577,Z577⟩,⟨(R u60 Z1417 60),Z5242,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2198,Z6136,Z2198,Z2198⟩,⟨(R u60 Z3005 60),Z7022,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3427,Z7345,(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4550 u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5466,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2330 45),Z6556,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z295 u72 72),Z3639,Z7523,(R Z295 u72 72)⟩,⟨(R u88 Z1133 88),(R Z4977 u126 126),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1852,Z5657,Z1852,Z1852⟩,⟨(R u49 Z2526 49),Z6761,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z506,Z3866,Z7770,Z506⟩,⟨Z1345,(R Z5114 u127 127),Z1345,Z1345⟩,⟨Z2030,Z5966,Z2030,Z2030⟩,⟨(R u120 Z2773 120),Z6899,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z599,Z4234,Z599,Z599⟩,⟨Z1442,(R Z5296 u126 126),Z1442,Z1442⟩,⟨Z2224,Z6216,Z2224,Z2224⟩,⟨(R u64 (R u60 Z3058 60) 64),(R Z7076 u80 80),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3467,(R Z7414 u80 80),(R u65 Z127 65)⟩,⟨(R Z933 u84 84),(R Z4615 u126 126),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1759,(R (R Z5508 u126 126) u127 127),Z1759,Z1759⟩,⟨Z2382,Z6624,Z2382,Z2382⟩⟩,⟨⟨(R Z347 u72 72),Z3691,Z7550,(R Z347 u72 72)⟩,⟨(R Z1173 u24 24),Z5014,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1869,Z5711,Z1869,Z1869⟩,⟨(R u113 Z2558 113),Z6793,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z541,Z4080,Z7835,Z541⟩,⟨Z1368,Z5148,Z1368,Z1368⟩,⟨(R u109 Z2115 109),Z6008,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 (R u88 Z2876 88) 120),(R Z6939 u80 80),(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4278 u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1489 93),(R Z5341 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2246,(R Z6316 u80 80),Z2246,Z2246⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7120,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u64 Z3169 64),Z7152,(R u1 Z6 1)⟩,⟨Z693,(R (R Z4306 u84 84) u126 126),Z693,Z693⟩,⟨(R u93 Z1494 93),(R (R Z5350 u84 84) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u60 Z2252 60),(R Z6328 u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z141,Z3496,(R Z7421 u80 80),Z141⟩,⟨Z943,Z4651,Z943,Z943⟩,⟨Z1765,Z5523,Z1765,Z1765⟩,⟨(R u45 Z2398 45),Z6648,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u8 Z360 8),Z3715,Z7582,(R u8 Z360 8)⟩,⟨(R u88 Z1181 88),Z5024,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u109 Z1906 109),(R Z5724 u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2578 49),Z6801,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z546,Z4088,Z546,Z546⟩,⟨Z1381,Z5158,Z1381,Z1381⟩,⟨Z2133,Z6032,Z2133,Z2133⟩,⟨(R (R u120 Z2887 120) u128 128),Z6946,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3319,Z7209,(R u65 Z30 65)⟩,⟨Z748,Z4402,Z748,Z748⟩,⟨(R u93 Z1529 93),(R (R Z5380 u84 84) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2281,Z6380,Z2281,Z2281⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3536,(R Z7453 u80 80),(R (R Z192 u72 72) u84 84)⟩,⟨Z1004,(R (R Z4732 u126 126) u127 127),Z1004,Z1004⟩,⟨Z1822,(R Z5575 u126 126),Z1822,Z1822⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z6716 u80 80),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R u65 Z441 65),Z3763,Z7689,(R u65 Z441 65)⟩,⟨(R u29 Z1266 29),Z5061,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1961,(R Z5778 u127 127),Z1961,Z1961⟩,⟨(R u113 Z2616 113),Z6837,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z565,Z4142,Z565,Z565⟩,⟨Z1406,(R Z5198 u84 84),Z1406,Z1406⟩,⟨Z2178,Z6078,Z2178,Z2178⟩,⟨(R u60 Z2958 60),Z6989,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3393,(R Z7296 u80 80),(R u65 Z63 65)⟩,⟨(R u8 Z786 8),Z4515,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u93 Z1581 93),Z5419,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2317 109),Z6510,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u8 Z261 8),Z3594,Z7491,(R u8 Z261 8)⟩,⟨Z1113,(R Z4941 u84 84),Z1113,Z1113⟩,⟨Z1838,Z5620,Z1838,Z1838⟩,⟨(R u113 Z2514 113),Z6745,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z491,Z3818,Z7742,Z491⟩,⟨Z1327,Z5088,Z1327,Z1327⟩,⟨(R u103 Z2010 103),(R Z5846 u127 127),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2734,Z6866,Z2734,Z2734⟩⟩,⟨⟨Z582,(R Z4190 u84 84),Z582,Z582⟩,⟨(R u60 Z1423 60),Z5261,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2211,Z6160,Z2211,Z2211⟩,⟨(R (R Z3046 u124 124) u127 127),Z7039,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3451,(R Z7400 u80 80),(R u1 Z100 1)⟩,⟨Z883,Z4556,Z883,Z883⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5474,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2335 45),Z6580,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z300,Z3647,Z7532,Z300⟩,⟨Z1138,Z4986,Z1138,Z1138⟩,⟨Z1857,Z5667,Z1857,Z1857⟩,⟨(R u49 Z2531 49),(R Z6779 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z511,Z3877,Z7789,Z511⟩,⟨Z1351,(R Z5125 u126 126),Z1351,Z1351⟩,⟨(R u103 Z2057 103),Z5976,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2805,Z6909,Z2805,Z2805⟩⟩,⟨⟨Z607,(R Z4251 u127 127),Z607,Z607⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5305 u126 126),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2232,Z6252,Z2232,Z2232⟩,⟨(R u64 (R u60 Z3063 60) 64),Z7085,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 (R u60 Z3265 60) 64),Z7181,(R u1 Z18 1)⟩,⟨Z714,(R (R Z4312 u84 84) u127 127),Z714,Z714⟩,⟨(R u93 Z1499 93),(R Z5357 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u60 Z2258 60),(R Z6340 u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨(R u8 Z153 8),Z3505,(R Z7437 u80 80),(R u8 Z153 8)⟩,⟨(R Z983 u84 84),(R Z4671 u127 127),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1791 u39 39),(R Z5531 u127 127),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6664,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u8 Z368 8),Z3722,Z7592,(R u8 Z368 8)⟩,⟨Z1190,Z5037,Z1190,Z1190⟩,⟨Z1930,(R Z5742 u127 127),Z1930,Z1930⟩,⟨(R u49 Z2588 49),Z6811,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z551,(R Z4114 u126 126),Z551,Z551⟩,⟨Z1385,(R Z5164 u127 127),Z1385,Z1385⟩,⟨Z2152,(R Z6043 u80 80),Z2152,Z2152⟩,⟨Z2916,Z6954,Z2916,Z2916⟩⟩⟩,⟨⟨⟨Z35,Z3326,Z7242,Z35⟩,⟨(R Z771 u80 80),Z4427,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1552 u126 126),(R Z5385 u84 84),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R Z2291 u124 124),Z6416,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3566,(R Z7463 u80 80),(R u65 Z221 65)⟩,⟨(R Z1011 u24 24),Z4910,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1826,(R (R Z5586 u126 126) u127 127),Z1826,Z1826⟩,⟨(R u49 Z2490 49),Z6721,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z459,Z3769,Z7699,Z459⟩,⟨(R u93 Z1287 93),Z5067,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1967,Z5797,Z1967,Z1967⟩,⟨(R u60 Z2637 60),Z6842,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z569,Z4151,Z569,Z569⟩,⟨Z1410,Z5217,Z1410,Z1410⟩,⟨Z2184,Z6091,Z2184,Z2184⟩,⟨(R (R Z2993 u124 124) u126 126),Z7010,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3412,(R Z7305 u80 80),(R u65 Z67 65)⟩,⟨(R u8 Z791 8),Z4527,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u93 Z1593 93),(R Z5430 u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2321 109),Z6524,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z281,Z3614,Z7498,Z281⟩,⟨(R Z1118 u24 24),(R Z4947 u84 84),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1845,Z5633,Z1845,Z1845⟩,⟨(R u113 Z2518 113),Z6751,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z498,Z3824,Z7752,Z498⟩,⟨Z1331,Z5097,Z1331,Z1331⟩,⟨(R u103 Z2022 103),(R (R Z5862 u126 126) u127 127),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2754,Z6876,Z2754,Z2754⟩⟩,⟨⟨Z586,Z4203,Z586,Z586⟩,⟨Z1427,Z5272,Z1427,Z1427⟩,⟨Z2217,Z6192,Z2217,Z2217⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7068 u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3456,(R Z7404 u80 80),(R u1 Z104 1)⟩,⟨Z906,(R Z4587 u127 127),Z906,Z906⟩,⟨Z1734,(R Z5480 u127 127),Z1734,Z1734⟩,⟨(R u45 Z2339 45),Z6596,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u8 Z308 8),Z3653,Z7542,(R u8 Z308 8)⟩,⟨Z1161,(R Z5000 u126 126),Z1161,Z1161⟩,⟨Z1862,Z5675,Z1862,Z1862⟩,⟨(R u113 Z2551 113),(R Z6784 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z522,Z3885,Z7803,Z522⟩,⟨Z1356,(R Z5137 u127 127),Z1356,Z1356⟩,⟨(R u120 (R u103 Z2062 103) 120),Z5988,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u120 (R u103 Z2819 103) 120),(R Z6917 u80 80),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4260 u84 84),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1473 29),(R Z5318 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2238,Z6284,Z2238,Z2238⟩,⟨(R u60 Z3067 60),Z7089,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 (R u60 Z3271 60) 64),(R Z7195 u80 80),(R u65 Z22 65)⟩,⟨(R Z720 u80 80),Z4326,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1505 29),(R Z5364 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2264,(R Z6344 u80 80),Z2264,Z2264⟩⟩,⟨⟨Z161,Z3510,(R Z7442 u80 80),Z161⟩,⟨Z988,(R Z4702 u126 126),Z988,Z988⟩,⟨Z1800,Z5544,Z1800,Z1800⟩,⟨(R u64 Z2452 64),Z6682,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨(R (R u8 Z377 8) u24 24),Z3733,Z7610,(R (R u8 Z377 8) u24 24)⟩,⟨(R u120 (R u88 Z1231 88) 120),(R Z5045 u126 126),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1943,Z5756,Z1943,Z1943⟩,⟨(R u113 Z2602 113),Z6816,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z557,Z4122,Z557,Z557⟩,⟨Z1390,(R Z5181 u126 126),Z1390,Z1390⟩,⟨Z2159,Z6052,Z2159,Z2159⟩,⟨(R u113 Z2933 113),Z6963,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3335,Z7266,(R u1 Z39 1)⟩,⟨Z776,Z4450,Z776,Z776⟩,⟨(R u29 Z1556 29),(R Z5398 u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2302 45),Z6428,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3574,(R Z7472 u80 80),(R u65 Z233 65)⟩,⟨(R u29 Z1057 29),(R Z4920 u127 127),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1830,(R Z5606 u126 126),Z1830,Z1830⟩,⟨(R u113 Z2506 113),Z6726,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z478,Z3794,Z7715,Z478⟩,⟨Z1309,(R Z5074 u84 84),Z1309,Z1309⟩,⟨Z1971,(R Z5806 u127 127),Z1971,Z1971⟩,⟨(R u120 Z2660 120),Z6849,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z573,Z4163,Z573,Z573⟩,⟨Z1414,Z5228,Z1414,Z1414⟩,⟨Z2188,Z6120,Z2188,Z2188⟩,⟨(R Z2997 u126 126),Z7014,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3422,Z7313,(R u65 Z71 65)⟩,⟨(R u8 Z797 8),Z4535,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5449,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u109 Z2326 109),Z6544,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z291,Z3633,Z7515,Z291⟩,⟨(R u88 Z1124 88),(R Z4964 u126 126),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1849,(R Z5646 u127 127),Z1849,Z1849⟩,⟨(R u49 Z2523 49),Z6757,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z502,Z3854,Z7761,Z502⟩,⟨Z1337,Z5106,Z1337,Z1337⟩,⟨(R u103 Z2027 103),Z5960,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u120 Z2763 120),Z6888,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z593,Z4215,Z593,Z593⟩,⟨(R u60 Z1432 60),(R Z5283 u126 126),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2221,Z6204,Z2221,Z2221⟩,⟨(R u60 Z3055 60),(R Z7073 u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3463,(R Z7408 u80 80),(R u65 Z118 65)⟩,⟨(R Z930 u84 84),Z4596,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1749,(R Z5498 u127 127),Z1749,Z1749⟩,⟨(R u109 Z2360 109),Z6612,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u103 Z344 103),Z3672,Z7547,(R u103 Z344 103)⟩,⟨(R Z1169 u24 24),Z5007,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1866,(R Z5700 u126 126),Z1866,Z1866⟩,⟨(R u113 Z2555 113),(R Z6788 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z536,Z4062,Z7815,Z536⟩,⟨Z1360,Z5143,Z1360,Z1360⟩,⟨(R u120 Z2073 120),Z6000,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 (R u88 Z2870 88) 120),(R Z6936 u80 80),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4274 u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1485 93),(R Z5335 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2242,(R Z6307 u80 80),Z2242,Z2242⟩,⟨(R u64 (R u60 Z3071 60) 64),Z7096,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 Z3280 64),Z7204,(R u65 Z26 65)⟩,⟨Z729,Z4342,Z729,Z729⟩,⟨(R u29 Z1509 29),(R Z5373 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2273,Z6358,Z2273,Z2273⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3528,(R Z7447 u80 80),(R (R Z188 u72 72) u84 84)⟩,⟨Z997,(R Z4707 u127 127),Z997,Z997⟩,⟨Z1818,(R Z5550 u127 127),Z1818,Z1818⟩,⟨Z2466,Z6701,Z2466,Z2466⟩⟩,⟨⟨(R u1 Z408 1),Z3741,Z7621,(R u1 Z408 1)⟩,⟨Z1254,(R (R Z5056 u126 126) u127 127),Z1254,Z1254⟩,⟨Z1951,(R Z5772 u126 126),Z1951,Z1951⟩,⟨(R u113 Z2612 113),Z6832,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z561,Z4130,Z561,Z561⟩,⟨Z1394,(R (R Z5192 u126 126) u127 127),Z1394,Z1394⟩,⟨Z2174,Z6070,Z2174,Z2174⟩,⟨(R u60 Z2947 60),Z6984,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3352,Z7285,(R u1 Z43 1)⟩,⟨Z781,Z4471,Z781,Z781⟩,⟨(R u29 Z1567 29),(R (R Z5407 u84 84) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2313 109),Z6496,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u8 Z251 8),Z3579,(R Z7481 u80 80),(R u8 Z251 8)⟩,⟨(R u93 Z1083 93),(R Z4935 u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1834,Z5612,Z1834,Z1834⟩,⟨(R u113 Z2510 113),Z6734,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z485,Z3811,Z7734,Z485⟩,⟨Z1318,(R Z5081 u84 84),Z1318,Z1318⟩,⟨Z1975,Z5838,Z1975,Z1975⟩,⟨(R u49 Z2682 49),Z6858,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z578,(R Z4184 u126 126),Z578,Z578⟩,⟨Z1419,Z5248,Z1419,Z1419⟩,⟨Z2199,Z6140,Z2199,Z2199⟩,⟨(R u60 Z3006 60),Z7024,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3430,Z7351,(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4551 u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5467,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2331 45),Z6560,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z296 u72 72),Z3641,Z7524,(R Z296 u72 72)⟩,⟨(R u88 Z1134 88),(R Z4978 u127 127),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1853,Z5658,Z1853,Z1853⟩,⟨(R u49 Z2527 49),(R Z6764 u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z507,Z3868,Z7773,Z507⟩,⟨Z1346,Z5116,Z1346,Z1346⟩,⟨(R u8 Z2043 8),Z5968,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u120 Z2776 120),(R Z6902 u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z600,Z4235,Z600,Z600⟩,⟨Z1445,(R Z5297 u127 127),Z1445,Z1445⟩,⟨Z2225,Z6224,Z2225,Z2225⟩,⟨(R u64 (R u60 Z3059 60) 64),(R Z7077 u80 80),(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3488,(R Z7415 u80 80),(R u65 Z128 65)⟩,⟨Z934,(R Z4616 u126 126),Z934,Z934⟩,⟨Z1760,Z5511,Z1760,Z1760⟩,⟨(R u45 Z2383 45),Z6632,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u8 Z354 8),Z3707,Z7554,(R u8 Z354 8)⟩,⟨(R u88 Z1175 88),Z5015,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1870,Z5712,Z1870,Z1870⟩,⟨Z2574,Z6795,Z2574,Z2574⟩⟩,⟨⟨Z542,Z4083,Z7840,Z542⟩,⟨Z1369,Z5150,Z1369,Z1369⟩,⟨(R u109 Z2116 109),Z6012,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2878 120),(R Z6940 u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4280 u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1490 93),(R Z5342 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2248 60),(R Z6318 u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7121,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3183,Z7165,(R u1 Z10 1)⟩,⟨Z694,(R (R Z4308 u84 84) u126 126),Z694,Z694⟩,⟨(R u93 Z1495 93),(R Z5352 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u60 Z2254 60),(R Z6332 u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩⟩,⟨⟨(R u8 Z146 8),Z3498,(R Z7434 u80 80),(R u8 Z146 8)⟩,⟨Z959,(R Z4666 u126 126),Z959,Z959⟩,⟨(R Z1787 u39 39),Z5526,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u109 Z2409 109),Z6656,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u8 Z362 8),Z3716,Z7583,(R u8 Z362 8)⟩,⟨(R u88 Z1182 88),(R Z5027 u126 126),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5733,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2579 49),Z6803,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z547,Z4095,Z547,Z547⟩,⟨Z1382,Z5159,Z1382,Z1382⟩,⟨Z2136,Z6036,Z2136,Z2136⟩,⟨Z2893,Z6948,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3320,Z7216,(R u65 Z31 65)⟩,⟨Z750,(R Z4414 u126 126),Z750,Z750⟩,⟨(R u93 Z1531 93),(R (R Z5381 u84 84) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2283,Z6389,Z2283,Z2283⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3538,(R Z7455 u80 80),(R (R Z193 u72 72) u84 84)⟩,⟨Z1005,Z4904,Z1005,Z1005⟩,⟨Z1823,(R Z5576 u127 127),Z1823,Z1823⟩,⟨(R (R Z2485 u80 80) u128 128),Z6717,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R u65 Z446 65),Z3764,Z7691,(R u65 Z446 65)⟩,⟨(R u29 Z1267 29),Z5062,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1962,(R Z5781 u126 126),Z1962,Z1962⟩,⟨(R u113 Z2617 113),Z6839,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z566,Z4146,Z566,Z566⟩,⟨Z1407,(R Z5203 u84 84),Z1407,Z1407⟩,⟨Z2180,Z6080,Z2180,Z2180⟩,⟨(R u60 Z2959 60),Z6993,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3395,(R Z7298 u80 80),(R u65 Z64 65)⟩,⟨(R u8 Z788 8),Z4516,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u93 Z1582 93),Z5422,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2318 109),Z6512,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u8 Z262 8),Z3595,Z7493,(R u8 Z262 8)⟩,⟨Z1114,(R Z4942 u84 84),Z1114,Z1114⟩,⟨Z1839,(R Z5623 u126 126),Z1839,Z1839⟩,⟨(R u113 Z2515 113),Z6746,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z492,Z3820,Z7745,Z492⟩,⟨Z1328,Z5090,Z1328,Z1328⟩,⟨(R u103 Z2013 103),(R (R Z5852 u126 126) u127 127),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2742,Z6869,Z2742,Z2742⟩⟩,⟨⟨Z583,Z4194,Z583,Z583⟩,⟨Z1424,Z5263,Z1424,Z1424⟩,⟨Z2212,Z6170,Z2212,Z2212⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7053 u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3452,(R Z7401 u80 80),(R u1 Z101 1)⟩,⟨Z894,Z4563,Z894,Z894⟩,⟨Z1712,Z5475,Z1712,Z1712⟩,⟨(R u45 Z2336 45),Z6584,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u8 Z302 8),Z3649,Z7539,(R u8 Z302 8)⟩,⟨Z1140,(R Z4989 u126 126),Z1140,Z1140⟩,⟨Z1858,(R Z5670 u126 126),Z1858,Z1858⟩,⟨(R u49 Z2532 49),(R Z6780 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z512,Z3879,Z7794,Z512⟩,⟨Z1353,Z5129,Z1353,Z1353⟩,⟨(R u103 Z2058 103),Z5977,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R (R Z2808 u39 39) u56 56),Z6911,(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨Z611,(R Z4254 u84 84),Z611,Z611⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5306 u127 127),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2235,Z6264,Z2235,Z2235⟩,⟨(R u64 (R u60 Z3064 60) 64),Z7086,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 Z3267 64),(R Z7188 u80 80),(R u65 Z19 65)⟩,⟨Z715,Z4314,Z715,Z715⟩,⟨(R u29 Z1501 29),(R Z5358 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u60 Z2259 60),(R Z6341 u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨(R u8 Z158 8),Z3506,(R Z7438 u80 80),(R u8 Z158 8)⟩,⟨(R Z984 u84 84),(R Z4687 u126 126),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u103 Z1796 103),Z5537,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u109 Z2421 109),Z6668,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u8 Z371 8),Z3724,Z7595,(R u8 Z371 8)⟩,⟨Z1193,(R Z5040 u126 126),Z1193,Z1193⟩,⟨Z1936,(R Z5745 u126 126),Z1936,Z1936⟩,⟨(R u49 Z2589 49),Z6812,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z554,(R Z4115 u126 126),Z554,Z554⟩,⟨Z1386,Z5173,Z1386,Z1386⟩,⟨Z2156,(R Z6044 u80 80),Z2156,Z2156⟩,⟨(R u113 Z2921 113),Z6956,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3327,Z7245,(R u1 Z36 1)⟩,⟨(R Z772 u80 80),Z4431,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1553,(R (R Z5388 u84 84) u126 126),Z1553,Z1553⟩,⟨(R Z2292 u124 124),Z6418,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨(R u65 Z226 65),Z3568,(R Z7465 u80 80),(R u65 Z226 65)⟩,⟨Z1013,Z4911,Z1013,Z1013⟩,⟨Z1827,Z5593,Z1827,Z1827⟩,⟨(R u49 Z2491 49),Z6722,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z471,Z3773,Z7706,Z471⟩,⟨(R u93 Z1293 93),Z5068,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1968,(R Z5800 u126 126),Z1968,Z1968⟩,⟨(R u60 Z2642 60),Z6843,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z570,Z4154,Z570,Z570⟩,⟨Z1411,Z5223,Z1411,Z1411⟩,⟨Z2185,Z6092,Z2185,Z2185⟩,⟨(R (R Z2994 u124 124) u126 126),Z7011,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3413,Z7309,(R u65 Z68 65)⟩,⟨(R u8 Z792 8),Z4528,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R Z1627 u24 24),Z5433,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u109 Z2322 109),Z6528,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z282,Z3615,Z7499,Z282⟩,⟨(R Z1119 u24 24),(R (R Z4950 u84 84) u126 126),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1846,(R Z5637 u127 127),Z1846,Z1846⟩,⟨(R u113 Z2519 113),Z6753,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z499,Z3825,Z7754,Z499⟩,⟨Z1333,(R Z5100 u126 126),Z1333,Z1333⟩,⟨(R u103 Z2024 103),(R (R Z5868 u126 126) u127 127),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R Z2755 u56 56),Z6881,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z588,Z4206,Z588,Z588⟩,⟨(R u60 Z1428 60),(R Z5275 u126 126),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2218,Z6196,Z2218,Z2218⟩,⟨(R Z3051 u127 127),(R Z7069 u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3458,(R Z7405 u80 80),(R u65 Z115 65)⟩,⟨Z907,Z4593,Z907,Z907⟩,⟨Z1735,Z5489,Z1735,Z1735⟩,⟨(R u109 Z2356 109),Z6604,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z340,Z3656,Z7543,Z340⟩,⟨Z1165,(R Z5001 u127 127),Z1165,Z1165⟩,⟨Z1863,Z5688,Z1863,Z1863⟩,⟨(R u113 Z2552 113),(R Z6785 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z531,Z4050,Z7805,Z531⟩,⟨Z1357,Z5138,Z1357,Z1357⟩,⟨(R u120 (R u103 Z2064 103) 120),Z5992,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R u120 (R u103 Z2823 103) 120),(R Z6932 u80 80),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4262 u84 84),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1477 29),(R Z5322 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2239,(R Z6296 u80 80),Z2239,Z2239⟩,⟨(R u60 Z3068 60),Z7090,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3274 64),(R Z7199 u80 80),(R u65 Z23 65)⟩,⟨(R Z721 u80 80),Z4331,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1506 29),(R Z5368 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2269,Z6349,Z2269,Z2269⟩⟩,⟨⟨Z165,Z3512,(R Z7444 u80 80),Z165⟩,⟨Z991,(R Z4703 u126 126),Z991,Z991⟩,⟨(R u103 Z1808 103),Z5545,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2453,Z6684,Z2453,Z2453⟩⟩,⟨⟨(R (R u8 Z378 8) u24 24),Z3735,Z7612,(R (R u8 Z378 8) u24 24)⟩,⟨(R u120 (R u88 Z1236 88) 120),(R Z5046 u127 127),(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1945,(R Z5759 u126 126),Z1945,Z1945⟩,⟨(R u113 Z2603 113),Z6829,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z558,Z4123,Z558,Z558⟩,⟨Z1391,(R Z5182 u127 127),Z1391,Z1391⟩,⟨Z2166,Z6060,Z2166,Z2166⟩,⟨(R u113 Z2934 113),Z6966,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3337,Z7275,(R u1 Z40 1)⟩,⟨Z778,(R Z4462 u126 126),Z778,Z778⟩,⟨(R u29 Z1564 29),(R (R Z5401 u84 84) u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2304 45),Z6432,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z244,Z3575,(R Z7474 u80 80),Z244⟩,⟨(R u93 Z1070 93),(R Z4921 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1831,Z5608,Z1831,Z1831⟩,⟨(R u113 Z2507 113),Z6728,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z480,Z3799,Z7718,Z480⟩,⟨Z1310,(R Z5075 u84 84),Z1310,Z1310⟩,⟨Z1972,(R Z5809 u126 126),Z1972,Z1972⟩,⟨(R u120 Z2666 120),Z6850,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z574,Z4170,Z574,Z574⟩,⟨Z1415,Z5230,Z1415,Z1415⟩,⟨Z2189,Z6128,Z2189,Z2189⟩,⟨(R (R Z2998 u124 124) u126 126),Z7016,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z87,Z3424,Z7314,Z87⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4546 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5459,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2328 109),Z6548,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z293,Z3635,Z7516,Z293⟩,⟨(R u88 Z1125 88),(R Z4965 u127 127),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1850,(R (R Z5652 u126 126) u127 127),Z1850,Z1850⟩,⟨(R u49 Z2524 49),Z6758,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z503,Z3858,Z7766,Z503⟩,⟨Z1342,Z5108,Z1342,Z1342⟩,⟨(R u103 Z2028 103),Z5962,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u120 Z2764 120),Z6890,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z594,Z4219,Z594,Z594⟩,⟨(R u60 Z1433 60),(R Z5284 u127 127),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2222,Z6208,Z2222,Z2222⟩,⟨(R u60 Z3056 60),(R Z7074 u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3464,(R Z7409 u80 80),(R u65 Z125 65)⟩,⟨(R Z931 u84 84),Z4601,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1750,(R Z5501 u126 126),Z1750,Z1750⟩,⟨(R u109 Z2362 109),Z6616,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u103 Z345 103),Z3674,Z7548,(R u103 Z345 103)⟩,⟨(R Z1170 u24 24),(R Z5010 u126 126),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1867,(R Z5701 u127 127),Z1867,Z1867⟩,⟨(R u113 Z2556 113),(R Z6790 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z537,Z4070,Z7824,Z537⟩,⟨Z1362,(R Z5146 u126 126),Z1362,Z1362⟩,⟨(R u45 Z2084 45),Z6004,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2872 120),(R Z6937 u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4275 u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1487 93),(R (R Z5338 u84 84) u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2244,(R Z6308 u80 80),Z2244,Z2244⟩,⟨(R u60 Z3072 60),Z7101,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 (R u60 Z3283 60) 64),Z7205,(R u65 Z27 65)⟩,⟨Z745,Z4347,Z745,Z745⟩,⟨(R u29 Z1510 29),(R Z5375 u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2275,Z6370,Z2275,Z2275⟩⟩,⟨⟨(R Z189 u72 72),Z3530,(R Z7448 u80 80),(R Z189 u72 72)⟩,⟨Z998,(R Z4708 u127 127),Z998,Z998⟩,⟨Z1819,Z5552,Z1819,Z1819⟩,⟨Z2472,Z6704,Z2472,Z2472⟩⟩,⟨⟨(R u1 Z420 1),Z3756,Z7625,(R u1 Z420 1)⟩,⟨(R u29 Z1255 29),(R Z5057 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1954,(R Z5773 u127 127),Z1954,Z1954⟩,⟨(R u113 Z2613 113),Z6833,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z562,Z4131,Z562,Z562⟩,⟨Z1395,(R Z5193 u84 84),Z1395,Z1395⟩,⟨Z2175,Z6072,Z2175,Z2175⟩,⟨(R u60 Z2949 60),Z6985,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3357,Z7290,(R u1 Z44 1)⟩,⟨(R u8 Z782 8),Z4475,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u29 Z1568 29),(R (R Z5410 u84 84) u126 126),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2314 109),Z6500,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z256,Z3589,(R Z7484 u80 80),Z256⟩,⟨Z1091,(R Z4936 u127 127),Z1091,Z1091⟩,⟨Z1835,(R Z5615 u126 126),Z1835,Z1835⟩,⟨(R u113 Z2511 113),Z6735,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z486,Z3813,Z7735,Z486⟩,⟨Z1321,(R Z5083 u84 84),Z1321,Z1321⟩,⟨Z1976,(R Z5841 u126 126),Z1976,Z1976⟩,⟨(R u113 Z2714 113),Z6860,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z579,(R Z4186 u127 127),Z579,Z579⟩,⟨(R u60 Z1420 60),Z5252,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2207,Z6148,Z2207,Z2207⟩,⟨(R u60 Z3009 60),Z7028,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3433,Z7380,(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4552 u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5468,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2332 45),Z6564,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R Z297 u72 72),Z3642,Z7525,(R Z297 u72 72)⟩,⟨(R u88 Z1135 88),Z4980,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1854,(R Z5662 u127 127),Z1854,Z1854⟩,⟨(R u49 Z2528 49),Z6768,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z508,Z3874,Z7774,Z508⟩,⟨Z1347,Z5117,Z1347,Z1347⟩,⟨(R u8 Z2045 8),(R Z5970 u80 80),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R Z2785 u126 126),Z6903,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z601,(R Z4246 u126 126),Z601,Z601⟩,⟨Z1451,Z5298,Z1451,Z1451⟩,⟨Z2229,Z6228,Z2229,Z2229⟩,⟨(R u60 Z3060 60),(R Z7080 u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3489,(R Z7416 u80 80),(R u65 Z129 65)⟩,⟨Z936,(R Z4618 u127 127),Z936,Z936⟩,⟨Z1761,Z5512,Z1761,Z1761⟩,⟨(R u45 Z2386 45),Z6636,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u8 Z355 8),Z3708,Z7555,(R u8 Z355 8)⟩,⟨(R u88 Z1177 88),Z5016,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1871,(R Z5715 u126 126),Z1871,Z1871⟩,⟨Z2575,Z6798,Z2575,Z2575⟩⟩,⟨⟨Z543,Z4084,Z7844,Z543⟩,⟨Z1370,Z5152,Z1370,Z1370⟩,⟨(R u109 Z2121 109),Z6016,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 (R u88 Z2879 88) 120),(R Z6941 u80 80),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z671,(R Z4288 u84 84),Z671,Z671⟩,⟨(R u93 Z1491 93),(R Z5343 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2249,(R Z6320 u80 80),Z2249,Z2249⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7122,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32051 ok32051)
