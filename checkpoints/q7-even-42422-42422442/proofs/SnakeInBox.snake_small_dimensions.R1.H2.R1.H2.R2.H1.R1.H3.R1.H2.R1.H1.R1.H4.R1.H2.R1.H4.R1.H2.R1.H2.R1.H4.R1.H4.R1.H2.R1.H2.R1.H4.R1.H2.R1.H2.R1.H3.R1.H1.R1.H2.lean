import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s30058 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 1062977062656868408) (lf 57349)) (node (lf 1360112928808026126) (lf 98965710602256) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 1071971074081079438) (lf 136351522422836) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 62129722466349) (lf 1108013062084804712) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13624270987) (lf 3342709) (lf 13624270987) (lf 13624270987)) (node (lf 134153036538034) (lf 9371720695450234617886) (lf 134153036538034) (lf 134153036538034)) (node (lf 16577650887) (lf 117661166649416) (lf 16577650887) (lf 16577650887)) (node (lf 17248952529) (lf 17180327944) (lf 17248952529) (lf 17248952529))) (node (node (lf 3556941829) (lf 13087604776) (lf 3556941829) (lf 3556941829)) (node (lf 12953559221) (lf 7084369471799921393704) (lf 12953559221) (lf 12953559221)) (node (lf 17114587351) (lf 135250333057032) (lf 17114587351) (lf 17114587351)) (node (lf 1693419988264484920) (lf 78069083848718) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 30239724199943) (lf 13690830915) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729796874311) (lf 8265096202707324796972) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449944167) (lf 137999849816102) (lf 7449944167) (lf 7449944167)) (node (lf 3244301) (lf 1062958370958917654) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597575) (lf 3293511) (lf 8707800059272789360708) (lf 1597575)) (node (lf 11745468561) (lf 9371810759746200797200) (lf 11745468561) (lf 11745468561)) (node (lf 12396644407632368042000) (lf 9371864823832450269238) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1957999) (lf 140754334679156) (lf 1957999) (lf 1957999))) (node (node (lf 112709673787525) (lf 3539327) (lf 112709673787525) (lf 112709673787525)) (node (lf 135802505322663) (lf 9150404802561591132190) (lf 135802505322663) (lf 135802505322663)) (node (lf 1745097) (lf 9371954907919625748556) (lf 1745097) (lf 1745097)) (node (lf 136905641320661) (lf 1098992666072973320) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1269907) (lf 1144008874291871788) (lf 1269907) (lf 1269907)) (node (lf 175926223011896) (lf 7822320299542938452008) (lf 175926223011896) (lf 175926223011896)) (node (lf 1843409) (lf 1130533258238197772) (lf 1843409) (lf 1843409)) (node (lf 2056427) (lf 7674593210272011567118) (lf 2056427) (lf 2056427))) (node (node (lf 8486322021408760414342) (lf 15033172035) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107132035269) (lf 98967723868206) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911015) (lf 127553751547960) (lf 16040911015) (lf 16040911015)) (node (lf 3277079) (lf 891802890870915108) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630814725) (lf 3375457) (lf 1153035867104346182) (lf 4630814725)) (node (lf 16174620817) (lf 9371900831738748370960) (lf 16174620817) (lf 16174620817)) (node (lf 132505178546321) (lf 109964048269376) (lf 132505178546321) (lf 132505178546321)) (node (lf 17114718439) (lf 1098956382188716040) (lf 17114718439) (lf 17114718439))) (node (node (lf 9961448974183116652550) (lf 9663963152) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 66524816023593) (lf 7896125284738862252062) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810635) (lf 136353804124246) (lf 1810635) (lf 1810635)) (node (lf 69827109511223) (lf 1044912086343385100) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1843359) (lf 864791188308672547) (lf 1843359) (lf 1843359)) (node (lf 55530505150469) (lf 9150593959243499175976) (lf 55530505150469) (lf 55530505150469)) (node (lf 1925351) (lf 137999849668628) (lf 1925351) (lf 1925351)) (node (lf 141304358969537) (lf 114354578178068) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 15637749927) (lf 9150296708473952649232) (lf 15637749927) (lf 15637749927)) (node (lf 59928820162573) (lf 8265096203806836424750) (lf 59928820162573) (lf 59928820162573)) (node (lf 108807751488355205487820840) (lf 1130533261996294212) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3195173) (lf 1153035864822644772) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208351879) (lf 3178861) (lf 1153056758496673872) (lf 11208351879)) (node (lf 12282388627) (lf 8264898036627138740254) (lf 12282388627) (lf 12282388627)) (node (lf 14295916741) (lf 117660629778496) (lf 14295916741) (lf 14295916741)) (node (lf 16175194349) (lf 936838887815544840) (lf 16175194349) (lf 16175194349))) (node (node (lf 1224988445433233416) (lf 10940039198) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1564827) (lf 136350046027806) (lf 1564827) (lf 1564827)) (node (lf 794717) (lf 90170355646472) (lf 794717) (lf 794717)) (node (lf 135805995245751) (lf 1044912086343680012) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 88253503491431971867082756) (lf 12886237248) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56630687899719) (lf 7527091331768779194412) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315693637) (lf 129752774836246) (lf 7315693637) (lf 7315693637)) (node (lf 3285391) (lf 936838887815544854) (lf 3285391) (lf 3285391))) (node (node (lf 11068532857727317475340) (lf 9150359758868735950864) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8707800064226900869260) (lf 7527136372163099492404) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9150666052579048063144) (lf 140754334302278) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3359023) (lf 1153049059096592422) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 286727) (lf 3522881) (lf 1108015258624950328) (lf 286727)) (node (lf 11745452199) (lf 7822239221555506102288) (lf 11745452199) (lf 11745452199)) (node (lf 1712209) (lf 7822284278442500816950) (lf 1712209) (lf 1712209)) (node (lf 132507057873069) (lf 1071986464089030764) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3020005387) (lf 3342711) (lf 3020005387) (lf 3020005387)) (node (lf 1499191) (lf 9150368773764572102686) (lf 1499191) (lf 1499191)) (node (lf 14430150857) (lf 123158724870216) (lf 14430150857) (lf 14430150857)) (node (lf 111830139851395719213236274) (lf 1062957271447273480) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 30238650327059) (lf 810742494416699427) (lf 30238650327059) (lf 30238650327059)) (node (lf 12953575607) (lf 7896026211044618059816) (lf 12953575607) (lf 12953575607)) (node (lf 17114587295) (lf 698136016963354636) (lf 17114587295) (lf 17114587295)) (node (lf 16712130805) (lf 1044913185855029262) (lf 16712130805) (lf 16712130805))) (node (node (lf 88859811120682653817520134) (lf 14227767363) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120437257) (lf 8265105209906579554348) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986864231) (lf 1044926383417786406) (lf 7986864231) (lf 7986864231)) (node (lf 3375377) (lf 1044949469739221014) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1597587) (lf 3457357) (lf 8707908145663846449220) (lf 1597587)) (node (lf 16174669993) (lf 9150485859658302554128) (lf 16174669993) (lf 16174669993)) (node (lf 14027432137) (lf 116560447045686) (lf 14027432137) (lf 14027432137)) (node (lf 69826572574767) (lf 738667307118723080) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 918813498284261508) (lf 783705503086960656) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 135252212596902) (lf 7822284265248361283614) (lf 135252212596902) (lf 135252212596902)) (node (lf 2040033) (lf 8265105231896812109908) (lf 2040033) (lf 2040033)) (node (lf 136905641205941) (lf 1099005860212703240) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 156136825323532) (lf 864786796906020910) (lf 156136825323532) (lf 156136825323532)) (node (lf 1581245) (lf 109962437656616) (lf 1581245) (lf 1581245)) (node (lf 942181) (lf 85221680791566) (lf 942181) (lf 942181)) (node (lf 1720444884832141406) (lf 936826793187803150) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 22542605918217) (lf 16107724912) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 7527136368864564609070) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266164902) (lf 138004682096696) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391773) (lf 140748494667812) (lf 3391773) (lf 3391773)))) (node (node (node (lf 107763146522757) (lf 3490145) (lf 9076861042636729712710) (lf 107763146522757)) (node (lf 1080959579624636560) (lf 9371954874934276915216) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 7718215763) (lf 8265060184905422045248) (lf 7718215763) (lf 7718215763)) (node (lf 1974385) (lf 114354578161672) (lf 1974385) (lf 1974385))) (node (node (lf 11745239183) (lf 1143993478645309456) (lf 11745239183) (lf 11745239183)) (node (lf 499763) (lf 7896161313535881281566) (lf 499763) (lf 499763)) (node (lf 1827019) (lf 136354475212896) (lf 1827019) (lf 1827019)) (node (lf 69826975031351) (lf 738667308461096972) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 15101075601) (lf 12215148598) (lf 15101075601) (lf 15101075601)) (node (lf 125907840344261) (lf 136350717116456) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 138002668584980) (lf 1990891) (lf 1990891)) (node (lf 1157564758855909600) (lf 134148203675668) (lf 1157564758855909600) (lf 1157564758855909600))) (node (node (lf 3154485291) (lf 7527028265980833103888) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114897932) (lf 123156980039726) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 108807751488355205353373736) (lf 140750642962500) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3326245) (lf 1153052357497307172) (lf 3326245) (lf 3326245)))) (node (node (node (lf 22541129293831) (lf 3162479) (lf 9076870070726705397868) (lf 22541129293831)) (node (lf 1482805) (lf 9371702681051725103134) (lf 1482805) (lf 1482805)) (node (lf 134705007206597) (lf 9371954901322555981888) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419363537) (lf 91263223513096) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 9731956877) (lf 864783498371137576) (lf 9731956877) (lf 9731956877)) (node (lf 2056371) (lf 8264925063722461151272) (lf 2056371) (lf 2056371)) (node (lf 14832804045) (lf 10402332680) (lf 14832804045) (lf 14832804045)) (node (lf 9372063017957968363734) (lf 8560172032700990390284) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 95119098552453) (lf 918844288233209928) (lf 95119098552453) (lf 95119098552453)) (node (lf 12027736550504384708614) (lf 7822284272944942678060) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6778560549) (lf 138005219033110) (lf 6778560549) (lf 6778560549)) (node (lf 3449251) (lf 936839987327189014) (lf 3449251) (lf 3449251))) (node (node (lf 11611234445) (lf 7822203192758487072784) (lf 11611234445) (lf 11611234445)) (node (lf 14027415751) (lf 8855301945472603127860) (lf 14027415751) (lf 14027415751)) (node (lf 9150666052578913616040) (lf 1130533262801600592) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3359031) (lf 891820483057057848) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 140753863868472) (lf 1106053)) (node (lf 12819226767) (lf 9371765723749927010320) (lf 12819226767) (lf 12819226767)) (node (lf 62128917192781) (lf 105565330604086) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057627309) (lf 1108015258960576620) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 42334217707533) (lf 3219847) (lf 42334217707533) (lf 42334217707533)) (node (lf 65424767508503) (lf 7527082316872943042590) (lf 65424767508503) (lf 65424767508503)) (node (lf 1843415) (lf 139651399532616) (lf 1843415) (lf 1843415)) (node (lf 16577880243) (lf 140750642249736) (lf 16577880243) (lf 16577880243))) (node (node (lf 47832447049751) (lf 918828892922937388) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819292319) (lf 9371765736944066543656) (lf 12819292319) (lf 12819292319)) (node (lf 193520556818524) (lf 882790748511567884) (lf 193520556818524) (lf 193520556818524)) (node (lf 17249018101) (lf 1107963581577740302) (lf 17249018101) (lf 17249018101))) (node (node (lf 127005875314855) (lf 1117010363385823299) (lf 127005875314855) (lf 127005875314855)) (node (lf 12101532530700077006856) (lf 9150666019036560490540) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7986798631) (lf 1130534359494672422) (lf 7986798631) (lf 7986798631)) (node (lf 3522833) (lf 140751447654422) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1409359877) (lf 3539285) (lf 9076861041537218084932) (lf 1409359877)) (node (lf 12953428137) (lf 8855355968876922372112) (lf 12953428137) (lf 12953428137)) (node (lf 16174948553) (lf 9371954895824997842998) (lf 16174948553) (lf 16174948553)) (node (lf 140203907735787) (lf 1044912086343319560) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 918828891648401540) (lf 918841536031588368) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 31339772813353) (lf 105563719991326) (lf 31339772813353) (lf 31339772813353)) (node (lf 761939) (lf 9371954912317672259668) (lf 761939) (lf 761939)) (node (lf 1117027414004498612) (lf 140753326931976) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 157232243326990) (lf 11678277678) (lf 157232243326990) (lf 157232243326990)) (node (lf 614467) (lf 8855355982071061905448) (lf 614467) (lf 614467)) (node (lf 876611) (lf 936833944174329870) (lf 876611) (lf 876611)) (node (lf 141304358953151) (lf 1153030365788028942) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 57727112241161) (lf 1144050653250650179) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679563) (lf 9150449847353957941294) (lf 1679563) (lf 1679563)) (node (lf 62129454227529) (lf 17181925432) (lf 62129454227529) (lf 62129454227529)) (node (lf 3522845) (lf 8781532974780047196196) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617319431) (lf 3195235) (lf 8707908152260916215888) (lf 2617319431)) (node (lf 1466419) (lf 9372062961325334003728) (lf 1466419) (lf 1466419)) (node (lf 16309215443) (lf 9371864829330008408128) (lf 16309215443) (lf 16309215443)) (node (lf 62129722695761) (lf 107756703105032) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11745222791) (lf 774708756708950046) (lf 11745222791) (lf 11745222791)) (node (lf 1414197357230571562) (lf 9371900839435329765406) (lf 1414197357230571562) (lf 1414197357230571562)) (node (lf 2056403) (lf 139654620758136) (lf 2056403) (lf 2056403)) (node (lf 140204444672231) (lf 8707601870102859120652) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 352291) (lf 918839888039215168) (lf 352291) (lf 352291)) (node (lf 125907840311429) (lf 7084360466799689891884) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990819) (lf 138004682096660) (lf 1990819) (lf 1990819)) (node (lf 9482770504547611443392) (lf 1044949469739221012) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 11611234443) (lf 92368640737296) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323589) (lf 139649654702126) (lf 130306155323589) (lf 130306155323589)) (node (lf 136905372803301) (lf 1044943975603830854) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260711) (lf 1062940778772758566) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9740205138888510980100) (lf 3309935) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 64325255864357) (lf 7379472335485979164702) (lf 64325255864357) (lf 64325255864357)) (node (lf 65427317907479) (lf 136352327729216) (lf 65427317907479) (lf 65427317907479)) (node (lf 132507057856721) (lf 140748628738056) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14026940559) (lf 918841537642201128) (lf 14026940559) (lf 14026940559)) (node (lf 9224227824150015983770) (lf 9371729708147047514152) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523620447) (lf 114359611817992) (lf 8523620447) (lf 8523620447)) (node (lf 9372063017957162926262) (lf 9002947933666353479692) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 125906229502117) (lf 13422362691) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503909063) (lf 105564659515436) (lf 15503909063) (lf 15503909063)) (node (lf 15638241445) (lf 90170355810340) (lf 15638241445) (lf 15638241445)) (node (lf 3383707) (lf 134148203675670) (lf 3383707) (lf 3383707))) (node (node (lf 12684992653) (lf 95667175669776) (lf 12684992653) (lf 12684992653)) (node (lf 14027382927) (lf 9150485879449511854132) (lf 14027382927) (lf 14027382927)) (node (lf 15906726091) (lf 1130538760359821392) (lf 15906726091) (lf 15906726091)) (node (lf 3211577) (lf 1098986069003108408) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 9002902928456405270596) (lf 1597573)) (node (lf 131403384938639) (lf 8265006115321614434320) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750363153) (lf 9150485880549023481910) (lf 53331750363153) (lf 53331750363153)) (node (lf 8855504637150434525356) (lf 1130537662861443182) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 81000834017446539126980612) (lf 3408255) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11437233557518980268054) (lf 9150395795362336374814) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 15101239497) (lf 117661435084876) (lf 15101239497) (lf 15101239497)) (node (lf 66528306159669) (lf 1107994367903711240) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10256777044239291965458) (lf 11543085091) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 17114325151) (lf 8265006128515753967656) (lf 17114325151) (lf 17114325151)) (node (lf 1843423) (lf 1130517865075179532) (lf 1843423) (lf 1843423)) (node (lf 1007731) (lf 7674584203072756809742) (lf 1007731) (lf 1007731))) (node (node (lf 127005875298439) (lf 14362894422) (lf 127005875298439) (lf 127005875298439)) (node (lf 14027399367) (lf 9372062976718496792620) (lf 14027399367) (lf 14027399367)) (node (lf 15638257863) (lf 140754334040102) (lf 15638257863) (lf 15638257863)) (node (lf 3326229) (lf 747687701855387684) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483134469) (lf 3539287) (lf 8560226107782356140102) (lf 2483134469)) (node (lf 16174817453) (lf 8265096187314162008080) (lf 16174817453) (lf 16174817453)) (node (lf 16174948497) (lf 139650191573046) (lf 16174948497) (lf 16174948497)) (node (lf 140203907735727) (lf 738668406630367240) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 25840603766799) (lf 1008895936393117712) (lf 25840603766799) (lf 25840603766799)) (node (lf 66524279136297) (lf 9150485867354883948574) (lf 66524279136297) (lf 66524279136297)) (node (lf 1007711) (lf 136353669906516) (lf 1007711) (lf 1007711)) (node (lf 1117027413064843444) (lf 6124958620587021942796) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 12819095695) (lf 1080971125033140276) (lf 12819095695) (lf 12819095695)) (node (lf 1663171) (lf 116559507521576) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 1130533258372415502) (lf 1925349) (lf 1925349)) (node (lf 9445881521099197104318) (lf 1153049057485979662) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 57728185999369) (lf 6346391609265000529936) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663115) (lf 8855355985369596788782) (lf 1663115) (lf 1663115)) (node (lf 66528037642281) (lf 1130517868833275972) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473695) (lf 8707800041680603316260) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764852231) (lf 3260777) (lf 9076861048134287851600) (lf 4764852231)) (node (lf 92487031301390908245950482) (lf 6715371534432717832222) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1744981) (lf 116561118134336) (lf 1744981) (lf 1744981)) (node (lf 1657386792662138960) (lf 17180049416) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 9346855575561) (lf 963877533244899358) (lf 9346855575561) (lf 9346855575561)) (node (lf 1548443) (lf 9150593953745941037086) (lf 1548443) (lf 1548443)) (node (lf 9224371956932425629850) (lf 85221680726024) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775440055) (lf 7674593209172499939340) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1400995) (lf 1080969471201902627) (lf 1400995) (lf 1400995)) (node (lf 8412634141899923931268) (lf 98967589650476) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 16844783638) (lf 7852597349) (lf 7852597349)) (node (lf 3195139) (lf 140753863868436) (lf 3195139) (lf 3195139))) (node (node (lf 1417261) (lf 7379472327789397770256) (lf 1417261) (lf 1417261)) (node (lf 130306960629957) (lf 8264961099116549947444) (lf 130306960629957) (lf 130306960629957)) (node (lf 136905372803273) (lf 1130534361642156102) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375405) (lf 9002947947960004640806) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9740205152083120300036) (lf 3482023) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 134702322573477) (lf 8264916051025648255006) (lf 134702322573477) (lf 134702322573477)) (node (lf 12618104422856248672278) (lf 112163608428616) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16175177937) (lf 127550328602632) (lf 16175177937) (lf 16175177937))) (node (node (lf 1543675923) (lf 1080956280485314600) (lf 1543675923) (lf 1543675923)) (node (lf 532541) (lf 7822230227550390878248) (lf 532541) (lf 532541)) (node (lf 8523603999) (lf 129752774836232) (lf 8523603999) (lf 8523603999)) (node (lf 66528440393785) (lf 1153051256375050252) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 8412526037914533249156) (lf 1080976071694614604) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 8265060173910305767468) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 1062939682415673380) (lf 16443547845) (lf 16443547845)) (node (lf 3293449) (lf 1062957271447273494) (lf 3293449) (lf 3293449))) (node (node (lf 8707709974640019669132) (lf 7527082309176361648144) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966907023) (lf 117659824472116) (lf 14966907023) (lf 14966907023)) (node (lf 62129722712141) (lf 1130533264412213352) (lf 62129722712141) (lf 62129722712141)) (node (lf 3391803) (lf 140750776483896) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 90117) (lf 3440961) (lf 1099005860212703288) (lf 90117)) (node (lf 1360147563759878182) (lf 7084369458605781860368) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 1071978771065159822) (lf 139650057355316) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 13429734148749317144652) (lf 1130538761970434152) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 7453250302387237781643) (lf 3211639) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134152566751396) (lf 6715398556030482104350) (lf 134152566751396) (lf 134152566751396)) (node (lf 135804116164807) (lf 9371909869724328706120) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445818464107210014928) (lf 891820483057057800) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5704425477) (lf 1144006672785104936) (lf 5704425477) (lf 5704425477)) (node (lf 12953559213) (lf 7379517376979811090472) (lf 12953559213) (lf 12953559213)) (node (lf 14967038111) (lf 138005219033096) (lf 14967038111) (lf 14967038111)) (node (lf 1693419988130267192) (lf 882783596853772302) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 56628540203047) (lf 13691805772) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120453641) (lf 8855392013067104190508) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986815079) (lf 1130511269750145062) (lf 7986815079) (lf 7986815079)) (node (lf 3162383) (lf 1071965570347876374) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335435) (lf 3342663) (lf 9002947964452679057476) (lf 1335435)) (node (lf 16174669997) (lf 7527172381168909221904) (lf 16174669997) (lf 16174669997)) (node (lf 12396716465226405969936) (lf 8265096208204882935862) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 69826572574827) (lf 140753998405750) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 112711552868493) (lf 878288798419763216) (lf 112711552868493) (lf 112711552868493)) (node (lf 104465887019174) (lf 100066161770526) (lf 104465887019174) (lf 104465887019174)) (node (lf 2040021) (lf 131955086458956) (lf 2040021) (lf 2040021)) (node (lf 136905641320629) (lf 1107999865461932040) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1269899) (lf 1144021519279570988) (lf 1269899) (lf 1269899)) (node (lf 21475369020) (lf 8265042157312772997160) (lf 21475369020) (lf 21475369020)) (node (lf 2105569) (lf 1130537656284774412) (lf 2105569) (lf 2105569)) (node (lf 2089087) (lf 8560036925811680657422) (lf 2089087) (lf 2089087))) (node (node (lf 8486322024707295297670) (lf 15033983072) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638012101) (lf 7379517380278345973806) (lf 15638012101) (lf 15638012101)) (node (lf 16577781959) (lf 138004279394360) (lf 16577781959) (lf 16577781959)) (node (lf 3293463) (lf 936838887815708708) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11074117765) (lf 3408225) (lf 9003056051943247773766) (lf 11074117765)) (node (lf 16174817425) (lf 117657408552976) (lf 16174817425) (lf 16174817425)) (node (lf 8855446076609772716176) (lf 9371846814931498893376) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 140203773452463) (lf 140747017928712) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9731956875) (lf 10939924496) (lf 9731956875) (lf 9731956875)) (node (lf 11511056563710617616424) (lf 8855355976573503766558) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 2056413) (lf 139652339056726) (lf 2056413) (lf 2056413)) (node (lf 66528440148023) (lf 1062926485121302540) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1581201) (lf 878307492667850806) (lf 1581201) (lf 1581201)) (node (lf 97926681079912863791333380) (lf 123156577386536) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 16844783636) (lf 1990887) (lf 1990887)) (node (lf 141304358904033) (lf 936838887815544852) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 15637749925) (lf 86871082516496) (lf 15637749925) (lf 15637749925)) (node (lf 59928551661581) (lf 116559910174766) (lf 59928551661581) (lf 59928551661581)) (node (lf 108807456308923179341512744) (lf 1130534361507938372) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3227941) (lf 1153049058962374692) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355835527) (lf 3195245) (lf 9076861061328427384936) (lf 13355835527)) (node (lf 16308953267) (lf 8855193846986918133790) (lf 16308953267) (lf 16308953267)) (node (lf 134704470319301) (lf 9371909865326282195008) (lf 134704470319301) (lf 134704470319301)) (node (lf 141303419363561) (lf 1044925280483049480) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1225023080250851340) (lf 10603749406) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 2056383) (lf 139648580960286) (lf 2056383) (lf 2056383)) (node (lf 761941) (lf 137999715434504) (lf 761941) (lf 761941)) (node (lf 140204310323415) (lf 1062926485121597452) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 88255274378863047984037892) (lf 12885450816) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027664485213765386246) (lf 8264961094718503436332) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7315693605) (lf 138004547862550) (lf 7315693605) (lf 7315693605)) (node (lf 3293443) (lf 1044925280483049494) (lf 3293443) (lf 3293443))) (node (node (lf 11068532865973856059404) (lf 94567664025616) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8707854109071898132620) (lf 7822284277342989189172) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8855486620552901755048) (lf 1044949473161969744) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3457327) (lf 9076861025044543668262) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 548871) (lf 3547567) (lf 140753326932024) (lf 548871)) (node (lf 12819226791) (lf 8264961079325340647440) (lf 12819226791) (lf 12819226791)) (node (lf 53331750395977) (lf 8265006136212335362102) (lf 53331750395977) (lf 53331750395977)) (node (lf 130307900154029) (lf 1130534364192292972) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1140957189) (lf 3424633) (lf 1140957189) (lf 1140957189)) (node (lf 31339772796967) (lf 95668115193886) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711868629) (lf 9150666034429723279432) (lf 16711868629) (lf 16711868629)) (node (lf 16577896691) (lf 1071964470836232200) (lf 16577896691) (lf 16577896691))) (node (node (lf 47830836371475) (lf 864785690750451747) (lf 47830836371475) (lf 47830836371475)) (node (lf 12953575599) (lf 8264961092519480180776) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 137998104690700) (lf 1843297) (lf 1843297)) (node (lf 17249018103) (lf 1062927584632946702) (lf 17249018103) (lf 17249018103))) (node (node (lf 88859811120685952352403462) (lf 14228676692) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259970569) (lf 117659287601196) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927751) (lf 1130531060959739942) (lf 7449927751) (lf 7449927751)) (node (lf 3408145) (lf 1071971067906097174) (lf 3408145) (lf 3408145)))) (node (node (node (lf 7158066364012550996100) (lf 3178833) (lf 9076843027138708570180) (lf 7158066364012550996100)) (node (lf 12953444497) (lf 109960827043856) (lf 12953444497) (lf 12953444497)) (node (lf 15101206733) (lf 117659958689846) (lf 15101206733) (lf 15101206733)) (node (lf 13503584177088541573222) (lf 76969572139016) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 7527046280383705464964) (lf 864780748316999696) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 135252682399910) (lf 7896071241543333707806) (lf 135252682399910) (lf 135252682399910)) (node (lf 2040009) (lf 117661971955796) (lf 2040009) (lf 2040009)) (node (lf 136905641074869) (lf 1108013059601661960) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 156136825651220) (lf 918829992434565166) (lf 156136825651220) (lf 156136825651220)) (node (lf 2105537) (lf 9371846801737359360040) (lf 2105537) (lf 2105537)) (node (lf 827459) (lf 137998238924814) (lf 827459) (lf 827459)) (node (lf 1720444884832075870) (lf 1044913185855307790) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 57727112241189) (lf 16644333688) (lf 57727112241189) (lf 57727112241189)) (node (lf 7181279307) (lf 7822284274044454305838) (lf 7181279307) (lf 7181279307)) (node (lf 1908841) (lf 138005084799032) (lf 1908841) (lf 1908841)) (node (lf 3440925) (lf 7674728330355460833316) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1105927) (lf 3514795) (lf 1153051260267364422) (lf 1105927)) (node (lf 1080969475363537040) (lf 9150666003643397701648) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 14430150867) (lf 8855355995265201438784) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946281) (lf 127550328307720) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671480971) (lf 1144003925214478352) (lf 10671480971) (lf 10671480971)) (node (lf 499755) (lf 8855392005370522796062) (lf 499755) (lf 499755)) (node (lf 2056415) (lf 9372063005305799114848) (lf 2056415) (lf 2056415)) (node (lf 113038991888536552793096246) (lf 7231862344203410636812) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 123158188507280) (lf 12214362166) (lf 123158188507280) (lf 123158188507280)) (node (lf 112713432342661) (lf 9372062974519473537064) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 138004279394324) (lf 1925315) (lf 1925315)) (node (lf 1157564758855909568) (lf 17180327956) (lf 1157564758855909568) (lf 1157564758855909568))) (node (node (lf 3154468875) (lf 7822176171160722800656) (lf 3154468875) (lf 3154468875)) (node (lf 114912724082885) (lf 131953073193006) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789404873) (lf 140754334285892) (lf 132506789404873) (lf 132506789404873)) (node (lf 3162407) (lf 1153055656032239652) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40133315338247) (lf 3211631) (lf 9076897092324469669996) (lf 40133315338247)) (node (lf 31339638579237) (lf 6420241643651337650206) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098999269653364932) (lf 9150666030031676768320) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17248952559) (lf 891803990382395400) (lf 17248952559) (lf 17248952559))) (node (node (lf 9731956877) (lf 900812289282998307) (lf 9731956877) (lf 9731956877)) (node (lf 1400987) (lf 8855220874082240544808) (lf 1400987) (lf 1400987)) (node (lf 123160135106764) (lf 16844783624) (lf 123160135106764) (lf 123160135106764)) (node (lf 9372063017957968363702) (lf 1153029266142167052) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 125905692598437) (lf 963880284506996808) (lf 125905692598437) (lf 125905692598437)) (node (lf 14430052551) (lf 7896071249239915102252) (lf 14430052551) (lf 14430052551)) (node (lf 15906709733) (lf 17181925398) (lf 15906709733) (lf 15906709733)) (node (lf 3482023) (lf 140748628738070) (lf 3482023) (lf 3482023))) (node (node (lf 12684992677) (lf 8264925050528321617936) (lf 12684992677) (lf 12684992677)) (node (lf 14027415695) (lf 105565196386356) (lf 14027415695) (lf 14027415695)) (node (lf 7449976939) (lf 1130534362313244752) (lf 7449976939) (lf 7449976939)) (node (lf 3424567) (lf 936856480001851448) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3260741) (lf 140753998102584) (lf 1138821)) (node (lf 16040583343) (lf 7379562399781945344016) (lf 16040583343) (lf 16040583343)) (node (lf 53331750395921) (lf 9371810780636921724982) (lf 53331750395921) (lf 53331750395921)) (node (lf 130307497500845) (lf 1130538762238869612) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3020005381) (lf 3416479) (lf 3020005381) (lf 3020005381)) (node (lf 30239992635415) (lf 7896017198347805163550) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711868617) (lf 116561923440716) (lf 16711868617) (lf 16711868617)) (node (lf 9224480056519836713138) (lf 936857579513495560) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 47832446984199) (lf 1008900885470511148) (lf 47832446984199) (lf 47832446984199)) (node (lf 17114325175) (lf 7527136365566029725736) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401457348688) (lf 1130511268005314572) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 16712114409) (lf 140747017994254) (lf 16712114409) (lf 16712114409))) (node (node (lf 127004935774343) (lf 14362001443) (lf 127004935774343) (lf 127004935774343)) (node (lf 114912455614661) (lf 131952938975276) (lf 114912455614661) (lf 114912455614661)) (node (lf 6912794663) (lf 1130537658029604902) (lf 6912794663) (lf 6912794663)) (node (lf 3178773) (lf 140753058463766) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483101701) (lf 3359063) (lf 1153051260133146692) (lf 2483101701)) (node (lf 11611218065) (lf 9150503874056812068880) (lf 11611218065) (lf 11611218065)) (node (lf 14027399313) (lf 9150666024534118629430) (lf 14027399313) (lf 14027399313)) (node (lf 16175194347) (lf 1062926485121237000) (lf 16175194347) (lf 16175194347))) (node (node (lf 1171471) (lf 954842291477176336) (lf 1171471) (lf 1171471)) (node (lf 66524279136309) (lf 9371810767442782191646) (lf 66524279136309) (lf 66524279136309)) (node (lf 761931) (lf 9150666041026793046100) (lf 761931) (lf 761931)) (node (lf 1117027414004367540) (lf 140753461166088) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 157236471259158) (lf 11677491246) (lf 157236471259158) (lf 157236471259158)) (node (lf 680003) (lf 9150503887250951602216) (lf 680003) (lf 680003)) (node (lf 942147) (lf 1044920335231418382) (lf 942147) (lf 942147)) (node (lf 9445881521099734106334) (lf 9002947934765865107470) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 31338833158153) (lf 17046986878) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772262603) (lf 105564793733166) (lf 15772262603) (lf 15772262603)) (node (lf 66527500738633) (lf 891820488761327684) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359007) (lf 1153029267752779812) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764803079) (lf 3342691) (lf 9003056057440805912656) (lf 4764803079)) (node (lf 3691421747) (lf 139647641436176) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 8265096213702441074752) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488510992464) (lf 108856348950536) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11745353871) (lf 864780749256523806) (lf 11745353871) (lf 11745353871)) (node (lf 1564861) (lf 8855401012569777553438) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 129752774959212) (lf 1728667) (lf 1728667)) (node (lf 140204444672215) (lf 9002749775282748817420) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 417827) (lf 963875879145439267) (lf 417827) (lf 417827)) (node (lf 125908377182341) (lf 8264952087519248678956) (lf 125908377182341) (lf 125908377182341)) (node (lf 8929278100447367282850) (lf 138005219033108) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1157561459784024256) (lf 1098992666072973332) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 15772000427) (lf 9371702673355143708688) (lf 15772000427) (lf 15772000427)) (node (lf 114912724033677) (lf 7379517383576880857140) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789388457) (lf 1130531063107223622) (lf 132506789388457) (lf 132506789388457)) (node (lf 3309863) (lf 1098969576328593446) (lf 3309863) (lf 3309863)))) (node (node (node (lf 79791760605864921497911300) (lf 3342703) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 64325255864341) (lf 7527046288075924013086) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426780905495) (lf 9372062987713613070400) (lf 65426780905495) (lf 65426780905495)) (node (lf 16175177961) (lf 107756703383560) (lf 16175177961) (lf 16175177961))) (node (node (lf 1187981) (lf 954870334661230632) (lf 1187981) (lf 1187981)) (node (lf 1548349) (lf 6715425583125804515368) (lf 1548349) (lf 1548349)) (node (lf 6510338079) (lf 138002668584968) (lf 6510338079) (lf 6510338079)) (node (lf 9372058511608756486326) (lf 9076734909961325903884) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 6641602578041397330052) (lf 13423370312) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14430036103) (lf 9371810775139363586092) (lf 14430036103) (lf 14430036103)) (node (lf 16443613413) (lf 137999715598372) (lf 16443613413) (lf 16443613413)) (node (lf 3178761) (lf 891820483057057814) (lf 3178761) (lf 3178761))) (node (node (lf 15906349229) (lf 9371729694952907980816) (lf 15906349229) (lf 15906349229)) (node (lf 16040730767) (lf 109963242962996) (lf 16040730767) (lf 16040730767)) (node (lf 15906726059) (lf 140751448268880) (lf 15906726059) (lf 15906726059)) (node (lf 3277113) (lf 936857579513495608) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1138823) (lf 3211591) (lf 9076689904751377694788) (lf 1138823)) (node (lf 8781505959233624260750) (lf 8855301925681393827856) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843385361) (lf 109963377180726) (lf 62127843385361) (lf 62127843385361)) (node (lf 1080994218401956012) (lf 1130538762373087342) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 95117487743115) (lf 3441023) (lf 95117487743115) (lf 95117487743115)) (node (lf 11437512781245968695334) (lf 98966650126366) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 16711950549) (lf 9371909871923351961676) (lf 16711950549) (lf 16711950549)) (node (lf 66528306044981) (lf 140750776483848) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 10256777044238822162438) (lf 11544059948) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1581121) (lf 9150449844055423057960) (lf 1581121) (lf 1581121)) (node (lf 1843421) (lf 1044920335097200652) (lf 1843421) (lf 1843421)) (node (lf 1007723) (lf 8560027918612425900046) (lf 1007723) (lf 1007723))) (node (node (lf 6715398561535624495238) (lf 1144031966183538774) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 128107132035271) (lf 139649520484396) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257831) (lf 138001863180344) (lf 15638257831) (lf 15638257831)) (node (lf 3162391) (lf 7674593222366639472676) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630618117) (lf 3359067) (lf 8707800060372300988486) (lf 4630618117)) (node (lf 16174653585) (lf 8855391997673941401616) (lf 16174653585) (lf 16174653585)) (node (lf 132505178579145) (lf 7527172407557188288576) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194287) (lf 747675606019325960) (lf 16175194287) (lf 16175194287))) (node (node (lf 25840603750411) (lf 1080971122617221136) (lf 25840603750411) (lf 25840603750411)) (node (lf 35737953542185) (lf 109961766567966) (lf 35737953542185) (lf 35737953542185)) (node (lf 12765696389844770111562) (lf 139652204838996) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 2023543) (lf 639588116658765836) (lf 2023543) (lf 2023543))) (node (node (lf 999903581552459918) (lf 12080930868) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1728707) (lf 9150548923247225389096) (lf 1728707) (lf 1728707)) (node (lf 1990885) (lf 140747891392526) (lf 1990885) (lf 1990885)) (node (lf 9408965512754617893054) (lf 9076861011850404134926) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10920940888539839889416) (lf 6641539514444890226704) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1679437) (lf 9150503890549486485550) (lf 1679437) (lf 1679437)) (node (lf 62129453998121) (lf 1044942876092203076) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490079) (lf 8781587017975575740452) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617434119) (lf 3309929) (lf 1153051260938453072) (lf 2617434119)) (node (lf 12282405043) (lf 7084306415907579953182) (lf 12282405043) (lf 12282405043)) (node (lf 64327135043605) (lf 9371900858127027437632) (lf 64327135043605) (lf 64327135043605)) (node (lf 1657386792527921232) (lf 747687700647411720) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 44531361898509) (lf 1080971123556745246) (lf 44531361898509) (lf 44531361898509)) (node (lf 2056381) (lf 123155906297886) (lf 2056381) (lf 2056381)) (node (lf 1810525) (lf 137998238859272) (lf 1810525) (lf 1810525)) (node (lf 136905775308983) (lf 1153012773467504652) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1466531) (lf 1080969474624847936) (lf 1466531) (lf 1466531)) (node (lf 8412670170696942895236) (lf 9371756731943835041836) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 138001863180310) (lf 7047258181) (lf 7047258181)) (node (lf 3219847) (lf 140753998102548) (lf 3219847) (lf 3219847))) (node (node (lf 59926403915789) (lf 7527046280379342618640) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886822541) (lf 9150404814656219037748) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905372803241) (lf 1130537660177088582) (lf 136905372803241) (lf 136905372803241)) (node (lf 3391789) (lf 9076734924254977064998) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1006739467) (lf 3506547) (lf 1006739467) (lf 1006739467)) (node (lf 134702859460773) (lf 8855211861385427648542) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430134471) (lf 8855392028460266979400) (lf 14430134471) (lf 14430134471)) (node (lf 141303419314385) (lf 129749620293640) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 115460667555987) (lf 1080971124227833896) (lf 115460667555987) (lf 115460667555987)) (node (lf 4094074925) (lf 8264952085320225423400) (lf 4094074925) (lf 4094074925)) (node (lf 1843423) (lf 138004547862536) (lf 1843423) (lf 1843423)) (node (lf 66528440295481) (lf 1153055654421626892) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 8412526040113556504708) (lf 1080976073842098252) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453701) (lf 9150503889449974857772) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547813) (lf 1130537657895387172) (lf 16443547813) (lf 16443547813)) (node (lf 3326217) (lf 1071964470836232214) (lf 3326217) (lf 3326217))) (node (node (lf 1433647) (lf 8264952072126085890064) (lf 1433647) (lf 1433647)) (node (lf 16040648847) (lf 9150593965840568942644) (lf 16040648847) (lf 16040648847)) (node (lf 62129722712109) (lf 1071984265065775208) (lf 62129722712109) (lf 62129722712109)) (node (lf 3473723) (lf 1044949469739221048) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 155653) (lf 3473729) (lf 140753058463800) (lf 155653)) (node (lf 1360147563759878158) (lf 7379517363785671557136) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 1071978771065127054) (lf 7379562420672666271798) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 110016382146554406048989228) (lf 140753058881640) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 1098981675319574692) (lf 7084333437505344225310) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1108007568553951430) (lf 8855446071655795523656) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1990771) (lf 936856480001851400) (lf 1990771) (lf 1990771))) (node (node (lf 5704687637) (lf 1144021519011135528) (lf 5704687637) (lf 5704687637)) (node (lf 12685058221) (lf 7527091329569755938856) (lf 12685058221) (lf 12685058221)) (node (lf 2089183) (lf 17181138952) (lf 2089183) (lf 2089183)) (node (lf 141303956300021) (lf 891790796242731022) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 88858040197222780681601030) (lf 1080980471888609364) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729259986953) (lf 116559775957036) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274567) (lf 1130512369261789222) (lf 7047274567) (lf 7047274567)) (node (lf 3211535) (lf 1107994367903711254) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597579) (lf 3457353) (lf 9076734940747651481668) (lf 1597579)) (node (lf 12953444521) (lf 7822320286348798918672) (lf 12953444521) (lf 12953444521)) (node (lf 12396716473473078722576) (lf 8855392018564662329398) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 62129856929839) (lf 140754334695542) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 112711552835717) (lf 756683906732064784) (lf 112711552835717) (lf 112711552835717)) (node (lf 1107989974220161190) (lf 7379562407478526738462) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16711950537) (lf 9372026965513663807564) (lf 16711950537) (lf 16711950537)) (node (lf 134706483601589) (lf 140751447654408) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 4093812749) (lf 819750794189783086) (lf 4093812749) (lf 4093812749)) (node (lf 21475369016) (lf 8855337967672552390696) (lf 21475369016) (lf 21475369016)) (node (lf 17248821457) (lf 140747891376140) (lf 17248821457) (lf 17248821457)) (node (lf 14093884496544902529118) (lf 1153012773601722382) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1384489) (lf 16107462768) (lf 1384489) (lf 1384489)) (node (lf 15638077641) (lf 7896026214343152943150) (lf 15638077641) (lf 15638077641)) (node (lf 16577781927) (lf 129752774836280) (lf 16577781927) (lf 16577781927)) (node (lf 3326231) (lf 1044925280483213348) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221601413) (lf 3440993) (lf 9076843028238220197958) (lf 13221601413)) (node (lf 864786797510852752) (lf 9150593946049359642640) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 1728595) (lf 7822338327135587500096) (lf 1728595) (lf 1728595)) (node (lf 17114718383) (lf 107756703088648) (lf 17114718383) (lf 17114718383))) (node (node (lf 9731956871) (lf 9664225296) (lf 9731956871) (lf 9731956871)) (node (lf 11511308765289750364200) (lf 9150503881753393463326) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1810587) (lf 9150666047623862812768) (lf 1810587) (lf 1810587)) (node (lf 69826975260759) (lf 738667307118805004) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1843345) (lf 1080971125167358006) (lf 1843345) (lf 1843345)) (node (lf 97926681115941660810297348) (lf 9371954888128416448552) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 138001863180308) (lf 1892547) (lf 1892547)) (node (lf 141304358904001) (lf 140748628738068) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 127554691580068) (lf 6420223621556246741008) (lf 127554691580068) (lf 127554691580068)) (node (lf 100344237589254090412032012) (lf 117659421818926) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 108807751456828358694338600) (lf 1130537660042870852) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3260709) (lf 9076861023945032040484) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13356032135) (lf 3244397) (lf 1153055660595642472) (lf 13356032135)) (node (lf 16308920467) (lf 9150341752166807830558) (lf 16308920467) (lf 16308920467)) (node (lf 14832804037) (lf 9150593972437638709312) (lf 14832804037) (lf 14832804037)) (node (lf 132507192074449) (lf 1071946878649925640) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1225023080250851336) (lf 13087522846) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1466539) (lf 94569274638376) (lf 1466539) (lf 1466539)) (node (lf 761933) (lf 91269867290632) (lf 761933) (lf 761933)) (node (lf 140204310323383) (lf 140746884055052) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 88255274414891845003001860) (lf 13087801408) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027736542807803314182) (lf 100067101294636) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852564549) (lf 138004682096662) (lf 7852564549) (lf 7852564549)) (node (lf 3326211) (lf 1071946878649925654) (lf 3326211) (lf 3326211))) (node (node (lf 11068532865973856010252) (lf 9371720687753653223440) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8707854107422429315212) (lf 7896071253637961613364) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9150634525732254580904) (lf 1130531063778312272) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3277107) (lf 1153051258119880742) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 286739) (lf 3178821) (lf 1099009158747635768) (lf 286739)) (node (lf 11745419407) (lf 9150404794865009737744) (lf 11745419407) (lf 11745419407)) (node (lf 62127843418185) (lf 8855301946572114755638) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057823949) (lf 1130537662727225452) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3020038157) (lf 3449251) (lf 3020038157) (lf 3020038157)) (node (lf 31339772698647) (lf 7084360459103108497438) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761493) (lf 131954818023496) (lf 1761493) (lf 1761493)) (node (lf 16443662547) (lf 1098986069003108360) (lf 16443662547) (lf 16443662547))) (node (node (lf 47832446984211) (lf 864785697394393132) (lf 47832446984211) (lf 47832446984211)) (node (lf 17114341567) (lf 9150404808059149271080) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401457348688) (lf 1130494775330652172) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 16712130793) (lf 1071934784021905422) (lf 16712130793) (lf 16712130793))) (node (node (lf 100617059377319) (lf 1080981571400237142) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729796874249) (lf 9150593961442522431532) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927719) (lf 1062940781927301158) (lf 7449927719) (lf 7449927719)) (node (lf 3440913) (lf 1098992666072973334) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1089541) (lf 3244369) (lf 1153049061109858372) (lf 1089541)) (node (lf 16174817455) (lf 9371846788543219826704) (lf 16174817455) (lf 16174817455)) (node (lf 16174948557) (lf 9150593966940080570422) (lf 16174948557) (lf 16174948557)) (node (lf 13503521126143666995246) (lf 882782497342062600) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 918828891648401546) (lf 900827137522073616) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1107989974220161190) (lf 8855301933377975222302) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1117015867253227720) (lf 9150593983432754987092) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 134705544077493) (lf 140753058463752) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 156136825651212) (lf 1116988373153112110) (lf 156136825651212) (lf 156136825651212)) (node (lf 565315) (lf 7822338313941447966760) (lf 565315) (lf 565315)) (node (lf 843843) (lf 1130494775464869902) (lf 843843) (lf 843843)) (node (lf 141304358953199) (lf 1062927584633225230) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 31338833174537) (lf 16643981379) (lf 31338833174537) (lf 31338833174537)) (node (lf 5167996939) (lf 7896071250339426730030) (lf 5167996939) (lf 5167996939)) (node (lf 66528037642343) (lf 138005219033144) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473693) (lf 8560172045895129923620) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1006706695) (lf 3539297) (lf 1153055658313941062) (lf 1006706695)) (node (lf 1080969475363504272) (lf 131951059927056) (lf 1080969475363504272) (lf 1080969475363504272)) (node (lf 16309199059) (lf 9150503900445091135552) (lf 16309199059) (lf 16309199059)) (node (lf 62129856946257) (lf 130849265844232) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11745222795) (lf 1144021517400522768) (lf 11745222795) (lf 11745222795)) (node (lf 1007677) (lf 9150539910550412492830) (lf 1007677) (lf 1007677)) (node (lf 1826971) (lf 139653010145376) (lf 1826971) (lf 1826971)) (node (lf 140204444672243) (lf 7674584201973245181964) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 303139) (lf 13087719478) (lf 303139) (lf 303139)) (node (lf 125908377247941) (lf 7084333445201925619756) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925283) (lf 129752774836244) (lf 1925283) (lf 1925283)) (node (lf 1157564758855778496) (lf 936857579513495572) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 7181033515) (lf 8264898028930557345808) (lf 7181033515) (lf 7181033515)) (node (lf 130305886871749) (lf 9372026949020989390894) (lf 130305886871749) (lf 130305886871749)) (node (lf 136904835915977) (lf 936857584546742342) (lf 136904835915977) (lf 136904835915977)) (node (lf 3211559) (lf 1153056755543883812) (lf 3211559) (lf 3211559)))) (node (node (node (lf 40134926016521) (lf 3244399) (lf 1153056760375722092) (lf 40134926016521)) (node (lf 29140480991253) (lf 6641602572536254922782) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761367) (lf 131954281152576) (lf 1761367) (lf 1761367)) (node (lf 16175194321) (lf 1044926379994693640) (lf 16175194321) (lf 16175194321))) (node (node (lf 1187983) (lf 900827139132686376) (lf 1187983) (lf 1187983)) (node (lf 2056363) (lf 9150368779262130241576) (lf 2056363) (lf 2056363)) (node (lf 1826911) (lf 138001863180296) (lf 1826911) (lf 1826911)) (node (lf 9372063017957968232630) (lf 8560226075896518934540) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 99517145063557) (lf 1080973874818842696) (lf 99517145063557) (lf 99517145063557)) (node (lf 15503794375) (lf 8855301941074556616748) (lf 15503794375) (lf 15503794375)) (node (lf 16443580645) (lf 747687708499165220) (lf 16443580645) (lf 16443580645)) (node (lf 3514795) (lf 108856349229078) (lf 3514795) (lf 3514795))) (node (node (lf 11611185293) (lf 8855220860888101011472) (lf 11611185293) (lf 11611185293)) (node (lf 14966988999) (lf 9371810779537410097204) (lf 14966988999) (lf 14966988999)) (node (lf 109412288176133265261412394) (lf 1130537660848177232) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3473719) (lf 1044942872669356088) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 7674737355146901635140) (lf 1204357)) (node (lf 16040452239) (lf 7527136352371890192400) (lf 16040452239) (lf 16040452239)) (node (lf 62127843418129) (lf 7896107283534492270646) (lf 62127843418129) (lf 62127843418129)) (node (lf 1080994218402152652) (lf 140753327317100) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 5167489029) (lf 3359103) (lf 5167489029) (lf 5167489029)) (node (lf 65424633258007) (lf 8264952079822667284510) (lf 65424633258007) (lf 65424633258007)) (node (lf 1761481) (lf 8265105227498765598796) (lf 1761481) (lf 1761481)) (node (lf 2007157) (lf 1044943972181000200) (lf 2007157) (lf 2007157))) (node (node (lf 10256632915856606773254) (lf 1008913530458210348) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819226783) (lf 7822284270745919422504) (lf 12819226783) (lf 12819226783)) (node (lf 193520556818512) (lf 1130512367516958732) (lf 193520556818512) (lf 193520556818512)) (node (lf 17249018089) (lf 6125057700878335901710) (lf 17249018089) (lf 17249018089))) (node (node (lf 100617059360903) (lf 14362632278) (lf 100617059360903) (lf 100617059360903)) (node (lf 13490512069) (lf 9372026947921477763116) (lf 13490512069) (lf 13490512069)) (node (lf 16040927463) (lf 1130538757541249062) (lf 16040927463) (lf 16040927463)) (node (lf 3195157) (lf 1108015258624950294) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630585349) (lf 3408215) (lf 1153055658179723332) (lf 4630585349)) (node (lf 16174653609) (lf 112159850332176) (lf 16174653609) (lf 16174653609)) (node (lf 16175079633) (lf 131953610063926) (lf 16175079633) (lf 16175079633)) (node (lf 16175194343) (lf 1098955282677071880) (lf 16175194343) (lf 16175194343))) (node (node (lf 17043571204107) (lf 954870333050617872) (lf 17043571204107) (lf 17043571204107)) (node (lf 35737953558569) (lf 7822320294045380313118) (lf 35737953558569) (lf 35737953558569)) (node (lf 1007709) (lf 131955623329876) (lf 1007709) (lf 1007709)) (node (lf 9150688575524852891828) (lf 140753863868424) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 157236471259150) (lf 13087653934) (lf 157236471259150) (lf 157236471259150)) (node (lf 1614019) (lf 112161460944936) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 1130531059349127182) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445881521099734106302) (lf 9076734911060837531662) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 57728185999397) (lf 17046683715) (lf 57728185999397) (lf 57728185999397)) (node (lf 13758980235) (lf 9150485876150976970798) (lf 13758980235) (lf 13758980235)) (node (lf 57731139051561) (lf 1130512371275055172) (lf 57731139051561) (lf 57731139051561)) (node (lf 3408159) (lf 7674737337554715590692) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1543626759) (lf 3178857) (lf 9076843033735778336848) (lf 1543626759)) (node (lf 3691405331) (lf 6346436652957855711262) (lf 3691405331) (lf 3691405331)) (node (lf 16309182611) (lf 8855392024062220468288) (lf 16309182611) (lf 16309182611)) (node (lf 1657386792662171752) (lf 114354578178056) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 6420178585566483398790) (lf 900827138461597726) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1548467) (lf 117658348077086) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 85221546491912) (lf 2056395) (lf 2056395)) (node (lf 140204444672183) (lf 1153011673955860492) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1351843) (lf 963877535526600768) (lf 1351843) (lf 1351843)) (node (lf 8412670172896167502018) (lf 8855247897879028072492) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 17181925396) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 140751447654420) (lf 3162371) (lf 3162371))) (node (node (lf 15772016811) (lf 6641602564839673528336) (lf 15772016811) (lf 15772016811)) (node (lf 130306960662733) (lf 7527091336166825705524) (lf 130306960662733) (lf 130306960662733)) (node (lf 136904835899561) (lf 1062958374113345606) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326247) (lf 140748628885542) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9740205152082650513412) (lf 3375473) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 64324987297813) (lf 7822194193255813709854) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104422856248672326) (lf 139650862661696) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 141303419347153) (lf 108856349229064) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14026940557) (lf 963877533915988008) (lf 14026940557) (lf 14026940557)) (node (lf 4362575925) (lf 7084360464600666636328) (lf 4362575925) (lf 4362575925)) (node (lf 8523604055) (lf 127553751547912) (lf 8523604055) (lf 8523604055)) (node (lf 2039929) (lf 1153035863212032012) (lf 2039929) (lf 2039929))) (node (node (lf 8412526040113757855906) (lf 1144024269602144328) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15503777927) (lf 7527172396562072010796) (lf 15503777927) (lf 15503777927)) (node (lf 15906676933) (lf 1044925283906158628) (lf 15906676933) (lf 15906676933)) (node (lf 3211529) (lf 936856480001851414) (lf 3211529) (lf 3211529))) (node (node (lf 15906218125) (lf 6715425569931664982032) (lf 15906218125) (lf 15906218125)) (node (lf 16040681671) (lf 9371846808334429126708) (lf 16040681671) (lf 16040681671)) (node (lf 9224444023324234301610) (lf 140754334384208) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309881) (lf 1044943972181000248) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 1153030369411907652) (lf 1204359)) (node (lf 11745468585) (lf 9150449830861283524624) (lf 11745468585) (lf 11745468585)) (node (lf 62128917192721) (lf 9371846809433940754486) (lf 62128917192721) (lf 62128917192721)) (node (lf 1067481769849749676) (lf 140754334629998) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 112709673787531) (lf 3473791) (lf 112709673787531) (lf 112709673787531)) (node (lf 11437512781245968695318) (lf 9371756724247253647390) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1843413) (lf 9150593979034708475980) (lf 1843413) (lf 1843413)) (node (lf 66528305913909) (lf 1044949469739221000) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10256777044239291965446) (lf 11543273516) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 175926223011896) (lf 105564391079976) (lf 175926223011896) (lf 175926223011896)) (node (lf 15101305041) (lf 1130531059214909452) (lf 15101305041) (lf 15101305041)) (node (lf 2089211) (lf 1153011674090078222) (lf 2089211) (lf 2089211))) (node (node (lf 8486322024707362447522) (lf 15033172003) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15638012103) (lf 7527082325669036064814) (lf 15638012103) (lf 15638012103)) (node (lf 16577847527) (lf 138001997414456) (lf 16577847527) (lf 16577847527)) (node (lf 3211543) (lf 8560036937906308562980) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483200005) (lf 3391835) (lf 9002947965552190685254) (lf 2483200005)) (node (lf 12953395345) (lf 9150539902853831098384) (lf 12953395345) (lf 12953395345)) (node (lf 132506252353741) (lf 8855337980866691924032) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114718443) (lf 78069083783176) (lf 17114718443) (lf 17114718443))) (node (node (lf 25840603750407) (lf 1116971880478695440) (lf 25840603750407) (lf 25840603750407)) (node (lf 66524816023605) (lf 9371846796239801221150) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827037) (lf 123159664394326) (lf 1827037) (lf 1827037)) (node (lf 66528440377399) (lf 9002650696090946486284) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1302673) (lf 12080144436) (lf 1302673) (lf 1302673)) (node (lf 1613893) (lf 9371909852132142661672) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 140754333843470) (lf 1876163) (lf 1876163)) (node (lf 141304358969585) (lf 1153051256509267982) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 11342766245) (lf 7379409277394614468624) (lf 11342766245) (lf 11342766245)) (node (lf 59928820162629) (lf 112161863598126) (lf 59928820162629) (lf 59928820162629)) (node (lf 66527500509225) (lf 1130531062973005892) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522847) (lf 9002947946860493013028) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764917767) (lf 3342697) (lf 9003083079038570184784) (lf 4764917767)) (node (lf 12148170899) (lf 7379454321087469649950) (lf 12148170899) (lf 12148170899)) (node (lf 12544308438262509879364) (lf 8855401031261475225664) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507192107241) (lf 90163711868936) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 44531361898505) (lf 1116979577060089886) (lf 44531361898505) (lf 44531361898505)) (node (lf 1564851) (lf 9150666011339979096094) (lf 1564851) (lf 1564851)) (node (lf 6510321749) (lf 16844488712) (lf 6510321749) (lf 6510321749)) (node (lf 140204310421719) (lf 882782497342423052) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1351717) (lf 1116998268757737507) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 7084369473998944649260) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258149) (lf 138001997414422) (lf 7047258149) (lf 7047258149)) (node (lf 3227907) (lf 882795691481792534) (lf 3227907) (lf 3227907))) (node (node (lf 11068316684945203691532) (lf 7822194185559232315408) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8707854109071898132676) (lf 100067638165556) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136904835670185) (lf 1130538759688732742) (lf 136904835670185) (lf 136904835670185)) (node (lf 3457325) (lf 1153035864956862502) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9597722763) (lf 3178869) (lf 9597722763) (lf 9597722763)) (node (lf 103366241173668) (lf 9150359766565317345310) (lf 103366241173668) (lf 103366241173668)) (node (lf 16577650899) (lf 116561655005256) (lf 16577650899) (lf 16577650899)) (node (lf 17248952553) (lf 130849266139144) (lf 17248952553) (lf 17248952553))) (node (node (lf 3556941843) (lf 1116999921246863400) (lf 3556941843) (lf 3556941843)) (node (lf 499765) (lf 9150395800859894513704) (lf 499765) (lf 499765)) (node (lf 17114603743) (lf 138004682096648) (lf 17114603743) (lf 17114603743)) (node (lf 66528306077753) (lf 738668406630432782) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1368103) (lf 1117004865827602499) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 112161729380396) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 140754334023716) (lf 15369543845) (lf 15369543845)) (node (lf 3178765) (lf 936857579513495574) (lf 3178765) (lf 3178765))) (node (node (lf 25841409253391) (lf 8855247882485865283600) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071978771065159878) (lf 123157382692916) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 62129722662989) (lf 1130534363923857512) (lf 62129722662989) (lf 62129722662989)) (node (lf 3350935) (lf 1098992666072973368) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155655) (lf 3506497) (lf 1099008059235991608) (lf 155655)) (node (lf 1360147563759845390) (lf 7527091316375616405520) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 1071978770662473870) (lf 7527136373262611120182) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507057873101) (lf 140754334580840) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1140957195) (lf 3277175) (lf 1140957195) (lf 1140957195)) (node (lf 134153036538020) (lf 7822203200455068467230) (lf 134153036538020) (lf 134153036538020)) (node (lf 15101255893) (lf 9150593976835685220424) (lf 15101255893) (lf 15101255893)) (node (lf 7986913395) (lf 1044942872669356040) (lf 7986913395) (lf 7986913395))) (node (node (lf 10182981059645083369476) (lf 783720904101576748) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105565801316524) (lf 7822239234749645635624) (lf 105565801316524) (lf 105565801316524)) (node (lf 1826975) (lf 17181925384) (lf 1826975) (lf 1826975)) (node (lf 136905775554793) (lf 936826793187524622) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 88859811084653856798556166) (lf 14228414548) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874309) (lf 9371900847131911159852) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 1130517866820010022) (lf 7047274535) (lf 7047274535)) (node (lf 3244303) (lf 140750776483862) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335443) (lf 3342667) (lf 1153035866970128452) (lf 1335443)) (node (lf 11745435793) (lf 8855337954478412857360) (lf 11745435793) (lf 11745435793)) (node (lf 101553901350691461164236816) (lf 9150539923744552026166) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129856897071) (lf 76967156219912) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 774698310208405636) (lf 878296495001272336) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 135252682399922) (lf 7527136360068471586846) (lf 135252682399922) (lf 135252682399922)) (node (lf 1843401) (lf 136353133035596) (lf 1843401) (lf 1843401)) (node (lf 136905641205973) (lf 1062977062656868360) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 156134677839884) (lf 878301994572759086) (lf 156134677839884) (lf 156134677839884)) (node (lf 1581247) (lf 9150485872852442087464) (lf 1581247) (lf 1581247)) (node (lf 843877) (lf 140754333827084) (lf 843877) (lf 843877)) (node (lf 1720444884832141422) (lf 882783596854050830) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 31338833174565) (lf 16107044931) (lf 31338833174565) (lf 31338833174565)) (node (lf 1044949476249747652) (lf 100067235512366) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15503777959) (lf 138004547862584) (lf 15503777959) (lf 15503777959)) (node (lf 3375389) (lf 1062939679261130788) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221798021) (lf 3473761) (lf 1153049061244076102) (lf 13221798021)) (node (lf 1080969475363537064) (lf 123154966773776) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 5839167571) (lf 7896125303430559924288) (lf 5839167571) (lf 5839167571)) (node (lf 9372026984762366017710) (lf 108856348934152) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10671497359) (lf 13087408144) (lf 10671497359) (lf 10671497359)) (node (lf 11511308769138242404392) (lf 112160789856286) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1827027) (lf 131956428636256) (lf 1827027) (lf 1827027)) (node (lf 69826975162455) (lf 882782497342144524) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1843393) (lf 1116992774085738550) (lf 1843393) (lf 1843393)) (node (lf 117111747322053) (lf 9150666016837537234984) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892515) (lf 138001997414420) (lf 1892515) (lf 1892515)) (node (lf 141303956250817) (lf 114354578456596) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 1400875) (lf 7379454313390888255504) (lf 1400875) (lf 1400875)) (node (lf 100344827885064449117683724) (lf 9150593962542034059310) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 108807751488355205487591464) (lf 1130538759554515012) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3309861) (lf 1153051257985663012) (lf 3309861) (lf 3309861)))) (node (node (node (lf 108862792384647) (lf 3260781) (lf 1153056760107286632) (lf 108862792384647)) (node (lf 8929043885775664726162) (lf 92369580261406) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16443416773) (lf 123158187999296) (lf 16443416773) (lf 16443416773)) (node (lf 16175194345) (lf 140748494503944) (lf 16175194345) (lf 16175194345))) (node (node (lf 1225023080250834952) (lf 1144021518340046878) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1466523) (lf 7379481348182792060968) (lf 1466523) (lf 1466523)) (node (lf 15101305037) (lf 137999849668616) (lf 15101305037) (lf 15101305037)) (node (lf 140204310192311) (lf 7674728317161321299980) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 99517413531813) (lf 1144019869408149568) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217821732469624815622) (lf 7527136367765052981292) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564517) (lf 138005084798998) (lf 7852564517) (lf 7852564517)) (node (lf 3350935) (lf 891803990382395414) (lf 3350935) (lf 3350935))) (node (node (lf 11611234469) (lf 7527055287578597376016) (lf 11611234469) (lf 11611234469)) (node (lf 8707854109071898083468) (lf 8265006135112823734324) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9150666052579047833768) (lf 1062963871671484496) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3424565) (lf 1153052357631524902) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 140753461166136) (lf 77978150488493595035746308)) (node (lf 16040452263) (lf 100065222246416) (lf 16040452263) (lf 16040452263)) (node (lf 44535388905489) (lf 9150449851752004452406) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057823917) (lf 1108015261108060268) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5167521805) (lf 3187075) (lf 5167521805) (lf 5167521805)) (node (lf 65424767508519) (lf 7379508364282998194206) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101255881) (lf 136352864600136) (lf 15101255881) (lf 15101255881)) (node (lf 16577880275) (lf 1107993268392067080) (lf 16577880275) (lf 16577880275))) (node (node (lf 47830836371463) (lf 900827139401121836) (lf 47830836371463) (lf 47830836371463)) (node (lf 12819292335) (lf 100066832859176) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457348688) (lf 137998104985612) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141303956283625) (lf 1098956382188781582) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 100616656707719) (lf 1117010366271782998) (lf 100616656707719) (lf 100616656707719)) (node (lf 12101532530700077023300) (lf 123156845821996) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7986798663) (lf 1130533259983028262) (lf 7986798663) (lf 7986798663)) (node (lf 3457297) (lf 1107999865461932054) (lf 3457297) (lf 3457297)))) (node (node (node (lf 872488965) (lf 3391829) (lf 8781713136357328388164) (lf 872488965)) (node (lf 16174669969) (lf 7896125277042280857616) (lf 16174669969) (lf 16174669969)) (node (lf 14027432081) (lf 123157516910646) (lf 14027432081) (lf 14027432081)) (node (lf 13503584176538450182190) (lf 936825693675814920) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 918828891447050372) (lf 918813493921603600) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 35737953558581) (lf 9150449838557864919070) (lf 35737953558581) (lf 35737953558581)) (node (lf 778333) (lf 123159530176596) (lf 778333) (lf 778333)) (node (lf 1117027414004498644) (lf 1108015258624950280) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1302559) (lf 11677319203) (lf 1302559) (lf 1302559)) (node (lf 581699) (lf 7896125290236420390952) (lf 581699) (lf 581699)) (node (lf 843811) (lf 1130511268139532302) (lf 843811) (lf 843811)) (node (lf 141304358953183) (lf 140747018272782) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 57728185999399) (lf 16644595832) (lf 57728185999399) (lf 57728185999399)) (node (lf 12175328511995280900106) (lf 8265006131814288850990) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 66528037642341) (lf 17181139000) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490077) (lf 8707745998485074772004) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1543577607) (lf 3162467) (lf 1153056757825585222) (lf 1543577607)) (node (lf 1080969475229286544) (lf 136349106503696) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 14295916691) (lf 112163071557696) (lf 14295916691) (lf 14295916691)) (node (lf 62129856913489) (lf 91262015422472) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10671480967) (lf 756694358199435294) (lf 10671480967) (lf 10671480967)) (node (lf 417835) (lf 116558836432926) (lf 417835) (lf 417835)) (node (lf 1728715) (lf 139654083887216) (lf 1728715) (lf 1728715)) (node (lf 136905775538359) (lf 8560027917512914272268) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 319523) (lf 900827140743299136) (lf 319523) (lf 319523)) (node (lf 117111747289221) (lf 95669054717996) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990851) (lf 138004547862548) (lf 1990851) (lf 1990851)) (node (lf 1157564758318907584) (lf 1044943972181000212) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 11745468587) (lf 8855193839290336739344) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301381) (lf 136351119769646) (lf 121510062301381) (lf 121510062301381)) (node (lf 136904835915945) (lf 1130517868967493702) (lf 136904835915945) (lf 136904835915945)) (node (lf 3227943) (lf 1044926379994841126) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9740061023700435124228) (lf 3285391) (lf 1153056760912593012) (lf 9740061023700435124228)) (node (lf 31339638464533) (lf 7084324430306089467934) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426781003799) (lf 9372026958916594040896) (lf 65426781003799) (lf 65426781003799)) (node (lf 141303419347177) (lf 1062940778772611080) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14026940559) (lf 918826693899681832) (lf 14026940559) (lf 14026940559)) (node (lf 2056347) (lf 95668786282536) (lf 2056347) (lf 2056347)) (node (lf 6510338135) (lf 138001997414408) (lf 6510338135) (lf 6510338135)) (node (lf 9150697582724241866934) (lf 8707800028486463782924) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 99517413499013) (lf 13423108168) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490512007) (lf 9150449846254446313516) (lf 13490512007) (lf 13490512007)) (node (lf 15638241477) (lf 1130494776941264932) (lf 15638241477) (lf 15638241477)) (node (lf 3547567) (lf 114354578456598) (lf 3547567) (lf 3547567))) (node (node (lf 15906218149) (lf 9150368766067990708240) (lf 15906218149) (lf 15906218149)) (node (lf 16040730823) (lf 7896107282434980642868) (lf 16040730823) (lf 16040730823)) (node (lf 16040960235) (lf 1107999867945271376) (lf 16040960235) (lf 16040960235)) (node (lf 3178809) (lf 1062957271447273528) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 8560181070686570725444) (lf 1335429)) (node (lf 96218744414351) (lf 7822284257551779889168) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192777) (lf 8855337975369133785142) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080994218402152620) (lf 140754334613612) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 5167751181) (lf 3383707) (lf 5167751181) (lf 5167751181)) (node (lf 65424633159703) (lf 8855247890182446678046) (lf 65424633159703) (lf 65424633159703)) (node (lf 2040023) (lf 8855401037858544992332) (lf 2040023) (lf 2040023)) (node (lf 66528306159701) (lf 1098987168514752520) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10256777031044682629126) (lf 1080958479508570156) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 17114325167) (lf 7896071247040891846696) (lf 17114325167) (lf 17114325167)) (node (lf 193520556802128) (lf 936833944040112140) (lf 193520556802128) (lf 193520556802128)) (node (lf 1040507) (lf 738668407972724750) (lf 1040507) (lf 1040507))) (node (node (lf 127005875364007) (lf 14362001475) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595147973) (lf 136350985551916) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577798375) (lf 140748629696550) (lf 16577798375) (lf 16577798375)) (node (lf 3277077) (lf 140753863868438) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409392645) (lf 3424599) (lf 1153056757691367492) (lf 1409392645)) (node (lf 12953428113) (lf 9371864802941729341456) (lf 12953428113) (lf 12953428113)) (node (lf 15101206673) (lf 136351656640566) (lf 15101206673) (lf 15101206673)) (node (lf 17114734831) (lf 140746883694600) (lf 17114734831) (lf 17114734831))) (node (node (lf 17043571204103) (lf 963877532305375248) (lf 17043571204103) (lf 17043571204103)) (node (lf 66524816023607) (lf 7896107270340352737310) (lf 66524816023607) (lf 66524816023607)) (node (lf 778323) (lf 9372026969911710318676) (lf 778323) (lf 778323)) (node (lf 1103514964915290292) (lf 140753998102536) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1288081172555022350) (lf 864790088797028387) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1630403) (lf 9371864816135868874792) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 1062934733740933134) (lf 1892581) (lf 1892581)) (node (lf 9445881521099733975230) (lf 1153035863346249742) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 57727112224777) (lf 17047249022) (lf 57727112224777) (lf 57727112224777)) (node (lf 1925323) (lf 109962840309806) (lf 1925323) (lf 1925323)) (node (lf 66528037642313) (lf 936856485035114564) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440927) (lf 8560226089090658467876) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617368583) (lf 3211625) (lf 1153049061915164752) (lf 2617368583)) (node (lf 7717969971) (lf 6420223629252828135454) (lf 7717969971) (lf 7717969971)) (node (lf 8929188018558074372242) (lf 9150539929242110165056) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1657386792662171728) (lf 127550328324104) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1187857) (lf 918841536971112478) (lf 1187857) (lf 1187857)) (node (lf 1548459) (lf 9371909846634584522782) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 137998104625160) (lf 1663131) (lf 1663131)) (node (lf 136905775440087) (lf 747674507715854348) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1368227) (lf 1008911880586788928) (lf 1368227) (lf 1368227)) (node (lf 7822338331541218279556) (lf 9150395803058917769260) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315726437) (lf 137999849668630) (lf 7315726437) (lf 7315726437)) (node (lf 3187075) (lf 1108015258624950292) (lf 3187075) (lf 3187075))) (node (node (lf 8633859947400709554314) (lf 7084324422609508073488) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121510062301325) (lf 7896026217641687826484) (lf 121510062301325) (lf 121510062301325)) (node (lf 128108474212521) (lf 1130533262130511942) (lf 128108474212521) (lf 128108474212521)) (node (lf 3424553) (lf 8707800042780114944038) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9740205152083120300038) (lf 3457393) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 93091568025198314593337364) (lf 7895981169550786134046) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12617996332616565440534) (lf 8855355999663247949896) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 17248952557) (lf 114354578456584) (lf 17248952557) (lf 17248952557))) (node (node (lf 1712273) (lf 1008898686447255592) (lf 1712273) (lf 1712273)) (node (lf 4362575917) (lf 7379508369780556333096) (lf 4362575917) (lf 4362575917)) (node (lf 6376054815) (lf 138004279394312) (lf 6376054815) (lf 6376054815)) (node (lf 66528440393833) (lf 9076861010750892507148) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 8412490009117514285188) (lf 1008918477656555596) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466154191170060422) (lf 109962706092076) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676901) (lf 1130531060825522212) (lf 15906676901) (lf 15906676901)) (node (lf 3260681) (lf 1044942872669356054) (lf 3260681) (lf 3260681))) (node (node (lf 130303739076749) (lf 7084360451406527102992) (lf 130303739076749) (lf 130303739076749)) (node (lf 13624729743) (lf 8265105214304626065460) (lf 13624729743) (lf 13624729743)) (node (lf 1941613) (lf 1062977065811017832) (lf 1941613) (lf 1941613)) (node (lf 3359035) (lf 1098987168514752568) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335431) (lf 3260743) (lf 8560226106682844512324) (lf 1335431)) (node (lf 12953444525) (lf 105562780467216) (lf 12953444525) (lf 12953444525)) (node (lf 12396716473473078755400) (lf 9150503894947532996662) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1080994217999302828) (lf 1130538762775740532) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 112711552835723) (lf 3506559) (lf 112711552835723) (lf 112711552835723)) (node (lf 135801968418983) (lf 7084369466302363254814) (lf 135801968418983) (lf 135801968418983)) (node (lf 16711852233) (lf 123158993305676) (lf 16711852233) (lf 16711852233)) (node (lf 112434528969722038816768052) (lf 1062963868517138440) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1302683) (lf 13087637548) (lf 1302683) (lf 1302683)) (node (lf 175926223011896) (lf 7527172394363048755240) (lf 175926223011896) (lf 175926223011896)) (node (lf 17248821457) (lf 1062934733606715404) (lf 17248821457) (lf 17248821457)) (node (lf 2056435) (lf 747675607227482126) (lf 2056435) (lf 2056435))) (node (node (lf 8486285992611741450374) (lf 15033720928) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399365) (lf 8264952088618760306734) (lf 14027399365) (lf 14027399365)) (node (lf 16040911047) (lf 138002668585016) (lf 16040911047) (lf 16040911047)) (node (lf 3227927) (lf 1153012775078117412) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 9076734941847163109446) (lf 4630683653)) (node (lf 16174817449) (lf 116557896908816) (lf 16174817449) (lf 16174817449)) (node (lf 132505178579089) (lf 9150485886046581620800) (lf 132505178579089) (lf 132505178579089)) (node (lf 140203773485231) (lf 1044913185854963720) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9961376916589078724614) (lf 1116999919636250640) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 66524279119913) (lf 7822338308443889827870) (lf 66524279119913) (lf 66524279119913)) (node (lf 1810643) (lf 131955757547606) (lf 1810643) (lf 1810643)) (node (lf 69827109511255) (lf 882782497342128140) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1581215) (lf 13087703092) (lf 1581215) (lf 1581215)) (node (lf 46734412161093) (lf 8855446054063609479208) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 16844505108) (lf 1876131) (lf 1876131)) (node (lf 141304358969569) (lf 1153055654555844622) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 128104447402149) (lf 7526983229984559317008) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535388872717) (lf 9371864819434403758126) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751488355205487820872) (lf 1062957274601717828) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3178789) (lf 9076734923155465437220) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4765048839) (lf 3359083) (lf 1153055658985029712) (lf 4765048839)) (node (lf 16308936883) (lf 7527028273677414498334) (lf 16308936883) (lf 16308936883)) (node (lf 12544308438262509879316) (lf 9150548936441364922432) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 141303419363565) (lf 882795691481792520) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 44531361882121) (lf 10603487262) (lf 44531361882121) (lf 44531361882121)) (node (lf 1564843) (lf 131951999451166) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 16844505096) (lf 6510321741) (lf 6510321741)) (node (lf 140204310421687) (lf 936825693676175372) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 29140078370853) (lf 12885426211) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630279) (lf 7379517379178834346028) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 138004279394326) (lf 7852630117) (lf 7852630117)) (node (lf 3260675) (lf 891802890870751254) (lf 3260675) (lf 3260675))) (node (node (lf 11068532865973856059428) (lf 8264916043329066860560) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8117504253868195217548) (lf 7379562419573154644020) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9150666052579048063176) (lf 140750777180230) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3506477) (lf 8707908129171172032550) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11476787339) (lf 3228021) (lf 11476787339) (lf 11476787339)) (node (lf 1098981675319574692) (lf 94568603549726) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14967038151) (lf 9371900862525073948744) (lf 14967038151) (lf 14967038151)) (node (lf 16175145169) (lf 134148203675656) (lf 16175145169) (lf 16175145169))) (node (node (lf 5704425491) (lf 11275624488) (lf 5704425491) (lf 5704425491)) (node (lf 499757) (lf 98967321215016) (lf 499757) (lf 499757)) (node (lf 1827031) (lf 138005084798984) (lf 1827031) (lf 1827031)) (node (lf 1693419988264583272) (lf 747675606019391502) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 30239724216359) (lf 13691543628) (lf 30239724216359) (lf 30239724216359)) (node (lf 40136939708425) (lf 9371864818334892130348) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 91269867438118) (lf 1892455) (lf 1892455)) (node (lf 3195149) (lf 1044943972181000214) (lf 3195149) (lf 3195149))) (node (node (lf 61026049777679) (lf 9150395787665754980368) (lf 61026049777679) (lf 61026049777679)) (node (lf 999913480043151502) (lf 9371954894725486215220) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 62129722662957) (lf 1130537662458789992) (lf 62129722662957) (lf 62129722662957)) (node (lf 3375425) (lf 140751447654456) (lf 3375425) (lf 3375425)))))))
set_option maxRecDepth 524288 in
private def p30058 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x441e00f8552a20b164c881c32f06c94406197805f06cd43fe0ab85a10aa543f60c490fb91421dca87cca010d3a28fa87bc0730f831f0487ac8910ee943ce4508854a1e33e0441550ef865e0d9403990ed9032223c3b950eb871a0e0467750e98c8a03541ff50e78aa61c7c34784d8a1bb0e8c2ef50cf8b2a1782866c4990ea53e3e421851091170be419047698ed2222a1a1c32d06853e2e01c80411d7d3e0e3df8f81911e20627b6c4c509ae0f7a7b4c14d02c51a3638f868c8f870cb42ad838706851e063c087c28d1b1a3426c4f5f84de157401e81648fdf0b143e5888f0fdd3d06281813a9e23142418c8738815b02b400980b09e1b12cc2884f0b89d20d1c1ef4f098e3a140437387369e0f144c259c323079321244258806878f0f1c25983c89e0b13742864f01861a1ce223cc479106e1eda77fc3b70e42141431e873905be17d277ec7750eb7003c3ad87589a53144c3958b27a0fe21023f9c3170e751d862b78354837f15c40df85e288d315740b1400981be013c029804d08d23df4782800907e63e0a004c04f08d2014c06f8f7d00121bd47c3852106561a043a94009809e11a4029804b00a23d9c0268f05041a438c7bf858101be3df406b80091f0e0cac340824c8013013c2348053009601447b3804d1e0a08348718f7f01be3df4694806900d6035c0048001037a3d7c7b6855d0b8a215c42c875b0ec21f043f98163058e07640ed831b049619e47c0446981be01a4035804f00a2013402584691e0e3da486681570b4e438c0cf8f89037a3d847b78efd164e0fec7c54efd866e012c37d8f8f09020ddc1ca8f7521ba3d02593cf890b0215747b780090002171442b875b0f8205941378f4088d3013c028804d08d23bfa28ec5a3219d11a6234804f009a0fc41f78f0c88d3169c027804d009611a4871851d07e22c9a28ec04b02ae169c234819f037a438c694806900d6035c027804d001200041f88f091dfa3c042c0855d0b8a215c42c875b0ec21f043f98163058e07640ed831b049619e478544698b4e013c026804b041a11a437a851d031a3c3c593cf09164e3c02787c67f0736179a593c3370df63c441cc87c989020dda28ec6f50b4e055c0d081c11e123c3c7804469841a169c034806b009611a40c6833707320ddc24b8b2688d3169c0ab806900d6035c027804d009614740d081c1037a3c243e48efc88c7118c23484d8a1cb142c0a550e382ae166c0e0819e83d706f40f58244a1bb09bc04790ae842f01fc10b80d48a531b2c29485c4a15713a41f14f8584b60a923f8d0d50fe13c0e0ec824a96bf02345af473b8e3a1cea695c86f0fe534a614480df00d201ac027805100a601340258009000242ac6948f7d1e0a3dcc7b3820d02ae068c0cd85370a8215fc2d2859b037a3e147bf8f5f1eda157437d85c510ae1d6c3e0816303b2076c86e8f809a530a240278051009a012c6948f69219a4302694c28901ae013c028804d1dfe147619b804f009a012c0ab85a721820684781839306ee0fa41f883ed1a5634a4114851d21c311ec26c50db866a436a86fc33502aa011c01550dd87a219e430c50db86ba10a41ad50d989d21362434c88f10d1435e180814a8a3b14741e78442a1a715f40238358902b20fc40a50aba1560a2406f804f00a2014c02590d31efa43047b450d3a1560a24034806b009e0144029804b21ae3d9c0ab81a3033616942d0859b037a3e147c18f7f1ebe434c7b650d7851242ac0278051009a012c8608eff87e23bfa292c5250295435644887c0a1a71bec3e450cf8d161bba855c28901be01a4035804f00a2014c026804b219a433c1f883ef1dfe3c340ab85a7034207040de8f091dfa3c043e486f51e1f1bec37e8f111e1e1a2c24086ee8f9316042ad8009000242ac2e2809110ba058c3b3c7670f91020e0918082a1a3035c0a550cf9e0a08347b350cd9e0e08347b450c589ce0ec421583de8f6743143d947718f661dc442085129e07083478150cb8e3a068c2d085a50e7543260ab81a2a18f210c28a50c5912e2102861c71d0a0a191439c50c182ae169c0d1443b8c2210ea85fc74518cd1e064428780a157160485547978f2e041a85ecc9f0e86328a85dc86f0f2d21964428864a1731a2c35750b7998e18445c750b59122203a859c5a7034120ce44b8832887710ec1f050b18f52210a3edc8930fb520de3b48836a15f002c00480010ad20d0c0b287e7902a20fc3e347ab8fce22343d550ad827e314239ac71d0e6942ae00580010ab60d0c2e290a9901e224442b50a78bde185a44ac5970bbd17a629b86ea8bcf179c29b85e890ef16743754875912a225c43a476b8ed621da852c15902b60bc2851c5b90cb1428640087a991261ea284fc2f716ed427619c833b09b1426e2238478a13302940b781f8a12f096c0e7830505e1425618281f902ce0932849c253053942462bc835aa11f1efc450c88f0f95213e83d83249013228418f876f8ede20223abc757109e14d2846c89d0fc721e43f147e1912e1f82845c16d038942261919087826a42163ff9083912e1eca840c89f0f77212c3dd507f912e225283ec32320f7225444b87fea0f30be4191808d0f5f201c096876d8eda1eba83bd07716f6023c4f05077811a025c519507589c20be4095451789e604ca28ac517095e1452839c5f505d61362838c3b707f9) (ReplayFast.packedGroup 6 0x1fdc168400d8bd61b2c441888911221ff442887a50a6a003408d47998522119c1b28fbd0f321a1c37c87fd11121b2a1b2c45908ce3d0c7de80f922b501a67db806906ca01947cd80631e323984025801100363e8c8a981ad22f61c3403a8fbf0ef245a403c51539f363e8c7b091530b2216347df8fbb0cce45628c4c599231145662cc839d0902177c29d91590dd1454e0d6828d029e166487e818901ae03643e58ecd111e1dcc03a80351f5615bc8ca83970bbe08d4053436580d20d947db4bef8a82178240ec68b0dd1204e40e91a08f2f02e487743659cc23ed47b08365074612ac2508fab22f63e8c197804b1e8603e43cb8fbf08e60a448a947979e863e8c8c88bef10263ef4437827308b61e5a8c8cf4317de3ef42b2845b06892fbe2b690b886cb3d847308fb506ca3e8c025917b17de3e6c0d6807521f646725f7cfa30b3644f47de8f43050609cc8c8870d092e3efc2398bee86cb06947b08e611f46012c8bd80750ef220fc3e98365233b0a348c0406980d23982859c1572165466603c86870d9646643ea46db8db60aa28c5c33506b5207606091371039203e407889100be462a3cdc80d058f223c3cd40699f6e01a416351798b3215540e0919d232a45e28d1c28d0311464e19a8045235145e68bc8fb8a31f07ec31651798ac23eaa8bbc3b1080501a68c6806880f3053c03c514980a6469a438c28d1ec120662f586048163021c0074069816201a48c7436381f2046a034c0b100d206948c991751f76166c0ab81a5033e07ec7da91772346162c4388fb8816302c4028804d10323e6a058d17b01620d8c7da481987b63c621b1c36300e90f6e10690e28163035c8bc8819005a00d48a48fab07b607d405851b18a8a151c015517980a645e47df8fb923623e6c7b091b3865e0a5c8a19181235745a44104819a2f23efc0298819235546c68bc8fbf0b1e014c871917503f6468c7dd8871904217ac41f88710c5e18b439186491f8246be19585230ea146b60298074a357163c88151a987b60d628bcd179235146262b79188a34b13fc26c5179a34a3e6c0289179234d45b68828819a2da20628d2d1a523533ed43e4c3370b2e0e743e451a580a646948d3d17b00e94696029877b0ffa208c8d1d1751f7646862c59102a33f1b342a9519d838219cc2f042a1853e0a8417850cd8d624334134831b05850d960e08f9a858f3edc1b282c6a3370e5c2f151998ffa22228cbc89110a214d2866d0cd0d5d45de2b581a522ed06860ab81a086cb46341b251958b320e5c2b785e486cb0d940d29193873a46463c385e6a31f3e6c0d68fa28007000c060518d8e2a3f021b2c3651f45462e40d91048f0f19f47e043659f6a014c19781a5035a3e6c0ab859b033e45d410681fb1f763c642c583651032207444788850ee61e1c060800300e144260a7805100f31644884407780ee000403c5189872e177a8c3c32d006a0d128c2cfbd04e63d0a8bbc5e10cde3f02163cfb722ee0b1a8c1c7a90f6945fe0ea82f0a1eb43d440751779ec2013c03b83638ee6223c3cd8599066e0e741bb84811f7e3d841b182911f450d8e2cc8337073a0ddc7b0804f08da046c07c8f42858f3ed47db805322f601cc3bc883f0fa645dc14491811f36166c16386f50ef61ff4411832f1ec2450c7df917f0b163eec7e0872d0cc6460c0c685e10a760d8a8c1c32f0c8e15241b1c36308da1ba28c0c14f0b2606228bbc05322f601cc3bd87fd104645dc8828f9aa2fb45647dd42c7a2f60b1c7df858f21dd0b1e8be8f9b00a645ec0398779107e1fd4386917705123e8c163831b22fe162c7dd8fc10a461cb43318750a2ff45ec87751778b36055c8bb517d80a645ec8bc8072a2f700c47a150fd829e0a3487e8076a2f31dec3fe8823220945de0e081a0a2eb083c871514da29a1f528b9c28d0dfa09cc3f79132a2e30044010857908ce0d6a8b7d15d00e945b6447877300e945ae0f881e905e145a641f87d2a2cf152432351658aae17128b1c5c522c3440c8afcf8110a945763bd87fd1046440a8adc273020d45663968fc0a2af0cbc1b146858b0606e436582c50d0a09a435a51558d1615e42a95153a286451408d5091866a4242002c04f0236001403a5151806a01d28a7c297226545363fe885d0b81452e1bc83950b8a156c7d55149806600bc7665147822e45163d0881ea287163c2398366a2834494029885b227f01d4155c83f0ef10aa615482dd055544f62b687130bc93d7e0a68f5ea267053c899513b829e0a3c0d7818921e6171a89cc7cf226f22143c35135829e06b40c390fb00e944ce2c3805b031144c60a780f9051a062408d87d10f4321bc3d0428782da0a0e14382d5050544be8408132a1670194859512d8a0a18dc39950c3862e430a895cbeb22530bd417b8b588d73055402181728d6713cc786461f87620ffa30dc6b90a761aca29cc61f0a72186a3eec8790fb9449e34e8c58810310141fe808101a944962c285c4a24715f40bd407d80fa029a890c68b0d613bbe0488eee83470c4418a81a2a23f0c3c151511d8aa200aa88dc5370a72191a88cc7fd10b9445e2ba90a682c7053401c81db02c5445603e80d4a22701f405546f18e3a1d32376c6ed0a861bc2888c1570b4a068a3f5c88d0fd5443e09180a8a21b1134349510b82b2074401550ef80a643ba884c28f0311)) (q (ReplayFast.packedGroup 6 0x156c2e150dd8b3e0dda212d0f10849434e7dc91ab1f8143361df87c2a127424c7dc50cb8baa1c3438990c18d26154a85fc0c12272061a849c8230faa061a839c20f1f5716840cf488d897a223244bc4fb0c3d224e2d38376912316641bb488f81761d6a446c4c107fd221e2708510910b161c89d487b80a244d243cc385228121be0d690fc905f161c41747cb80a21f2a42fc1572195214e390907290a30cd47d5484b80a22142424c33522a920fe02f91b2907b0cbc8a1483b80be4672234c14d08d120b62b790dc90531d0c85f4161829a05820b2c14d02c9202e15790928317053c0c54185829e06121b3c32f06cd061e0a781868e4f1c5c39347298e2e1ca2392c7170e490da619783688e571c5c39547bd90161ef23d8c80b0f611e4640587908ffb212c42447658ffa1d923bdc7fd0ef51d8e41f8762904320fc41047a3907e1e8a413c8791051209643c88248f1f21e43c747d7911a1f5a3f2c8930fc91d7e449875e8bdb225c2f644bb912e12ea3f4c8970fd1096643782588ff721bc44347f9910a20b23bfc8910efd1d5644787548d1321ec34445ed90be17b229ac8530a6912ee41d84ba8fcb20f425d43af904e0eba168c7fb05a11d7e3fc82d084b31f9412c400f8ebe003a3aec75d001d1d563aa800e8ec71d8c00747658eca003a84bc05923413f0602f91808347055c0d14fbf82aa448a7dec71f2219058e2b181629f771c748964fb980be44127c5c03d1f153d0608f8f409ebf06d47af4f018e3a3c023b0c3350ec106fe2cd81be842f018410b40fb824203ea349c71f0d25075e0ac81d68e671c7439947378e3a1cda39cc71d0e71067e0ab819e833b055c0ce417b82aa05ea0bcc15502f105d60aa817482ef05540bb419b82ae066a1abc33506ad0d7619a835c8beb1c842fa4377866e0dda133c15b04cd115e19d845682e705540b9413b823e04ea1acc33506b10d5619a835486cb14141b243db80c20f6a784c3131e113c4638e8f109f6f01948604fb5866a434a7d5c3d306b13e8e17282df05491fd60158545033d06262c3814f0fea06227cdc4c108053d8632585be9e87160c3fa914e9cc315d48c94b07861e425a3eac7fd0fa922260d78fb890e30ec41f1486da1e6170a42ec1af22e520be0d786fb00f21fd687985c48f4b457c2e14471899e1212034c0691cc211c40dc8fa28f3307ec06046858a0e14a61d883fc88e3398442e8fa31cc23d0c018852906f201a41c58fab070a3ed47db8f6101f211c423684811f7e160c148879902361e943d187fd107e22243fa86cb0d0e3ef42bc8fc10e221a12238c52906f201a473083851f6a3e8c7a1838b1f563d8443683350b560ddc2bf85a30b4e3efc1548f9b038a0a44428913110e211bc23884a909462c2c58384dd0a1e117622e8843112620ba7dbc33500d21bf437d8fbd1f7e45c424085a306ed3c6607680d49a5304bc0a54779a1420c72294ce6100d23c643bc846d09023efc7b08fa30df60a4469485830a510d1619683448ef31de442e8e608ef33e8c3bc91a71cc11de6730877910bb013c7b04787829e06223bcc779107e1f4c3bd87fd10ba3c6419b80691ec23edc7dc8f9b00ca169c3c383771f7e160c8a54fb9829e161c8d147879e32168c7b08fb70ef220fc3fa877b0ffa217419b806900ca0ddc8a585811f76083c8608289058a1e1c8a491849f6f1de441f87f50fa61dec3fe885d066e01a437a86fd0df63ef47df8fc10b461a2c7db915305123eec89985811f3601941bb83951f56156c2e186490c963ee42b990cc9e333c647da515380d21bd437e8fbd22933f04345872d0dd13c6673080531e321ff43bd9148a23303640394fb780d21bd437e86ef0d163ef278cc82300d23b362c291028a53217444485289a531ff43bd87a50009220e0188074819b033401548719f460cdc0348f6110da0ddc2d185a71f7e0aa437d8291161921b6034806522e23e6c8b98fbc8f0f1c2c7e0462f8b0a45822c4d0a922490fe63bd91190b850d9632287f286b70fe426c4003800601ba058c05b226101a67db918d0b123e6c7d18e6100a202c47db878700c601a42b68fbd06b63efc4288f4286b73edc2b58fb90a763e8c7b085891f360a3478c81ad00a202c42cc84810dd21c8c8be814f0b1a07fc2f5818906b618ba034cfa31cc202c43c38f610b123e6c14680631e3206b4028814f1f6e166403483790bbe192433386731f763ee42c681ff0bd60d940c447878b123e6c7d18e611f6e02c42cc833700d20de41bb846d10e21e1c7de886d0f923efa436c1ad00a2164437c91988f0f02c403483791f6e16642b687870bbd1fbe2788d288b131fbc7308fb7016201947d1859900d20de419b837708da1f247df8f610522013c8bc81c122ea46542f3913d1f763eac3398fbd065a3ee434386f9001b1624006486386120a9a428c2730df21f2a264c89110c510161d884d881631fbc05844018802132420247efa31a3eda3e5c1ad051e1fbc03c479581821e0e44787828eb318ac442886c816302c473043658c5a0d6e3ea87fd10e502c67da88511f363d847db806906fe3eac2b783351f4606b48bd805f029e0cbc1bc919d0f9a1f2c448888f0eb21e543b9836500de0d6c0228f431d9a03e405848818faa1a7c3fe888090a33edc2cd806906f207042f2856f1f560dfc73047f7912e) (ReplayFast.packedGroup 6 0xbc06c913287af159c0b2420b841643b21cdc37f2205082e1058fc507360de475780031dee00bc8dc879520d2037c0398775216a0e848e99030874315a4896420b9d5e000c77b802f0f2a0f5c105857f0b3241248dc916f1d5d082e2b8820b20b219fc2f1820b073741641eb8eaf00063bdc01791b90f2a41a41cd90490b1645ba105c3a120620f5c10585711d5e000c77b802f23721e5420480df077e0f8403989c90eea08ec85a85e106861594836870f20d50e861eb820b0ae2000c77b879520d23abc8e283a120b2037c8e591d3872e41248e6c58b21dd472e2f1823b138d0e8633f83a10bc547161eb80031dee1e54757857f0b32166c8248fe321de41641d091d2a1df00bc06f90ee87af0de487643b3876617d2105c57102ee05d400883d71fc6166c0cf81a104163c3e12d82a687af15c40bb804720d2163481880031dee46e43ca8eaf07ae1dcc450818703f607fc79d8f0f20b20f8406f9137877e03b44e44f0f8cfe03c6078824887af3abc017807500de0e241bf80d920b2438c82440039d5e44dc001802d006647147e24003800644dc33f80f523721e548348eaf1e1e3f8c2c691cb0ee601d41bc8f03209216641f885e31e7615c40ff8fc507ae061a8e5d0690b1a000c8dc879511423e040c381ff1e760fc48248f0322053c3e8048003226e19fc8dc879520d23abc2cd83db1e76472c03a87730eee3e04695909720920e6c78790b3037e178c37a82891f8a15b4162827120d5472e2cd83791e06179c0df85e320921bd47e285550ada42cc835828904e205943f8c7f1058946e67578051009a3f8c1ed8f3aa347468c0835137a0d207047f1858d1d5e01440e18fc50066000c33f80f50f2a0f5c0c381ff1e760fc48248f0322d90f5e75780330f9a1f4c86a82ab00ea0de478183d720913c0e75791b906fe011481843d79d5e00cc7098e0f0a42110c1f683e907ae0f4c26c903108f615a44488f69003600440ec80a680071e548348eaf20b2000c0e181c11f8a40247f180330b1a3c0c1bc8389206201142b7918b1eae11647ca80f904de46fc08390bb0fa13c0e834800303823f8c2c68eaf00a2070c7e2803320121e548f147cf9e060582001d0591d5e000c7f183db1e7603743e78eaf07b63cec026859b0f2a41a489b9031006a01cc3b98f81212e41241ce90eca26f01142b783a32316128c2f247cf9d5e0de41c4838320624124022856f2316465403291ca80071e548348eaf00a216348e68f3b01ba07fc0c387cf0fa644dc1558002a39b41a42c68eaf00a240243ca91cd23a647748248397206200d48f1c07523c31dcc8efc8a1237e3e528eec79521a63e528ebc1fb10f5474e0be90091f2a0aa48e8c28d16054736757837907120e0c8189049008a15bc8c591d300c6472e2458890a39315bc81851b78b1a014406e913383fe01cc87d8186a1db44cc83647959d5e43b48db906323921e5477b804323994726008801500263abc8e590310712472433f9058a3973abc86f91cca3930de40d28eaf06fe41242cc85e3201215c40d98fc48f2b46dc831802d00223abc3ca91d0a1c70fc479d47959d5e0f6c8718f3b03f6013403d80d900e21e543b951b7a3ae3aba876d0691d5e472477b90ed23b2472c7e28379034a3abc7098e0f201206b47f191b7037e019433f9049070641628e5d1cb1d5d474e75791951e1e40c41c49058a1db3abc01790ed2092474c79d804d01b201c43ba87730efe1e0c8ec8eaf01b201ec02691dd1f8a06a47f180650f32438a8eec5991d5e00bc0d2857102ee076404c83bb23b640c41df9059073619fc2f151db872e0d628e9ceaf23b6474c83151db80c6069475781b11fc608348eac5a7033d43b675790ed1e7647548ecd06323af06e480451d59d5e474e1ed91d19fc6473e0d69008a1db00bc06c90eca3933abc8e491cd9f8a472e0d99008a3733abc1bc838306fe46e2876c04d21d9472680491c7834a3abc0dc9063238b07b48d250eda12e43b403851c38efa02628e0c03f04de05928dfc05b051a1e1a8dec25b061e0a9a8d2c57102ed112e22591a4a37713a443851b9a0b240c42b78850a36f166c2b881a1033e05e45838176a36b15f40bc51b38afa05da8d5c1ed02ed46a6195906ca34f19ac83651a3a1761f128d0c1ed014d46761e98442a3330de41ca83992062416432790f287cf161c0d8818687c30f8426083e68b13156c2c490cca19344e41d884bd07f9086610c85a121913eae10c8faaa20b4414866519386220a9a22ac4550d2203ea08ac0f902294646195814aa31b14443f28842a30b096c13e47fb8b4a067a365c6cb0ff621627dec2631f7907560ea8552a303131c2678402a2fb068c8bc517b899a135c1ff51638b0a156c8b151798a0e04ea8b9c3bd0f8545a633390cea2c30ec41ee515b86260bc28acc7a920e945562ab86510b7d454e02d88889e87156c7a1514b82161d6a3d2d1030c9e1e928a4c5570ca2170a8a1c5590dfa1712866c03b219945062b28344a277141c188813a8ebb1d7406051338e2a44ca869c28d21a51c1e2cb870710391d7689b875ca2730ec41ef45c98ff220422e3c5c90a4e171a89ac57510e1221637d8884a26719f42f351318a1204ea1dac3b5010544b61df8342a2471c4c235510d88222c92882d0a921e543f6879855b007e215c85a8344a1e7))) (q (q (ReplayFast.packedGroup 6 0x3abc1fd916d2091082e001812504163aba1f3c12500063abc1f3820b80a6082a1f3c1250006082c757916f1d5e418c1c2858522ba0f9a10cc06104310f9e0c280751d5d0b462ae80330eea1dcc86a88a108d205941f382fb03920b421e5c3cb00e90b462c3805107ce1e1c12982050fc60b42145c6650bc5082e1fd904883fb116c8a04185824a000c0d281bf030a3f8a0dfc0611f5506168e78eae824b06fc7f18eaf1e7601347ab8031201206b409280d700de3e5408ac773058e22843ba814f237e0a3407c852d030a223c08a4125a3523d5c7579009037e3f8c0d680311e7601343cc8527024a416406e806f0eea1dcc86a88a1030e07ec105824b03b207f43e78fc48417469c00141fd9d5e3d5c01881bf1fc640240d68f3b009a037403787731f021dd43bf81d903da3bdc03d809907760efc8188fb506f23ee41ca9048824b1e6429585271eae3abc80481bf1fc606b4018814f1e7601347089097041601d443d87750ee607ec0fe90d511420934125878703b20a2c3e78fc503da059c77b807b01b21d6c09280fd0fee27dc444c7ff06451f3e137816084173d5c84b87990aaa3abc80481bf1fc606b40188f3b00060de444490630b2a082c2f187750ee6070c86a88a11f8a438413781fb0f9d22261bc85550ab615742ac90311f8a383c83547999eae3abc80481bf1fc606b40188f3b009a41a482c90970f32418c444806f00ea03641c58ef7206214847094889837e3f8c3cc90631d5e402479d804d0ee622844448f948f3341a482c8f57212e3abc80481bf1fc606b40188f3b04161dd43b990d5114241b40fd90e084173abc0268003041601d406c8ef71e061e62870c1bf1fc63abc0d68f3b009a000c0c385930f31425e3368002a0d33d5c7579009037e3f8c0d680311e76013400180dd00de0aac42d90690c92199c8318587071a170a834d06920c63abc7ab8031037e3f8c80481ad1e76013406e806f0ee622843ba90d520da07ec0c2828d1f2941b6126824b038607647b48fc4a0d33abc7ab8031037e3f8c80481ad1e76013406e806f0556216c3b988a10eea43542c38f5f071a0f9c3c38fc50b8a07ec126824b05660adc0b389f69c270e7c8ce48518afa21423cac01102f114be37e803110f10fb62be804706b906fe0018f3b1d5e06fc1f6866723b10fb6001820f0b4206940cf806500223abc8ec9049065e3e540d28eaf009a384c80481b31f8a471c77b802f00f6036405fc0710eea1dcc7c087832206455c05f852f229506fe00185a11e760fb483191750382199c03290491c261e543ba90d5037e41a425590cea0d33abc2aa85710ada41a47e241bf800616840e086671d5e06fc2f18fc50aaa15b4834c03323720592709ceaf06f20dfc8e485e287db000c79d8eaf07da1e541c6838520b21e661f790488f2b3abc02683d31dee1e547e2803300e91e5675781bd03da010c0bb857d22a240c21f6c003041e16847578f3b009a1dcc7c087951f8a06f41f647958eea43548048f5f1ead0fb60cf806520920e14766400380063e52078c20d01e10f4e017804d22310f2e004807680070f2c75783d31dee00bc3ca804f00ea0fb47e28eaf009e0f2c1e98ef720d2000c83185810f2a1dd415590b510b61e6482c90ef07f2433482485550ab240c483580472332119c8c54e0f88ce2146023918a8f331dcc3c18f8111420fb47e28eaf009e0f2c1e98ef70f2a41a44288f3b212e01ec06c90ed20923f8c87085a7037a1e640cf48518ee63e041e590690006418c2c083f1220641221f6ceaf009e0f2c1e98ef720d2000c83185810f2a15741fc905907da41248ae879507963abc1e98ef7009e00bc03a43f9805e160406f864f07f201ca1f6ceaf07a63bdc42883ec88cb42a41a143ed8006418c2ae8eaf009e0f2c1e98ef7005e41a42c0879500e61dd43b982ab21aa1e0c42d84690b860764324906d07e23cec03d80c103f603dc195824a8797000c8318f9507963f142ae846487973abc1bc800320c60e3482c838520920e2c8188e131c1e15f47da804707960f3c8c5846107da1362232c3d31dee000c8318eaf071a41641c2904921c600bc3ca804f00de3abc0019063071640c41c29049071a41641bc83d31dee00bc3ca8e131c1e1dd43b990d511420594870913308ca0fa61f4847e88cb0f3c23283550af246e67ab827520d54386001906320d23abc032806321c144ce757800320c60e14824838d20b20de4834889307e243867f191cb1e7511fe23f90e0a1c73abc428c0d921c50f4e00190630f2a3abc8998379071a0e141c59059209240c402283d310a23ed41ab85550af23f1422c906b00663d5c7ca827501f2468e8d18164a2673abc899804f1f2944ce001906322663f142ae91b90f2a3abc03a877521aa0594804826f1ead44ce8dc87951d5e44cc79d804d00ea44cc8e28f3aa26703a40219132a38b3abc02680430006418c83487730556228442d91c51fc6472e0ff83e690a30e4c42851c5a0d2000c83185810f2a07b40de81770aaa15ec80485c50dfa41aa8dcceaf22df00c47ab513383da01f23d2c5810f492146022885086b70fdc1ad43d784e20f5a105c06f1d5d000e3ca906900063bdc10581c303823f148048fe30b1a3abc01791b91eae44cc8f0806ea26709bc8ef8eaf005e1efc0468160a25b15a41a150ed8b1a) (ReplayFast.packedGroup 6 0x47c07582d103b2134c031820b01aa36fc0fd8215041a01042b48e091b1a163467c81a900a2423c7b444d3817e347c07580e91af210242698cf900c236340d48dd519f20e0c6b090d31b49134e26b84cd0246047c06a821507f9082e05f8d1f008a0cd420480eb05a203a46bc81210246047c03180d5005646c410a820d044608747048d8d041637dc0d5864f11f10b4626b84c5024602b4053804507b903a605f8d1f0812135c09084c50246010c07490df05a103a6074840909ae13341ff80bf1a3e010c09180eb23410f4e05983fe85a30f740f680ae81d3018c67c804b017e347c20480e903da0b42074cd3701ba35841e980e91b1a070c6fb858710de36921e9c0e91b1a02fc68f804306f20f4c0258cf907060e341c48dd51bee36fc6b0806322e234dc6a680dd0062134c0d291fb022a3692269c57105b20b9c140817887a702fc68f804302aa048409190df00560cdc6df837b1ba903a620484d7099a03a403083d285a3010c26b84c5024602bc8d983dc81d302fc68f804302aa102426b8121099a048c015833707fe02fc68f81230086102426284d70242437c1ee80e9221d02fe20480bf1a6e0b4429684d31b1a06f4245452d85a233e420484d7098a02141f1837907123ed46df44d399f242fc1688cf901be02fc69b840909ae131404283e30242048c2698df70a5a437c0e191371b7d14b6028817d00c6483a269ccf901be00bc02880730eea42d4168840909ae131404283e3219a36fc7da82eb89420fb2168ccf9005e037c05f8cd31af20bac6fb838d036e15742698d8d00a20fe4168807289a702fc69b8123023e01841068f1889170834030907323a90bae05f8d3705d60f6c6c642eb9af214b46df848b05d6021416c81f919f206a47dc448b8ade0cd467c840909ae131404283e3099a0b9c26983790706122c1ac87611baa214c00880170b321f2423390c09f7333e4028802f01be02fc69b840909ae131404283e300e61dcc7c08fb901da48227dcc3971f723752296ccf9005e037c05f8d3707120e8440b83db0ef6363402881a900e502fe05f8cf887a701941ff40bf8166102426b84cd08063694296802f01b601ec042848b017e06940de81c107a635e46fb877521aa3d7c6a640bf841e013466c8dd51ac20cbc05f452d9b1a14b485fc1ad1b4914b66c6804d01b601ec04290bf1c12122c1e990fb0a59122e20484d7098a0f8c1bc8383071a0e246ea8df71b7e15bc8ed876100224374333848b231114b603d804d1b1a35840a7802f07a61dd490d87870a5a1d6c07c8d4ca4370a346d250bf83fe163485f521986f201c290bc4f9026917262e48342a42b168c1bb52138aae06c42e151d589ae133466c83fc9a6316fc85490cc9a1306ac0344cf1a10a0c8266cc06523a9335666c8cd501b2036c6784cd599aa037468b4cd999b2342406f8d30a423047c0a551cd87064732907cd8d1ac237546d28de70b260e0c4374525823e1492906c56b0bc536ce1c083871b65482e19b83fc9b770dec6dd52099446025c4ec4e1189f238423c0c7810131423e8478186a40f1dd403752058a9218721e5c02f0795480e2f790fea23b0484091854f22390e7e2ba839f07a20d628f0c4f309c24782900c1b300e946c60908123236147fe2a0861ca3fb0a3c57951fb809e01ba8fcc3c307160d0a8fbc34321ea01ca8fac4f323c147ce24082a69a2347cc1e083bd1a2147ce68b83c31b6d47c604b812c8c1b181c30685528fd70c843f58802a3df0cd419c83dca3db13c43f88b270a211ad62a185370d6947ae27091d8a3d313848ec91e7a16214428f2c4e123b2478e85885128f23145407187911099478609a81e58f6614420f0c1e5059607828efd07f210643b409a86210166101a238c4ff08e2101a8eec42d22ed476617f808d0259474e27884f31565407e1d883e49d3b407c74e837f2071473e1bd83891ce947267f68e73071a3faa8e3c389070e3ab28e2d0271d220e3481651b98af605ea8d4c6d30a021cda8d3c6d306c946760318376a3371d0c8bac63922e92fc637382a697a7466c5f882b717a5466e15e82af1831466635d8736a2eb0c5c39c516f8fc208028b6c5a50339459e22980faa2bb057c15f85b91f49452e030819aa2830724300809703c544ce0e4911982fe080a877c62921db13e439550e38aee05da870c54322cd425e3478456a0db1414780506b8aee05d2834c17f0401418e24083768fe313c43f850598392078a307c6210e55020e1dc80c30105182630786090aa5412627a8eaea063096c804c16704f93f8e314872a9f8b096c1404fab8aea462a7cac6bb05513d9e2dc87009eaf13dc08886c3213504de27b81110d8604dc14e87b78fd61eda79dc19d1f6e19042004f038b42067277bd07f0e5520c622780fa8f631ec44184eaf8d7e1ca2735c5b90cb5393e0bf829a8eff14ec3bf47ed840e1f8c3f64e138ffa1432708c729210204d2707c59d0dd1223e36487288fe31b0439443c5878a209c3d647998af605d23bfc5490c29199635d82a68a5715c40ba452782ea05cc29b8011033d11a63c787b887cf0f9c234805f00ba393a234c3e71cd6016c72943e7809e01440298f66841715bc8cd418587ae09c43f84125a3821f0403b40039d5e45bc001812507f6412475783f320b20e0c1f3812507b63f8c10581850006)) (q (ReplayFast.packedGroup 6 0x49ae28286371a992ba657480b914c149a61b584008ccb1994888525b8a0e18ec92d5267897e133c1f252659b5e052a931c25d106149860ee815d82ba0a0a92fc8010645496e06991dc8da71b4c39b521f82b6487a354c6a924b6052a92ec0d7244d496e08f8311054e1b3c92cc72103a60bc2354c30502e21aa413f4293a1061f8414987f6a4af13fc8ee525589f2482a929c2dd05a60a02928c6d52451493e0e481dea49b1f8c103524ba33a100a911c171244549262828738a48f0c1412d91d50dca402479d45db8bb60912922d22f0275490e12e8d33245f033c9175085822213dc18e9085026548ee3f487e102fe0ad491d4f19a3ba0ec40678f18a48346ac6ea40cd81a2033291fc16f050548f60ae827ca45b02e48d34f3b9b5e48b40cf47dda2963cea3d6c7dd0f5948ee72782cf040148e633b81f8a2df45bc3ff52378d5e0a0291ad0a1064548ce27491daa4634214191522f819600aa42fc85f245b01846994219843204ea915c70d1b6548a62828736a44f3d840a5522582ae154a48ac2e505ae09fa489c913122a154a911c6a9050548861db85f4a43f0974015429384020a4c09851c18dca470290ec5a30ddd486e38e87f309b2168c34784830ddd075685281d505e1484e02191a4a41f4284192520d84be0bc2905c0b90269482629d85370ddd1b6636c82849faf0ce49054d099a123f5a8f8c68f0aa5476e1a383dc80ff01fc0eb51d58a120c6439d51cb8c86154a8e0c6df0aa546ce2148ffea363074c1d951ab8daa0d928d3c4f702693c2e2148f0aa34718fc1d951a1808646aa8cfc34722c1464e088916389ee04ca86fc25b21bd44fe31082028db30b940fc46cf8d9e1b642a946338c6618d42a9513784b6464a89ac4ff08050fe61c683f88fdf1c5c3f751318e2233a202fc38100bd44162c39212902701644094589870216226fdc387220933e61be916299cb0ec46fd4bf18b0233e2429c55919c90b4642982d08737014c1cd47cf86262fc238dc03d0f9d1c6602891ca874300e41d045ed8e3617b2344c7190d1109660a98258875f0cc41d7512d85fe43da888c4f90e5142fe27d90be8da314143684da189ce3682887c041225907f601f81fc907b017441e4f618a0e3d82883c0472365224e03288929f7f011c7df50fb89be104428950f789ca47c2871c4e5064242848f850df831a447a447c4f5111d4306267846aa17f0ec42158402a1270bdc18e508f89c647627dcc4f9210641fc09982910e5135862728d609ec30c54069813a9e330ff426c8e158b46120c1bb4e0989e214426fdd13507bd37de3a28f009bcf031c6994de3a34e37563a990c29ba313bc443447988f204ca6e6c2b5064911a609a846901c936fe05981349b7714446dbcb270e5136ce28483190e6d36be18882a29b4b18dc78846d18c821b443994da1876210ac1f14d8d882a038a6c4c061222135366a684029af313842894d758c7a154a6b8c771026935b621688709ac3023c0964d4da22a018c1fe4d378da2467a699c31922610f661e683d909b1347e03283950902224a68dc0330aba21e267cc5571ec1112e27483b108950b662cb82d899eb12043764ce98a3e1d22672c5830dee17123d2c5a320c5017e02f87a490db21b40c34ce18852187a669c28d0311159e2b4856697df0a9c7db48539b6637341be8db689a7017c26945678082159a3e0c021220d159e1a187e71ed1122e245852da27e1f1a269c593212504962b48124891715a48e0439d8ab60d0a1c9c39307a23ed216cc70d0bc907de02181f684eb011c105404d809a02fa127cd3719d21f0467a404d834a135c16c84c505ce01341278577041607bc021804702ea0f7c140827509a6122c1ce42758ce609d43898bee89a7214c67a8ce5035e33a21cec4d7009a093c0d2820b00221334296424f809a069426b84cd01e2122c1ce8ce90f82093c67a439d809a0694078848b09ae13341ce824f1a3d0e7602681a501e2122c26b84cd0ace093e269839d07fd03c66a68ce119ca069c674404d81ee013408f852102960cac682404d8cf206946b08577041607bc021801102ea069412481fb049e0b6417382811ada214c0789073009a0cac6d7404d8372346c6998dfb01b201ec0268cd306f20e644098dd099a7135c2668cd3080d214e4298cf89adb0e9438985e69ac3069469b83a509a635366a681b3035a35b26a6cd7f035235c269bc5671a3f36840db8d708acf06e42b34cf99b4206c46bf4cd3834a0b8417381b9035a3624437c5a7216601948f9837690a706e40d68d888f8306d40dc8ce08acf33d40d98d7485a30b446f144d38ce6166c90641f78aee07dc0bb42d19b76374213ac6730ad61862105c1ef21c503a62b38275234502fe05f8de7023e03dc07441158f823d7a074c52102960cac70a40bf9b4a0b4419a80bf1a3e0114429886f1b1a33e4269820b1a6e013406e80e91af200cc6b08d4d022a01ba437c1210246055c032802a85a30b44429c20b099a135c20483fe85a303a46bc8dbf0ad20b4406b8cf90712134c6a681251b49134e0d2820b01d235e420484d7099a06a46c680650a590b4620484c509ae0f746df820b1a6e03a46bc80bf1a3e1334168910f03b2004467c80dd0712013426981a503523634296d0730805134e2b4804121ee3da2105c0e91af202fc68f84090246) (ReplayFast.packedGroup 6 0x3ae45e443b38c620eca13cc17f1e3e06cc78a4183827e060c2bd84b902ee00441938279255e4a420c1c0d70af612e40bb8013002203540218327033609240c1846515d31d1431c446581ae09245748bc91d7230bc0bf8f1f168a19fc790418381ae12e42bd81770086004c00880d5005a441c06b819b0492192423286790ce62f2475c8c2f168a3c8c0c1817f1e563aec7938dfb1e51119637a80d7033609243248bc91d7230bc3898f231e5a3cac75d8e3d1e4e3c7c2ab8587071616fc1e18464a54f037c71e4f2396863c860bf8f23037238ea75cc0b915b52d1675c8f2101be38ea574cb451616298457492a716814af6284909ca5531654954447989ee11e295dc33f23914ae62d08646a56f141439c87370c7a470295ac59b0bc1182630492210aa54ace322821a9b7f13dc6df52b189a203ea749c37d1d254abe0cf85a5054d4ab61d88406a557135420352a98b2e1cea953c6c11c214a961b5927f89fe0ff271fd27f1ce1349671c8e3d036a38fa682cd3b1a0a036469252a39b62381c0dc8d06a5431694030819ea53f02cc89d529d9c863ce40dc8f2ea53718842005275a4ea3b9294cc5e1219e165c39a52978b2e1baa2fac6210be94a562db86589aeb115c26c46d18a0a1b446ba8738a25f13dc4478111225d4936917825d05e1491628392448fdb3f5473881b31f3d1f8e31087388da702e492a8629249a1ee209bc0b9026e332436987b90fc6081c31092488da702e49168135197a13b43694137857204dc65e85010e6e1ce435d86210fda393a947c309054512e69458c6706564a3c56d928b18ce087c5e48239198e42046668867017212e4184825b060a3c2465e922d0f721f8c948817d040e080431081c70e721334178529184b60a8a85bc133022242da91ad081198d12e69478adb25224a2c633821f04722f246639081199a0c341958adb179202e49378c2f168612e415c8cc9246a4a4e781916d0e6948d656d8bc901723c94282873907e648d47ee5291a51608c4633528fa5164a3609f8c668e1f1c3c141528b86360572840c62924aa420487652898daa36ca943c5f70cb54a1627a8fe2a50713fc18986e724f14a061898638a4ff399c0d58eaca4fb0c6439e8638a4df49bc617527b8dce1cea93cc6370e7549de3ff8324a4db188493647279002181e3d4812a8767181c1d9415da4ba05720b0d10705050576393816102ba2f22939c6ab05051aa68478cae82c30c1439389a3133e035c0b0825b0d51058617c8323185e1c9c9398160a12b01b484a527581b23a02939c7ff20fe465644790b7892e32f2393c2f902c233243938b8f06462c1e3ff880120fe1ea4824908f197a1234657472781ae0584391874d1992484417c8727179242dc617825b160e36c4160814b031a2d0a85bc2b70d820c843ff907f22223d8456d472799920be419187ff1002420c83f87a924aa41246b08adb197a327c28187270d761b0489b8c2e8e4f07643948727095e1884314812d198e42dc04283b1085a1a0c1fe83e1046a465292fc8010d470bdc191416182c20be4351925f171e468e3d487f3a11e490a321c6430fe51a8e35181cf05f2268c4cf8ccd02c20c8c40087a91ac2488c64f83651a6e182c8d1527186261b5415346a382c233345e486a302bb2e3c0e4808d05f20c8c83c880109c61f6c65781dd0d560572351c6a301ae488c0a589a3133e3c446d9863d1a6d1a8e17c873d0646200440287a90ed6358464f86a3010a04b42719243894632ba351c0d70296488c66389a3133e1a8c2fb860b1a6e47543108657246b106c84ac4ab19111a8e91183051346267c06b909505ca074c1408d370d46475432085528be717cc0eb45f58d761cea2b1c3b70c7a17d225ccf2f22963f52149d08301720a4c25c813482c3158c9218160a2330be491a8d60a17b13dc844416182c2096c43380d7199a2f2418987cf05f232f4908911906460c143ff82f121061f840e390bc82c3158c0b092438ea621a291ed23d03b93d2e17c923484ab34cc0a541618ac6058406b824a84330c64284885e82c3158c4338ccd01ae052c9388167034a1d4c182811f063242947888db30d76142410c82f9185e26744d089a319922f2415b831f0ffe20047ea87a91ac2327c0b08ee5014a490c8b5416183021fa47d481d904d2021c04581610f7e1d5412a829d01f23d2a938c0d70499491e18281f924770b9413e462b8c561efa433c71d199918e631b92488ac7158c12d863910cd06360c68dae8c730be466687cf0c7232f47b08adb09ee0c8c3ff880121061ea409a8d6101661f1464f486785f2096c4339119999a2f245c787cf039232f419187ff21061f8485ed22d15b636bc699817d01660802433c2f904b633345e487cf197a0c8c3ff9083245a2b6c31b92468ac730bc2b1886710d3430c66648678ac6192417c8cc9056e0c843ff880121061ea46b08223199a18e485e8b8f23b212bc92d8adb026a02cc3e2c50523b918ae434862a8ac7332461782b724760c943ff88010f521f6c2b1460385f235822b1c7e10c9209a417c8d6117922e3c0e49079211e02340ee84b5024e078c2b187f7007a095408390bb10ce1f1430181650bd64462937cb4302fe2f2291dd0d1046a0adc19288010f521ffc17c8ccd0a0e0c6431b8b4317921cec6b086bb193e48ec936c0b323b9)))) (q (q (q (ReplayFast.packedGroup 6 0x2ff409f8293046a0c4417e8c670e4a222213bc10504ed1c963f0907f198e30b43148f4101661c94658c17d040d30b6663928519792e0615e8320968b0abc15b8bfa960f0af4616489da10641fc90b90ed0166188410d469b862649ea0c8c19105511a6634c869b0a691ed62cc85528bb710242fb85da8f5b41643d690f68527035c5a187b5052608fc0a5426d84da0772149c7b501ae052c3da8adb168a2d0c5c78cc7052608945e4429385fe072405c8e3d21061f84149922d242e04d41028c2f197a33342768621061249ea44cc3130daa1d0439b4869891a2e023f9c31324a11f5e18986d50e8248a23dacb4302ba04fc5c78bfd18ce0bfc3da87d7185e094c15790930ffe20043d491d9096a1fdc0e488688faf2e3c3eb8c6705fe05745fe87f319920af469980b3064a1ffc40087e10f52476425a87b910d308a45e447d798ce33343f98cc9160e1a8a3dacb8f027e319c06b87d70fe61d4c78887b51a651fce17f8323234620023ebccc718ce333435187ff100241fc3d491d9095e3f8c7b08bc88f730724100875f02fa09446d747b5842a092a3c6c44f089a099a135c2cf04d60772354c741218511a607e81010ec909265a180e7827e0cac0734209808615c40bc41e1814a027c01581bb84c220c209bc29b1961039e3da8249026e0c2456d821f10d205745fe8b8f02be2d1466380d71e2a3b5c15f8cc901ce07843ef876d0fe5039e0ae8bfd171e057c76b82bf199213e435480e722221aec2558c8900da082423480b3037508261048fa28d5317dc1d884090836193464490ed11321ea48ec86a909b6476a0ddc0e721da1884325821b02fa06ea073c89d0f1e425407341bb81ce06ec3eb878c8f6b08b4124c13f04911c9615486db0d7632f427a87248493035c75c8249065604dc184815d17fa267c4d18bc9198e2b6c17e80b9210233347848cbd245a1ed43dc87a90f1e358414d8c9f195e13a48ca806d19120d1c1d892b70852184c1ee519589d2038407280850812106c89c8347191132c62518cb09e4f0a6c8ca4eb982ba08e45fe8bc9171e0bf479387d90fbe420c3b691d9095e04fc56d8eb902693c6e0d98f1aa32b128c5e04f2782be3c9a405c6111e591fae3f5880a826f04dc5a1429b85fa138c082812a826f46d492e813702ba035c8da814b0f562ff4617926f18ce094c17c83210ffe41fc3f4829b0d76093433591d5199a46543a651cb911e125c5fb51b5865604da8d9d16d1e061cea09bcb432366035c0a58f61026d46ce09b815d043e2ff46178b8f168a0ac40af8ed79dca1ae47d4413782ba035c09b814b0f562ff45e48c2f18ce094c17c831d0ffe1fa472786bb1b66333436486c1197a125c66447b7836e4012369c047236904de0ae8bfd179230bc12982b105fa0c9c09b8239171e2d1476b815f03924a4c0ee8ccd0fb21c5c3fb4137864e04fc5e481370da50a7608884f7053a1edc0994ed7971e2d14937815f1dae1ae47cc519f8ada1ac23d5c7ab17b20aec60547ab85620ad45f342778f5609da09bc15d17fa30bc9378adb04a604da353c6a70aa5341668282f08da72f249378ccd15b61b4c663517f8046005c0544f29a33e1ffa76fcedf1cee036479441df85ee077a31fc63f23954306203836b088517c62f884069c23009400c80a6897313e4099419789d243041f241838c7647720aec15d0972060c112832b1c220c044d1899f061e096c948820d04fa498496281970086341285bc1af1ce1065e12d830f22fe065c104920d0aa538460ae90b7030612e406b832b045a089409f92cb171e30bc5a28b4319922b6c03682b91912430c66686c11c223c5406e91b2a59b15c42b68282a59742545a150b782ba42dc0c18225065630bc5a18cc905723a0285bc1830656430c09f84b9171e30bc56d8ccd0fe613e43d39083216d4b262a485410ddd4b1e280873a85331edc14c52c584fa49840bb52c38aee185a72dce5b0e5545fe390917ea58341fc876418d84b6063214ac4f922220a54099520d8e3e483295fc04305053c668ea85090e3a3c62957c7a923b117a634585e90d5d4a7622984d8a51705f489f468d8502498434686ae8ccb41fc332526184fa15ec140523d8a0a18dc1d8842d1a9948d635d8484a3770edc30e519fa0fe44420f1c7ad03c5060e94581829e5b10b48dd4f27811a09e60e481dc8307319c5e48301030604fc56d827905fe07241408f2704b60a4c6174f27811a0bfc3ec92608307060c0aec15d18cd176e2ed86829e470ef48874f2189d20f7278fc5b70cb53c5666380ad0a72327c3008ef89dfb33642004e6d8a0e47723f1d0830fc204d410284ed0fc5218e12d88629cd316943754183827e060a72dc76d113d1f3e12d87ce9c7b0bfc3c487a70fb2038c84791d91ac24164204841b195e136c64f85f7233e322271dcefd00e9060e25c818317920c0471d8adb1c7a096c3e7827903922d1465e82ff245a1ed43ed923c9c7b12e45e48adb017209e40e48c2f198e2d1417f82930f121e9c071908f083632bc2508c889c772f24666923515b5060e11f818284f312e45c74183827e060c180918504f12ba61868ae880ff01fc1784279830609e45e4914b065630bc5a1817f0fd92d160468b8e88cb39a472d81b51cd909e60c18465179230bc5a18279033a166c195929c84f305fc13c8e3a88cb) (ReplayFast.packedGroup 6 0x18dc18c91d5004e168c1fb80d3022a0d241a590b90c6e47542828fd7038e48dc2a88455245d071e18c86df038e24540e283b32449071e0de9290822b0de40d283bb23aa0c6409787230c9209a41f083dd010a01f426d802d00864afc0e2868b10be0a7c89986af05120bcc2aa82d7038e05943df87c721aa0b1c40a8857000e443c7bb81151ef5071e1ad81c7073a3ebc7ae8fb1000e17ac2c087590f3d071e40690b5058e215c00381c686b73eb47b183430f36001a16bc4ef0a2207ae96c8842838f3d8c7b281158b02170a03bc63723aa168c0698319023e19dc2828fd70e8a1c741228305214a01dc08a83e110a207e417281d3024b212413f4115823e0c1485280a521ce45aa03bc11f0e3a0c6418290a507ee18dc8ea86770a0a3f5c39e92a500ee0d241a581c7245e48dc90e825d0d16079c1424077823e0c1485283e1098a029487340278b460fdc1af86bb019e032c069811f01663f5c32482690a1613ac1ad8483088a1a3c1bb923708ae0de412d8015004e02a48d1929105ae07ac66c92210506069496788490aaa122c51a80770a2a210441990c1148501de1fc852d024a38b476e8ecb1d7e045403b4125877a3b447618e33024a3b8a296cecf1d8238c477481251dc10fe61e083bf205e3de48148e89009e0fe2245c48b0a2a1e4403488471f1605943c787c701ca0aac1e5448b8826159c245862b1c5a3b1c76e8ecb1d7e013c7af80330a5918ae3158e331c4e38ac7148f5f0fce3c8a315c0350f86205c3bd876700ea05940278ec489173b3c7608e311dd23b8401990af0915159e06f85671c9a39147398e5f1d123a2c7af85eb0b0218aa726cdfb219a160440b8e651cfa39343b38f5e8acf3a1c75385671cc54b7631b850525060c4c1bb86e50e754b6e17c812ca5b31ea409652d7a0f22dd22a1c3770a86115a96ac25d01f54b4e93b8b1ea5a3154c35781550505120e241835aa59f0fdc63452cb85ee246a90ec73b241a487294cc41918f14a362a185370d5d4a2626083fca4f70b948d1527788261e4293ac4f302694946279908895430b0415a8aa08123280c5ae8091180d490e52d8aaf05722a7a91bc431254a48741fe4091882602443c851f1909a1dbc1924c9389be137464951db826a472e8419276a36b133c20351a385021a2c8995195a4c648ba899d261246d43de3fe8514a1cf097491750c189de11d2353c29b2306464a350c6a10d4d42ae1d880a3085e42aa78fc40d1e3d429e89690a1a1421a8a404c80920911eb604b86010f5942563149132a0b31ae41f04fcf885e44e213bc69d04ed3e8e0708143148d3e6e2b590a68d6315ec3584c2398462ff276bc3132491007e00f8ed70aa52c662a9801902f52c2e06c8ef48f571eac5858afb055e2c62795d2751e5d159e0ed85669e4f15c494c4f1ba13a47c426c44c5876210a41ee83e1098a45aa78bc2bb057e319278acfcf035239e276bc7c1004a0352692cd2503723c6a6d7cf171e5606dc69242678d22099a658d08d040d0466355828081c3038406b814b1ec2038406b81190499039e35f904911361da437f40e181c2039c08cc1a5023132a617a82f716a5019e1b9806698d3168c8734c3183920bec3af4b4581661002313c4ff218244d2149cc9f171e180466340e196860a4c10e80e08233046486180e181c22d0a124c3f310e1038612480d7029605745fe8293046a038412486270ea60bcc633832310021ea45c0462782ba2ff407082f30492189c5a28c668c4f038414981f303e2046428482d30e720bcc313832310021ea414d8caf09d236bc43847eb855e1faa5a2c32310021ea46b08c9e8f1b15dc30a46278492319a13bc2fd04ee0a6a00fc023003e03522d6c3130a0a078431e873a8397189c2d68658838f1cb48d891c081c3092406b80e1029504de36a873a81c305745fe811901c20a4c11a824902ba0bf45e48c6706461ffc40087e10f520a6c6b08caf193e04dc2518752826f13a42848319023e1c7478886211a6602cc10281c705e21e3420240e182ba2ff408c83190e3a047c8528293046a092417e80e10ea61b548ea86211792319c19187ff0fc234cc65882a881c30bf408c8293046a092478892890c4234cc059899d1342268c5e48c67198e332415e831f0ffe200440287e10f521e3c102829b1ac2072c6578c9f09d203847888319256e36bc67240e1810a04dc0704249968a0922611c69d195d2d16118829283c314142a991c10c821cea09bc2fd010a0784093813701c504665a18c2302324342583cb0717ce2d145ec4b0798622d145834c3198ca0acc6054c2d897a3e6a08ccf610231308e112811897030a6c921411982322d0a392c2f5170104de025810101fa106c71d411d85f20c8a08cc1190526035c118814a82332d0c09b813f0e9a1c92003c11d000e0462392c137027e2f24666815d17fa319c17c832310021ea46b08293053608d464f8caf18ce0be41918c230ffe41fc08f8db10e49308e15e8cc88e4b112c61641378e4a04fc0ae8c2318622ffc63482f9055e04dc18e4c238e4a4a340ae82f906461ffc400907f1846472c5ec4c238f520a6c83f84a31846223c24b8ca89d731ea414d4e3d8646428414d4cb1816632c26d7c3f322f11c963928ccc826f20043d481368e4b04fc0ae8725173e2ebc17e832310021ea4793472582ba)) (q (ReplayFast.packedGroup 6 0x440534db787f2144a6bac5a70aa501f603e90e49a23097c352828099f339cc1be8e7499273fb41bf8ff4824b04941ab46098aa6074c3044c5f89e2272262bc53706ed284e17f812a891713843d9407d80fa284c2454b179c26227a589cdb70a252c0617c8aa1864645644004a599dee2102514c4f10e51284e388925322f1272617c8f06937f0b74169827e8fcf0bfc3cdc4f11e0d01f6335807c8e47132c26a83fc80fb1d143a390e500fa128c245468d8d1a10c44df8a588d1b28a451691ed1409095642881ed07c1071e458840b115901f612a87470a16052c09c825500fa1a0434685071fae033c065815502de071c922921f2561095612a823900f9122e09f8254850f01148c5424589be13746224091987e30148f68c4280fb1d14013879b0e8e19dc33e868121ca02cc28380d30196033c7eb8245092e1c2c3888283050e06f490f82a90502138403e82f30122272450940918a2a21343b7884120fe02443f3848b0e451f9e046879081230c8c3f38091111e2daa52fc5770c3901f684581c500fa21441f04a59946e102c5164a5580a633e2517c45325a9284e50989db08162762509c2ff145e102c8538a12945f28dc3ee8a149393106420992d71875122e89687a910861454205848a938f3ed41aa8579050526fe20591ed140d26e62b6857104fd10c62188a28922b15bc8c5485f89ba3162424c6c10d92317a3f3cc51144249dc628808f14411f762788f0c8f670be478647afa3d229fa092c04702491e967178e9f07863a123cfc4bd25111e6e2558745804e142c3a24767a3d22b923acc4f11b751d16195874c8d1b1c44141425d822a1a3212ac0270a161d3208ac25d022905b629d9204822b0ba412f8d74804f04541208255022a009c33b8681048208d40b683b109d23c841f1834f00f905b608a8241046a02b428286370d023f5c33e80270e8a142c0a5816d232a1cc60aa815703891c8e5178a1509de3c32260c4c113711b664b2857585f2159e259851482db05b42338286898344b44df4431881628ca0b6c16d0091045601387450e7a18dc282811508721b648ee84030802133c260867d045e08ec2508de719b2138424681d708621384883846b0d2a15d455884f303ca1444420884521061da42b38c410e4616f458b919316011c8e37f87030522304236cc0ed02291a3e553912d14dd0286050802a8a4b0c4c15143f78a6e47fa08ac7450a1604540a543ed85f21aca163c0610a49004e009801101a904563408d330c6e141439e8745004e04541fb83fd07620fb406780d30a4a02cc7eb91d50632047c38e9263058e3ed41228305214a4914022923b247118ae2098c3a891728ac2098c78858f498c1fe83b10982133c7eb846b0d4a123494886ef0a8e4914122816f0692012404282c687ef18dc06787a523a90fb6067850523aa0c6495485e50d5a15bc3e483fd099e130423541158942009e31b80270a0a045407691dc822b009c1208637004e10e4245823b0cfa045420083f70e8a1cf40eb8de719260fb4218c349163a0be4359843114be438c52a43ed9bce324c282850b07da12b4240873b05ba0b4c14086950aea2ac427981e50a22210c42287a90ed23104315868f0db2102c6088291051a3f6a36ccb130572301a347cc4d225a2dba315c62b0e0647241c583871ced18ae61f8c4d2576315a2bac2f90d662b1c222d0a714fd075e1899290822b009c1208637004e10e4245840106d60d7c28284030752324c3a2873d03ae1cec8ea8313022a0b3417c8ab109e607942888841210620cc25d8c6108de15d208ac115156213cc288884121060ee6608919318c10dbe3d7832283af009c31b8439091610041b5836f06be141420183b9076e135c3a2873d0d761cc4117823b0a4a075c22282f3252204f46498115156213cc2888841210620cc630857588ea464c2238c088acf303c8c98c5e822b1acc21886b3022914b63d4912c8a4b14143ee87fb06261cea262cd11017d122e076802688cb15d41aa4431a4862a8453282b714b1009e3a280271a6643921fbc3f72165009e01383eb0a1610b427584310e8a1cf431b85050e3a052c29291d509b211f4256445585a609f2222c35b0e62120490e43f98f6604ca013c02704ab142c3a2825487ef4a0c44941e589e6079409940278e8a142c013814a8767470439d435b8e3a096c8ad4115864a201c3fe8ad500ef13bc28840278cfa19dc28286370e8a1cf418c80d3004e0ff408a807706b60ecc42f81c48767142c94184ac86b7133c2828fd702aa05b496a922e80ef1c7428286371fae0c640698245038e04541fe83b1016601dc3ee9247010a0d24163c35b058e1e444e8435ba5a6271a1a4c34907660d6c0d581b708c90ece1a481b9035e11921adce5d03623e621a4c3491e2a069c0d9846486933e947ce81ad1cc50b1e20c840b1391071e08f8305214a079c0b7924c822b18dc28283fd076241c406991d506323f5c08a83a7058e217c84581c6858f0fb436f86e5050615e496841158c6e14141fe83b120e247541228305074e0fb408a82c705af1a2c2bc86ae858f0fb409281c786ba12549044125860a011436c4115823e1c7418c90a504b61b9409240778c6e475412d86e51e75009e067863723aa0c6433e86770e8a1cf4282871d0e46168c013807720c608d4391871d0a0a) (ReplayFast.packedGroup 6 0x8d416285c70b820e341c583850aae21644408db90d02372a440cb191f7d21666c38d831b0a0e4c6c742c58df6215442c885b114234ac15591091aae013c14882c5107609a47df8d8290bb001443c82e905c60a8c0d2885d046a2204442cd910cd63662440cc1b0df6160c0289109110a22841bc838b070a21542e0855511022c6613487ca91031c8438f815511023efc58c859f1b85217660d887b1a82155c6b1885d1b1d350637d85830b8221544508c17071a44246a08d90982f1bec60b8cd380a220ba60bcd57052230cc2558c1698371bec2c1864910f6306c6c78d571b22155c328804f1a82171442a885b1f020aac41e883b19a535061c5838519a72e8c6c24c1b8c9221ec37d858300a201e4450885510ba35946b191650ca20e2c1c28ba31ab921ee390887a90bb014403c88a110aa1f4c15586fb0b061f2c134885d105e01d41e591650aaa00b40bd81ef03da348242ec6fb0f9609a402880790fa60aac41d8379071a0e144408ba31b8621442338d5110ba38625d1c59f1ef63e62440c6bb099613442428db510a21164233888090f3070c67b8ce719be161c37d887918362f5c67e859f19de11cc5d14c1b834a453c450885500b61bec2c388850b820de42ad855919da33fc233885097af1c84324864b19f621ee0f792c290f306948a788a110aa161c390871f02aa3dec676855b1e863d8c2e0838719de33cc19b85530aee33ec325882187de33f2002c1c305d20b8c15181a50e3e1c7400288210dae340a410c71f0e3a20846ca86d78b461b5a410c0510de6168c7018d6922a61f4c155883b1b8e20841bc885108ce2f5a41dc38b22a11bce02883370e421c7c38e81551ef6154c2aa857b0de620ec36b8d691c3e1bf4669483b8e3e1c7441d46f38e3e1c74379883b8dae380a379c71f0e3a0e2c6e386d789021bca002c1c305d20b8c15181a50e3e1c7436b8f7b000a3eb46ed8f650de63de42368ba303130e141c58db4800b0f9c38f871d1076001467b8ce71a0633b414686eb0ab61bd40c440059076001443c483b8e3e1c746af8d691aba356c7bc86f30dd611b437a836722be3d8a002c28d000a20ec8a98dd2800b1c7c38e87d10fa61e84155800500ea11b401a86f31b8d21e638f871d1b1636146ca8d830dd6156c01a86f510f11b5e1f381c305d20b8c15181a50e3a15fc36b8d8b19ce36146ca838510f61dcc1558f8110b60d9c8a1846d1b261c24376487b870a01d40188d408daf0f9c0e181a50dae16747018d031ad237741c291530fa60aac410c0750062354a36bc57f07ce070c17482e30546069438e85a910f60a3466f8d5f1aba0e1436b86ed0c5e306a36bcd5d070a14dc2bf871f08da1b5c1b3881b104242d442d91431ace1abc23384591ab6156c8c3487b8afe070c0d287870fa6208443d846d1f1635740588d469f1706941b38ba3070a357c0588d4a9747069466f80b119b921ee0d2857f0f0e228442a87d11a5614dc0e187210e3a1bb437a8f8b174607ec10e82290c2e21ec7e08cf719fa33ec60ec5570c96170243dc57f034a21ec67b916519f521ee29b857f10f630741624ba38e3a1bb437a81a50afe1e1c45088550fa60aac3e88d2b0a6e070c60d8ba30c9208d47d88fc119ee3d8c1c085c119da33cc2ab8047073e33ea7e0c1a5070a0b147b282691f7d3ec60d285c719ee0b1403a8c1d84d200b40bd4c1b99be357c1c291431ad61c146b34ba397460de48694ba39746307467e8dfd070a306a60ec71d0dda3f047d88c1c9f831c7437686291f62305a5d1c71d0dda2e8c7d8c70b1c0e0e146834faf9b960dfc6834fad9a0637741bf8dc69bb7339c6c2837f1b0520fe6c08d591b3a20fc6d64d3f8e3e1c742cb870d0dd52f5e6a9885d1c3d22064408d571b0a35046c9829108e609cc5eb48818df60a3c6ed8d671a7e35742ac82730d0e22047e04ddb9f5a11cc6ed885d1a8d3eb61478c2a9f3b36c437d8e249f330fbc6dc4f8b8e1637827bdc7210e3e055419a857d0aa53de62c285871b093d966e98dbd06fe33da2e4c55b0ab23712213c3bd0ac217242134f638ab60df48924f5d8b0e171279dc05d08e60da2436c58710d93c5626e8e089dd318a43f74ee389e63c1a1d9c30f07653b8640387fd110d3b7615b831c9da30ec486c4ecf85ce0b8415147ed8fda06b40d38e669d9719cc4384ec783da484a762c59322013b0e16982d51463224c1514a279d86289c2058a309d8710642098c76962713c45894a23882e107451146578cae3b063b588469d7f43dc4034e8b8c8214141fe4e8985ea0af44044daf85fa04aa692cd251b5d19d633a91309a3706dc68d4e6585f2399273ec03300d139d627c91de8b9f173c865477985f21de252cc4f114b2144254fc5a310391d1e17f812c8e8b13c42798a6880fb19ac03e43b985a60a9a03ec07d01da01f421c822f04821d143a380270e16138424b840119b204f456b82a90a222104426908320fe1dbc1dc811d153d0ee61f683b89ccb0bfc5b84a9f95562a7c4478ab29cc705bc13e4e5f8956125c1bb47f582ae1fd23bcc779025939368e59216850f15bc1434ad789e213cc2778ad69c8b21343b7811c80fb0cac03e4e3389960ffa718c467050138be05c91f49c530c247144e2d81722bba714d1a3054d389e27991e89c27132c26a8402898f131c8da4dbb8036))) (q (q (ReplayFast.packedGroup 6 0xa2e195874e84131c7467440ef874a03ba0c4c1ad221103be077867f07ba148422140ef81de132c1af80050ae20a2c95541198b9a154a005c379031204647da800b0a6208247d745318a620e0c1bf8db88a6333cc1bd8cec80170de408c8fb5001606246778db50712373c264cde10413147c104428b8b2a0a2a1eec2c5000a135426182c31d8e0f9208cc18900160de408c8851058a14842c182098e3a0822162c00509aa130c1ef81f707b9082638a867b0e9104660c48379000a0b6c17481190bce0b141048e31031200141bc81190bce0b140fb800b09aa130c1ee867b0b050b1600284d509860b1488383df0ce20f9208cc189000a130c26881190da6448a08cc2db05d20462162c4d50986184433f83e2831306240058379000a0b6c17482c51ec906260058379000a06243698851099206260c48cef06fa33b20c3d0eb19e60e146e7417b9b7a0dec6f2400b801622040c38379071a14c40bd81b90362366c0aa857d10b23602298c39310a2001436984c985b60ba471843938dea1c7c38e83930fa2371a1c9c6fb1b3505ee00282db05d205ec162c2c50da505ee0028db902f637142648d832166224c14483ef08da12046e18dc70b020e4c34386ca8993161c1f78dc307262154450871910f10e4e60e8275858637020bdc33706be001439084d505de132c17184c305d205542bd885918d205ec1528d9b1b060a3c58687111b95062e2e48dc10cea372a0a7c28f1619002e0c38b1906f2001467b8ced220e1b4c7da8851001616d42ab85590b6216cc67d8cff0c221aac5a3400b830e33b47bd859f19fa132c19b815509861c8426a82ef0afa31a4681837910a211647da83bb000a1b4c134910703b22c6467b814f0a6214cc0058cf30c9e119c67f86f70d3e21fc432860504e9002e0a7818719da3dec2cf8cfd09960cdc0aa84c30e421354177857d18d2340c42c8ce706f215fc0028b1919ee1c740c5886109922f5c4508857182e002c3c385c10d82240a0a7c155030e33b42be885919ce3dec2cf8cfd09960cdc261872109aa0bbc6348d03163233dc0a7837910a211647bd857f000a1b4c134846719fe1bdc343869f10fa1d5c2f5827584ea33ea0c5cf7b0b3e33f47da83bb000a441c0ec8b1919ee0e4c67d8bd71031061e0aa871f0e420cdc0c585530b3e15fc42c8881070e0e2c6798ce719fa0fc466d81ff00ae2f5c1618cfb0bd618b443987d5030e305e0d78cea97bf1a04683418b91020e1c1c5837919e600362bd85770ab60cb417182e907e20034025806519be339c67d8cff19b6161c1f78cfd0bd607fc0c58d0317a70a8c0de418b829e1a1c14b85350faa062a006c53706ee11b41f783f10af615dc2ad832d19f633fc66d8cfd0902337c68180550dee1a1c006829119d5220658c888119ed2c660aa857109a522061bc86d79b46001417182e91abe21bc6c582a3051a06b40028b0e837b1c7c38e86d6800b06f400246698cd2378243dc04f107521e61f88d2e90bb00d48b948598e421c7c19b8d74907f1c7c38e85a50dd11f462d184810dd11f2e2ad838b230d1ed68548f5c8d63198443d46798e16381a317cbd3180a2f7c1598c3e8b073ebc6f044d38e421c7c19b87b48797010c0f6839f81d6444a161c67910f505ee39084d505de132c2618dc71b6a0cdc634416b8df64534884402f805e037c039405f8e3a1bd467440478e421c7432381fb09a500160d282e305d20a8c0e1800519d636046d180510b0e05ac6d682c3008e366c02f855b0e3e1c7487985c50c921bd443d887702f6369a02fc85b055620ea023cceb0386368c16180510e42135417784cb0986055419a857d18d236743178f7b0b3a36a42658155066a130c39084d505de15f46348d9d008e33ac0e18da30586161c0d2871f00be36ac1e5816703de1ac46d386f522c9017e2c3855900be170c6cf864b073e369a1e5cfbf05b60ba4384846723450b0e1c583851b3636742d18f7a82d700146758d8100a235640e18da3034a0b6c174914f0fa60aac0b582c306f20e2c6cd8fbf058b38c442842c39106350a0b5c1c3000a368c6c081a51ab2453c45088550b0e33ac0f7816b1b4e0e348a4416b838600146d18d81034a35648a788a110aa1f3485a858719d607bc0f68da71a1e05ac6cd82c306f20e144288d9d08ce2e8c6d58da90dee3072161c5571b0235648a788a110aa1aec2c3883f0b862e8c0bdc64b1b5105ae017855723f101d61e18342800b070c0d287210e3e055400286bb10f20b146c5805122121f343e982ab0b0636f4196803500ea01bc7b28389066e379416182690f9605ec0b583cb0aa505ee2c8814f237205ec6ff85550aee1a1c6fc91970bd60fbc6fe47cb8086347406c83f11a690b0e88487d11a560a3c38e87cb05861bd418d8e070d021d2a2c1c1a50386362c88487d305561aec38f857d1ef60f2c7df82690f961bd437c8dff08ce1aba1e5c1c31b1601440d281ed1a3a00bc03780d901be34d46f283f107e616a2162c00510f20ba417182a30df62174162887b0796355c6c782910aae192c60b8c3306f20e2c6c184a310a10f2e162887b0c421bec2c188790d76069402891090fa622841558855183a1f2c13483cb107637021e5c87b038606947bd85a91f7e07b4690802f079601bc1c680d91bd20fc469c42c58df6160c43c81a50c92) (ReplayFast.packedGroup 6 0x135471940758782036c21140718e4215dc3384059807e366c0dc8cec808f0164766403f800200fc1628721008e37042bb86150316197c6e5404780160014594804700020d7c1d3405f837e0ffa023c03f0002002c00287210e3e05542b8805f008e371c2cb89010aa5017e1af87210e3e23b42a985950e45011e2b88001007e36e400580050e421c7c0aa807500be01c43268dc30b2a16c40238d8280bf05540028001007e15c46dc82c500be0f048d08d1280eb0d7c6e586630e4501c603888fb02322d1a038c5d90b9623f42a9405f8dea1c8438f871d11e219d42a9848f00ea372a01fc001058a0014077805f03ee15c4077856100e200fc000800b000a08241cd8459068a205c3bd91ad19e50e6e38f87130d5d082626184d108d6121a0fbc0ef00e200fc00082c50016001426184d103ee15ec23582090736121e6f6845b16710e6e8b990a90b9908266f28dff077a116c59641f781de0004162800503ee017c6f241f783ee03bc00082c5000a08241de8651166108260778001058a00148d082091a3107de0778071007e000400580050c920e6c8d081f6873703bc00082c506be002c0028de5077a0e9c58f41f78ac216142e18857216a45cc01d8d1881df01c400082c500161c8438f80ef1bd215dc30a86490aca37942c290fd08b2116c6f686af0e2237d2077c07100020b140058005090e127c2c480ef0b92116c59088f303ee0e6c6fc41f7800a1c8438f815503ee15dc68e85530b961852077c005077e2cb422d80ef1bfd162600082c5090e127c03880050b0a16241df8dfb165a193c22d8e190d6238322c4c0710002121c24f85ab06be002c00285c908b60e9c590449f8e3e15ec35786f50e221c4c70385891c2e00140fb8d26890f01c400082c506be002c002872109aa1c7c26584c309a20554235857b0c5a121c33c866d163e127c599466d899613541af83fd02aa132c38f84d50e420014005835f0af6121c33c83ff037e19b424f849b0cf519b600282e30e3a0ba43368b3b16961aec36482a5161919ee4768b230c664432243c489090e23b458f8b230aa61044592863507f919e62bd835f000a1c8426a871f09960b8c38e82e90cda1aec33c88f5167a1b0458482a521fe0ff233cc6bb0e421c7c171871d05d21afc361890516220a9487f87228ceb2cdc35f8b2e8cdb15ec390866d0ce307bc30e466d8e3a37e438380028c5b1164390871d0b0a43f432486151c2e1c448d745cd8b0a194487945c9800a38340fb8d2280eb172c3a4403b807601d22b2c66f1be9147e30a865d0e450e6e2b88005234234820c5c35f0e4503be6d5800511e21c8438f82e305d205542b885530b36165c1528d931c3e0a3c582407180e200046a4839b058a002c00284c309a211ac2bd818b01de352a1cdc005077a0efc6a781f71a15062e389871d163e2ccc59b8489165e1c1c35f8d5281df1c842c280ef1a1637ec32486510c2a353a077c005234101c600082c51a9201c438f80ef0d5e1c446aa40ef800235241af800b000a1c8438f82db05d205541408b2902f20064021855319ba0e9c68591cd0b2a3542038c0050aee353c02fc3bd1669000603880010016017c0778d071b6216148a188551f020e6c6e540ef80be03bc951405f80e2017c28f85650dea1c2c6e3818b14aa340a2b2c71d0d021d220c5cdad0372340a038c05f01de380c33c805f01de380c6de80010e3e0b8c38e82e9031614dc2bb86e90dd637e42368d5f054633dc0388dfd06cf19b42d84071806a01742b2800b0b160d9c40d8823216a1dec1a1807107760f0c06b8d1d0b8b07b4056418b80be03bc70180011b4636f434a80050e421c7c16d84c305d213440aa828108d6352c0bc827308b6006457c855319ee16940d68d8a8003017c07780011b4637fc701818b0b8a362c0d68cf68b8b15ec38f85cc8afb1a042be418b800203bc6ff857b031637e40028dbd09aa130c8d08d1d07ca08261e18b3483171c7433a8e0680031c74000855b0aae062a000c20910ae215442d90b51f020aac0008dc519fe0e6e2c2839a80033e0402f800b0c5a00046a28ced00a6220a000c57b00161c7c2e286af08b20d140008ecc8b8b1c443848e2484131614005871f0b9215ec31685c30b8a192437a82090d5e11646e58d55007e0d1440b877b1a0e014c41d462d8af6161402f800b0e3e18146d68d9b1a861c2401f86af08b20d144068f810c5a20fc6ac846d00ba0d9a316cd81036233aa302c1b9035e339c2bd871f1a06173638486af091a20fa2e4c00b1b5617240dc8cfe8b93170c2e286490dea0824710405f8b92017c34080ef1c0d17262e4805f0b9a18140dc8bde8c0b1a046d845cd8016163c32490f310aa3e04340839b1a0d17266e5868100bd160e1478b0e80bf160c02f45b5895608222d8c7210e3a083c95c42758ab6155c13a405f80be03bc7038e1d1b960b0c70b855b00161c8438e85b10a6e191c1f9820f1a7a366402c882f1b6116c600580050b62468469383c3073a16d440645b1800a00b401d817703da349a02fc5b10b06017c32582c31c2d017e07785b10b0600142e4805f25462d1a2e4c6f50b62160c2c7800b1b96156c2df88550b6b3e0441e8d6a8b67369c0dc8cfa8b6303bc70385838e3a0f722bec7110411017e35d805f1f3914ce17482808a630b0c6fc43dd8a3e)) (q (ReplayFast.packedGroup 6 0x1dec02c8073035a368a02cc001163200340018409058a037406f8d350796347201fc03b001a000c20482c500160014390871d0ca2155c01f8d830b0e06c4028910500be21540fd88a10f0e01641e08d1323420f2c29b8d2f0e32370c323866b1b950166144800100061024162800b000a1c7458f8b37037a0e4c6e38b330d92124c597403f800600ec328800d0016217485a8857220a00fc0dc8d80807f002c006803b0006194442e90b510ae44141de8409058a001459890f30b02221201dc00116320cdc006800308120b1400587210e3e055401d82091b8237e401a83bf1a4200fc705859f0aa615ec70680591b1e06c402883cb1a7203740398775216a07f46a740598412000401f8e0b000a01d201fc2090006000402c8d8f000a33643108409007d01661048003007637041df8d2100022c646fc800d006a1024162800b036246dc1e58d388077000c20482c50316000458c800308120b1407a800d006a000c3e188170ef6082401d8059001900ee006800308120b140dc80711b4d00060018409058a000401d80711bad00ee0008db50076374c0018409001a0e9c162800b000a0ef458f81b91b3900ee00680011b6a00d40018409058a002c00281550ae200ec6eb8561077a0d0c4088865042a076413a8dd90232192486787151bc109d63268818842b00046da80030076375c1de800d006a002c2b08343101a22842b880050e421c7c0aa91a50032154c2cb859b1bba36140c48d9c82331c8438f85950aa625ec3318de08077000458c800308120b1408c866f1bc100360068001007500360008cef00061024162800d00e233ea104c003081208520c5c0711b8103d60388df881df41cc01fc20d1c25003600683370006002c00287210e3e055467b8cfd19da167c2a9857b19fe00fc077915510ae42d40fe8cdc81df33dc2c38ce700eb0194839403f8dfa33aa006c003001600143268cf719da16040068cd71bf6433440887f9007e336c60b8ce7041a336201fc64d00e90036001862108120b141e58e1280070004001800d19ee00ee58c8cee801b000c01f8001001a374c00084c8801b000c01f8b1907321b5a001c001001a000c6da8ba31b85000e006803f000600044108cee8007003401f80010076376400180011b3a06e46ec86691bc2002c00285b51649000e01a80030aae000400587210e3a19241b38d851ef201446ce882f1bba16748eb864680bf06c4028886c8077003401f80030aae0fbc1cc85ab0016001417182e91b5206e401d886f054635946c88b0305221bca01dc5a70b4636446698e1a801b00fc07785810006192c0058005001a03d485a8399007606e4594403b8006155c0058d9b006a00ec1ce805f1a1d03d62c0864b0bd6155c005800510ae21ac2e19105037203d46c0400d8006155c0058ceb001a215c2e185bf0dfa1bec3028cfe801b33b400185570016001485a803b19ae00348d040f5a31e3362077c003000236d467780350b02192c2ab800b1b3a06e48798857216a00ec1ce8d1500bf0eec07a85c4801b0e6400640038002000c1618dd680072c6429883ef0016001417182e9058609d46e08e0b065a017c1cc80ef1c1a062c0018481146206f20c5c71d165623ac2c088530d0e21543ab8e170c461a0459240ef858615f470b405f858616ca02cc87b1ac500fe162803f00e237a201fc0591b7200046e78b191bca156c005805f1bda00fc0778deb03162fc2077cd9f0002373c58c8de500be37b401f80591b72156c00587210e3a167c07782090c92191c0f6820f1a32361c3da803a841300046e78b191bca367c077805f1bda00fc6dc800b0b8e215c85a81fd1a91062e42b90b5007607b468c405f8002373c58c8de5066e36e439084d50e3e0bbc26584c302aa15ec42c8c690aa615fc2cf8deb0c9637c46c3855b1b3e06bc0b58cf280b336e40008dcf16323794162800500b2346402f8de90786367c0778b3480bf1c8452f40598002373c58c8de5000a010c0bb857b1bda00fc005818b165212ac5a4403f8dfa367a000c001007e016402f8de50317367c077c1b919e5017e000835f0e460164000835f00be198c6fa405f8e42165426a84cb0e3a082202cc00106be1c8426a84cb0e3a062c02c85950cce082202cc18b00b203bc1de803f00020b141af800509aa132c038805f073637e2077c18b00b200041628345073e04646fc8561001616c46c580ef0796108c68e439f868a0004162835f00160e7c1d38c76873f062c1a285b100020b1408c803f0ca20e6e6c781b119f50d161a2818b007e0004162835f000a1354265805f07360e7c1e983cb1a1a06c466b43d39a5a06c466d439f86be135426583d287370d7c26a84cb1a3a010c0f6839f07fd0d16324818b00b200041af800b000a135426583450cd6017c1cd8df91b161584211c80f00750e6e26584d5000a0d7c000818b00be016400590cd073620347c086f500161c7c38e8d991d8a11b47078f9c873716142ad8d30868b000410ac2c500e10466390878c80b30004162835f0e4201646de85710232147c6e0411980b236f40008db906be1c8426a84cb0e3a0464324864d1b861654104c64703ef08541ff41198232062e1af80010e45046602c8dbd0ae200046dc82c50e421c7c0aa85950aa6046468983c10cce25ea08cc00500b23b1c6de40ef86be) (ReplayFast.packedGroup 6 0xcdc02c840101660ce41fe850700e6268c01f807323c2268a077c38101dd01ce02c85210315016602c807303d6268c21e866103f901ce19d898300e607ac4d180590a9614f400c8335004a146c28c8149015208e430e84c5213a082404b808f114d082619a82091a420ef4689433b83d6268c21a805880e7259403981eb028a268a08cced903563bb2039c07303d6268c08c833b094e25d219dc63700b101ce0f589a300e60cec08c84a711590cee0f589a30c421244253833b05f2103c6b0896b0f4e13d477b433b823225a2039c1eb00e6268a104c5211a2e346428d85192139071e0e38413083225a20fbce91077e3a6a0f5c4e100b200ec2c0417b8f521d1a02cc33b02f607ac4d181f708120cdc27082090a0a187c02c80b323ea239219dc17b03d607dc4d1850506760ce419b840907fe02cc270805909da10448fa88da89db47d446b4437886e13b483386f9200913b637b86fd202510de808906f0df6419220ac3cb0ea50efe1be8eac85a326a448f8601130509d61f98d3283ef07dc168805905a205ec13a89a30a2a141419c833707fe210484180b324ea2392168c0f703ed09d60fb817b09fa0cdc19c843701da0ffa0fbc07303ee1b644d141f7918e05ec32289351346138409f8e2f11c907ae0bd852103d6146c1df41eb89fa0ce419b83ff01da14b20bdc9a90a8a152c3238565066e0ce40bd84fb03ed05ee0bd85450a96191c2b285570c42268c4db841d0a2a210483f90ed11c905ee20a85450a96191c2b28621066e0ce419a817b03d6032444683ff07be13b427d80850146268c25584e114b2248c4ba82ff082e478c09641eb8c42152c2a286470aca10540bd8557119a228c27c84a9134609d444f87fd0956128c28f8f05116905ee2ab85450a7a0cdc19a81eb119a228c45f90ed09f2226c44f88370ffa221c4d184fb09ce124424e84a7116e22d42ef88ad0d7e111c16885b708ea05ec84e41eb866e0ce419a80c9111a0ffc1ef84ff09f6021405189a303d6138452c41eb9336248c6e882ff09c207aa252cb271ba110562a2854b0c8e159419b83390b1213ec1ff80c9094a129c20a858f118d10564b68969115a1054039458f8926103c20d897a894b151429e84a506f212a42ef44a58b1e12944b9458f8a7a151425385de8b13268c1e985818c4229644db457da38e47122b2c5210c4215944d14577a3c644b22b2c4e108121fbc4db456185fe1eb22adc4f109e6239a2abc3370672141c06983fe8a6713843f7433b867622ec209897a8677104419d4531855e0bd4842450f89c214ca1f6d1e305350f2e1e5813d092e13840a1850f11b20fb44aa450f895600ec1e5813d0a62050c2ab83cb027a2394277853109c2125c25184ab079604f40a1855b082e143c42090832326262c27084170a1e210c3d485611392250a2b0c39b053624fa2adc4e1007626344c2896d11b625ec277840b0a1e210442190830f52464c14d8945073624e22abc4e112da23544b4894f082214ce17c8ee28a6300ec1e5813d095614c44b98417135114c627083cb092e0cdc19c8505085e0ffc059853109de143c4209083026a2392298c8d9098713cc6b843cb8956125c01d851f079613844cc84ef0a1e210484188e52326130c463452d8a0a0cdc0108339004a43a41fe44c39082420c261922d11c9130e261870b0daa430c49344c386ca24d21e5c03b0956147c69983cb0a5a0fcc261452d9e221c2c8ea451f8a3e22ec20c896c8a3f107420b88ac8993289c2088a22898725cc249c337066a124c74e837d093f0e1474243cb8e2a48aa01dc3cb0e7a00ea249c337066a405407a90388077141401d448f904e211a01dd175066e008419c80250075121e1e483208847231c8f5891e8797108c17c83cb109a1dbc190842305f226bc1e5884d0ede3b744a68313057a24fc22fc0270c710f2e1e58514880f14b442140d5856e0c9201dc637080e00ec6d280d4877f047c1df403b887200ea211c5050c6e37dc4b243d389be260a1e5c40900770cdc19c850500750f16282864708010efe38e92bc873f0b0418e439d85361ec422f43998732324c73c439b84b649c21ccccf9070a0e2c7f443938ea2038214ec25305661b0c14e4367a04e0f0c77a434784b64a3a1a2c9830a9614f400c8335004a02bc30e891f012e44b47758ef90f520ef4863405f80be44b21a1c969012e243a19dc41d11610bae15d8324858b0ad418e42c38826144a13ac8a321da233212ec58f1e7508562798db6841326a420e88c683fb139c8f7418b89f63f5a08cc119066e0ce419d80730a46146428d837b1bbe378426c4119866a148c28c851b1b96372484e40f587163a4a077c38d1d05031e12d8305201101d60a881530ebd01ce29085230a32146c6f98df5213901c604783c480bf1ea48634059866e0ce428380c707fd00fe451841311ad00ee31b83fc801b013c0199200801701ec06c8812800b001453185b714c900162dd85bd15b9000e0018b41198a16ec643400380062cfc2db8b22800716e42de8c848003002c25580010016000c00286d309aa0bbc16d84cb098600341a3825c801b0004175800b85b600044288467000a14cc36940038002125424688508003001400184090002002c66c806501dd002e01d800116320034001800b007e36f46c580350ac20ef40288343102e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb6c13f80730b5605ac0e2803319fe09c4671418f80ca00342d58001038a003403280731651061e2788f8e80cb012c03284d509961c740a781650cd60ff20c2c52306561bc20b2c52305150196174889309020b8c2d382a71f6e21bc032871d1cbe0894114874a80f31fec153819a80e7000403c80731ae501e600081b5035e35ba039c1b503563602019cd030002338c67582e305d2339c15281a723f90036006804b0cfa0cac039400d800235dc6d1804b05c60ba467b81b3001a07146c5816500f200cc70182a50b0500ce6c580011aee00cc6d181b30e3e0b8c38e82e90b46357c151828d0dd61bd438281851bfd0596025800d1b1600040e28da31aee33dc0d982e305d2357c15191d0801b00640008d7719ee00cc6d181b30e421c7c38e81571abe013c0b2800d0eea1dcc85a90d51f02053c1eb8de51bfe061c42c85531ba615fc8814187800235dc2bc85731b7a3c8c6fc416599ee1c7403c81651b7a0e240c3416582ae21646d18d5f009e00046bb803303660b8c17485791bfe0f5c3e382ab00de05946f280dd1a6a347c1068bee80f31c740a78078830f053c6f2402f874243d401741658e3a053e34083dc829b00042ae85591af501e60c38de519ee0e0c6e9404b9a0e01e40b281931c0e012c0a680011a3635f2025c0011afa064c703807902ca341c0a7804b1a3637820a7c1931c4a381c6d880011afa341c6cc81890f9a43547af8d54809738940a7804b0b4e397a0a7c1931c0e01e40b28d07000235f468d8de1031e05946d880011afa341c0d98d99038a053a0c7c157031e064c703807902ca341c6d888590af235ac6e58291071630620c7c07902ca36c40008d7d05b60ba4710827f04e2063a0c9c079032634fc7124193803201e40258db1000235f468381b300661c8417484d103261c4c71083d70f7e22840c48d9902ae166c2e781a0832736c4211807902ca000416d82e9082a09fc0c7cbdb052235aa0b2cdb10dea05941e98e250df2105471041658dea36c4000871f05b61c741748e070dfa3e7471086eb0a6e0efa03cc43d00f2378444982e305d247ca03cc019087a055c390871f02ca381c2cd8553038201e20b2cdb1000235f468381b300660e142ae8d6b001a1dd486a826f02c9012e17182e900960a8c0258db1000235f468381b300661c8438f84cb05c601840c780650332065469e813b1bc21f0403c8e07070a1614573879714b901e66d880011afa341c0d982db05d215b42b789b91c423ebc1388af6809736c40008d7d1a0e06cc390871f0996134402580651bc235ac03c8e25090a0a442398b09182a064c7d783850f8215bc703407980ca378468380011afa1c7c38e85a50dd61c3437a8d1b1c0d012e0258e2500f205360de8de080f336646d880011afa341c0d9859300f21f4c0a640799b32164c0258e251b6200046be8d07036600cc40a80791c420f5c3df88a1029b46fc6b540798e3a1c242f4917107a611646e587cb1c0d012e6d880011afa341c0d980331b32012c03c87cd21aa0f5c71087d305560a3c6b5800d00de0bb46f0837302990bb68b88fae829b35ac6cc804b000235f4019814d05da132c17180631a7a04ec06e8df507de387410d81ff124a2a0c5d2810b016a1d8a21ec2e305d20a8a20ac0010e3e0b6c1748414884700046be871f04d209c47108713233d105613e919e87a71c7c38e929687972bcc57a82b715f90efe13e912084df00046be826f1aa90df629b86e886df0be4270836e868b18dc78c40a1883a3c1a04ec30d258d01ce38e87150e9500ee00c809d0141006600c803b11c90166277848a80330064039805913450cde40387fd1ba1071e160832480b3143c03989a300b20cdc20484e1038d00ee0a0803b136e268c270801906873914704433ba162374201dc14100750ce62708758866b1aec3ac401980322592168c4e123e23822105c41d0a2900ee4d1801900b200ec20a8f108413105c58b8fe2807f13f4399402986261ce200cc143118e04fc01f821f126a01cc4d18019079608244d480731346156c20e802911ce1384774402980e6268c05c81352106210420e8d78803300644d7402589e23f8a010c41d1dd1006601f802900420064012820b05a208c43fa42d1843e00fa105c03f043e1bd4104854b0a8a14f42a7813f003e24d4118832b0bc2082c16880b911c90b4619b8f391e623c9479785b70b72434c789420b9352082611c803e83fb13c416141c7968a47d20dbce3f035206dc7f0418ba55e210a0a4c4f123c904660dc81b51ccd02ae3f88b271e0900fe0a1803f081201cc4d1851510861ea4211403f8286016419a803f066e3844864403f80e6268c01f80ab0286071a055c03f0a8a14f419b8335029202ac08c903b204207f42f1824303160dfc74f41fd866a052408c9021066e40ec01f8e9f047a0dfc0c541198a9614f430e40ab807e152c29e80290042006401281fd0c3208fc121822d041602ac3fa8069092623b41a1811883fb052401f8337066a40ec810905106fa062c19b903b066a40841be853d0052008400c8025045608f43fa81771a1223b20c5c969121e006401280ab1dde22b20a4c91f13060b4403989a307a600ec4db84f10aed00fe0a4803f0656152c29e8619031507ae27891e883170b4482d414980e6268c19b8335074e19f41a2403f8286) (ReplayFast.packedGroup 6 0x8b4461896111fe246c0ac84f5133e430c39e89ab058213420acc9b3003e03c411689610a3e007c078822d12c2088c48d86a30ffe41fc0ab815909e21cac310815b113a086c06988e082b7007c078822d12c2088c48d86a30ffe41fc278872b0c424b2c46181fb061e084418a8949076e44bc4bf9257132903c600f81fb0a8e14fc0ab815501e2142c46189a5051e25841cb821d11fe10ec4d9874f02b60bcc18783151292084c4b785e3083d056e0ab815a85e7142c9088961214a0bcc211814a8877007c078828f0a1610ec0a54397872e258221dc0d30651108e0ab815909e20c8c3ff80d320fe183c10d43979236107475f86a28653055c0ac831725650a3e00f821f12360c6c07889a5118610742f588e109e647920adc5b302b63662078c01f01e20cac913852301e303c414741f183523a020adc1a91a0d03c60a38600803f03c418d801e81e307c4078815b0e9e0a3c461893113662694314841d0a65056e0f880f1050a05042ab40f181e20a1400fc01f0996258449889490462152c0bf88fe81e303c4265815b09da0c1449d81f1003e0ca43a9854501e22582194cdb312c2124c24685470aa2128c377415b829603c6265815702aa0ca4118858f01e223fa00fc423003e055c0ad9264803f05040ab815b0a4a15342a381f10c8e154429f801f09960a142ab8329217e10f20f8c4cb047207c44b041f382ae055471f8e711c86199c0ff8eb283e30e5c2658239050a052c276830503e607c424988c322323cb44bf43979366132c1cb823912c10e5e265823911860a144cf84f102960be488c84e106463c1c4bf87ff1002102420c861120fe1ea44b7872b25b6141c1d88621010a0ff421d8577072e1a0a265c8c31262132c2a8853f0a9a151c00f860506560c9c194860901722382304cd3b1a7a4292302c4cb0296180614289608997132c2f5c11f002e008c461896112360cac1938329214a029c0468d2689970c6c965824b0a3e17ac1d084cb1b4a232a265c51f09c24b2c18d824b0bd60e8483c84ca87430c8c40387fd074117ae28580170046029c4cf85eb0656092c39e867712c24b2c46189b30aee25fc26f84130f3515de7968577092517ae195824b0e9a009c69488e1060e13b22f4c6370f89131e7f89003070e3ff2109c4f902ae056415a8dcd225e476c3ff8995016641fc44e84ff06d61ca410984c72469176683f8f952221173e6b091eb16f91736781916d0e65172e2dd806d0721172607c80550ea9171e02a807b0eb903a607c80e8889b113476845c581f20a4408d45c3857a121a297c1b90a5d0d1608f83448b8313c475745bf837221ea07ac38701e916f632e8f9a8b6b182c8d845b3800235f21a2c42d068904962328124837b06640de411585ce045212ac1ef04a916c617a87ea83570c4c0d5426b859209aa2d6c0cf00cd063e189818e824710bc225917b024604841b9803b00560d3c7b645a7876210bc89a459f883210745924593861a1d048d44487890e14422c7c15902b61c7418682f0807300e43c08f688b1315a40284587909e43ba287c2f909e6143c19180db210d160e2708c5e8b030be40828aa08aef01f40ae457389c6041415e82ec8acb1ea442190fa8abb138483c455b85fa35822abc9291156256c469908112cd154e47488f9119e23dc47784110a1d153e142874e8a97055c181832b064e36646cb90a48a8b09a4251849392761514249853f0aa21adc4d582bd130e04147a4454585f2055c28f898712760a6c3d48801108637444ca8321055e1b6c4a4453d85f213cc77083228a3f267c142c4910509131617c9230850b265414284a9093a24ec249898708ab111c16d4285850a0c14262428592360a14853897e850b12a429e854d0a7e0a143a18617002e008c0a2851e850b13f42a3853f0aa2056c0aa849d0d5e0a14169873708aa1bba29ec4a90a8e1544374853d02ae0aa229ec9b30a8a222c3ff907f0a7a41244ca454593560adc4a4453d931e223c4a3452d8e86369228fc0a71b4113d627e919a88ab055c0ad815508aa4a42276c11f0e3a0c6485244d1864a20043d491ea8997369449044c582b6055413e4493935624ec34e8986887b153429f815902aa45fc30a81f8884b0abc192442382ae056c947441f80da38fa18ac8e1062a24c220ac2d30545100e00d801101510fbe27f836b19c10f76918920a87a70be483e43bf885e21c21dbc4df08263b8a1d9c6e30dba011a1d0c4e11c110e76279920a86b702340f191ea85db0be4393888a85b7138c082839c854b190431e8046805f0e24017428f81c222e2146c381083e43c47664051806a0e2402891f685171374288427189f209be841907f242e1cac0598621217d078628283b70c7a100a0eac6ef06b61ba200cc019076506f600c8608836b006435041ab803207820d0c0190b59066e00c863e83330064319419580321b420c9c0192489063e00c92b6819b00640664185803248ba0b5c01903a9059600c91c0829f006469b414d8032480a039c0190d9d019600c860c8097006488540478032154a015c019005500ce1c08425008d0036025800d0e160612006c18f001a0194025871d029e00cc6c3838d19cd00ce0c28711029a1bd4039871d0b0e059432485c110aa22840198dad22a635a2019c073229e356438e81650c92161c0a6800105d2)) (q (ReplayFast.packedGroup 6 0xcce0128331a0fe210444342958e2e420c83f82950fed0cbe20390fa859b08b40a540718aae26b42a8896305f2149416684ef00e215342ab8551087a0c6423b871d023e265c373894b1dba200440387a90ffa14541978981089626242a9853f041624f422f89a6865f14942088603225a269c462823b12390b36038854d0aae154421e831908ee1aec29284e106660cbc198918d0a220b344208963090e20cc23c854a8ab315648ea45578aae154408e89628aa7154c21e4557900e1ff42ab455987f634ca2abc5251ba2125c4cb4553827a231221ec43d11c5154621e813f11c510f62a988c5087a15422a9c52509c210f44b184f30a22210484191e9073a247410f8932887b1494270843c8aa3050c4b1454d8a9a26d22a7c57906a9153629284e106660cc438b84f12319152e86089968a8f02142fb83be8a8b10bc8bb453f86660ef2299c2f9210914be1d88f0a8a530c4c36f873a8a4b01c44d0451f84a60acc13b44ed869e055a269c36b076210a493f44d18ea6038223bc50508ed132e21492328927112c244800c88f30adc15e894b0f9e24f221ec333066213cc21e918c88ef1cdc39d86370ea510f616686b2878b032400b436786323d02196ced1089e053a0f8c74f01c101c60a3896300e2129c4b8407180e2050447141838dca4672038c0711302148c24e8491094e0cb427d83c5025e0d9c37a81f1030618ec06881ab06ee22442d1928d086d07c606b83b10856139c27d843d218a45840f88d4d0c2216f221ec0d7087610f48c580450026368433090be887b1bd429d85370ade15e4374843688770ec421584e7218617a49358013218a33948c5432d865a269a1e2c14511890cb61b385b70c921bd403885210a4610ec20d83c506ce1bd432485b70a42148c21d841b065a127421e432d865a0cbc0d59047203a1654416443d8762148c290851b094e0cb421e9161205a15ac2cc85de887b148c28d84a7001a46244288e0508fe224c0a28349038a229221dc32d065e4104813918920ad0d9e0a28366887303b400b43b389ee0eca211c04521210d9e0a08071095223744be88bd06ce086c4d8436780e225f4262836709ee12444c84367a41604d41b3892c883f00441ac4071894e05144628971081e01c21abc35706aa004462b43c5828a22ba1dec69d05b501c619683310c06139403843b7816642221d9c11108ee20e43de9192872f1b0c088847886cf02cc1aec645217d0ca6282927880e7096c93080731e1d0c560ae8a1885e7057452342a5a00a3ab40d68fe0851f0a3c816837f208d0a3e1c5838520390a1694c8c9e836b06d4137d0b10ab5086e27c821a843b10ac44b421b85f209bc44442138cb221d4876421180c622420ffc9bf252107f66118cc8837b156429741b789e213cc56841b589be07f20d5c4fb085614a20d4c41d23c9048e2f785f0802f005c09141a1802e0a920cec017076500ee00b803a8033005c00c419b802e134a0ccc0170379065600b8f1a8327005c0da418f802e06aa0c2c0170341059600b819a82b7005c0cc4159802e06520abc0170325055600b818e819b005c066414f802e0612074c01702c902be00b814e80e7005c0394065802e0192023c017008d00ae00b802a80af0c5c189819c807b00f4074405185ea1e6a01cc0271b49008e26f84111dd1007e17084cd0e71005e00f854d0a7e008c0ac81a901ee03cc07681b7047a08cc11380170c2e007c06b815702aa0f8401c80af12f22544488892b05ee0c8c3ff87e100a23f9402b8fc680a307242ff864d0406056c0ed8e6700a23eca0adced51c6e162477540af87c205540ad80af00ae0f041de8eea80af3cf47588ef92066015c01741f39dca3ffc1e0900a802f005c29f81f306b212841ae41f3803e06dc11380ed01e603dc011853f002e07cc0ff887109d20e548c541ff8046007c0db82330a9a14fc30b41f38a9a151c1e2861e80733bd40348f37204e416c03d856903b60d9c01c41f1a38a15f482b838b1d4906de0ac88fe8353056400f81a9046623fa0d4c1b702b2008c00f81a9044e0324194854f11d106a60db8023048e06dc00f81a90a7e15340118617085e03cc29f80171b4221c41f0875309d2462c2ee8730836f056400f823d11fd06a6195821d02b2008c00f81b7046606a20dbc1b712c20a1414741b78046007c285874f03e225fc26f81b705f207cc2088ee3214e23420f9d0a7122d06de0db895a83e3032419441b7921a158449441a991d20a142a9415982ae05541a4802302b206942a3853f0e2a17820d3c7ed1faa07c47d441598a7e008c0d2854702aa055c07885e309561782057c1570421008e01180f3003d008e01182f30436084c00f843902ae05540ac80f1077e199c61640238046007c11d8017015e06a4179821b02ae055476d8ed5034e3b920d4c01f047608bc0d48907012e24aa0d4c023003e08ec00b80af05e6086c109801f087208bc0ab815502b203c40f98667036e07fc0d481b31fa90bce33e81550436055c1a4428f8a9a151c29f855112ae244c853897683ff055c0aa8f1d1f3e056c0ff892a843b04f400f421b803e090447f421381da007a108cfe51fba3b6c0ed83c1122106de0ab81551fce3f240d48eb282b701a476a83c11f8d05660ab81550cee19cc078c1b71c7e3e7c0d88fc2803f007c07882230452) (ReplayFast.packedGroup 6 0xdfc81340e589c213fc2428db308a6053c02592ad0c3e16b4310911b0812436c3f785a10bbe07dc6484009892a125c00486bb023e003427f81a3076211f426c81910c36142c3a980a5027603941ea83cf05be01241f981691e22179c0fb859081cb1a142ce80e48323106420e8c8c81cb029482f8fff1eaa3a9482081bd04aa415c41680488013142c24b81a309fe04ec242845104921ad43a98db3097e02947b0849508da0d441e880b307e6002402481690bce16a421b81f702fa322c5da83d3192100262048515109a1dbc42388250f1e142c3a986b50afe076419e8851049a03943c881a500120fc42cd819107f618ba2cdcf5b209e3f341b48f830e350fee2bf83fb0b56166c1c78369103e208c3d087d503123d142e28f6a87f710dc1fd8585852230da1fdcf87070a3e4a1f8d011064a17721e8c0a509fe4ab489d82df1e5616541e881f70c5d0d4629b83b107c60f7c342814d10a216541b880f1038a167a09dcf610346125424b84ff06e611ec240861b06a2012c30d850b0ab21d4407d82dd04c204ec7db83f106e2106420e8c910c5e0b4461e4371a0be3ffc7ee90611eaa212c7524351892a12042ac83b1023e003423f847b06e23d8424b83510a761a4c87085df04c60fec1f882550c15068e24a850b0992052c24b812f000e1d4c02ec4950886125c2368f91208201747aa8ea501f2045c3d0881f06d2455c2bf858506fe415c4169026800f3d8409784950886125c0ec846d06e20dcc24085590ea23e4483080071eaa3a947ff8fdd009e17147db917d034633643ce82a70196069486a826100561c6c0b480688c6713fc1b392ad227621da2c8c4e10eb232421fdc0a505be0f546164351814a0dc42ba83fb05bd092625f8575014a0b7c933824906a1012e0a7804a85bf3d8416f8f4087f715d405283f107f60f841a8c5b506a2011a16fc2d305be07e40b4824c80b7048494e400780b6164414b80070f461f4c3c381a50499027e5fa810518fd012e025809f005518ae4288fab03f1184e502833f140d03667798ea301b23cd2305cfb7038a09322f8c0d91de1178e0df8f848bbb31c48938bea8b9310742098c4a8b5f0bd435945758c26182c023404b809600aa2a6c5f1054914fe89991a308a2121224fce9d01ea127c80a428f8a16110c26483b483ef0a3c0fb43b59d4a2c2c79b404b80960ed2292c4190c55126613082a2891f0ae4727409d9e0645b404e4463892a110a055ca4f0156283a1e9c629196200921b6c36d1d150f1e00e8376876f123c1e3434389c20d0a136c7db05ea07241368c30869747ac3d488430415046e08d82e78f42003a10dc84d0ede1a8a109c41d09c217aa098c5af0bfa196a08acf2901a903461e991108033045400c814718c1006600c8b8b022a04c466190a701a21a8a098ca4300322e2c17f811502622f141098ad50c8a446483c8c99095e0edc85f421382820452098c2ff02822b5483c84af07b9045600c8a43197a0454109822d171647ac3d39083178a0e740984213997a290c08a80190a7e04c609f8ad4822b32f400c8b8b1486157463040198aea051c00c40b98b6e084a00cc5751486318400c80b9022a2f140a08ad52232086c64c41159986050456a84f90c7d02e600c85750e86045405c8c99093a129c21d40b995aa318417c84f5178a1d0c52186030bc61ea41898801185612a418e82b7198100666308575148602e400c8cc305f2446419180d199321ffc0a0827115a900662ba82f91486446464c811515aa047440087a90a9a19141b290bf035602cc06885a321120ddc25792db010a006486285c90dde0d2c88e4115828215d205cc575148605042928c61148615d465f8bc505f213f438e814115aa02e44c99089023a446425787ff1002201464c90830f521e3c3b584e7076204c409592db01f20214043808b218a36842fb84a919820b9c20d8c81093232ac14d811517f10b9e072865b1cd600242db85dc822b0c140f7827d05060b9c23181148aeb15d411c86328c8f0bf409646338aea088c65e8a4318c22f143198ad509e618fe17c83dc85870e74841884109e6137c1614633997a138417c86330fba330a319c63319320be465e84e10aea184418c832310021ea409680851e5a117c655829b17f118ce88c8a428aeb15d410f8cbd1486138465f841d178a18cc2f58ad48c6704fc2baccbd1486318465f841d0ae918b6930815489db1c742848ed1089e0c64276461d8c261aba30cc31708bd183e2508ab68c1b0e7484188410c1313cc443460588324792039c305023e096c188925900e518068c191ea8be306e485b45ef82ce1c3c0e245eb89e61dc41ce421b89ea086c66145258a4a330a2f1c08f0172178c6c68639197d178e05c87890f161f8c3d482cb1ac1172627e84e70762486c0d5401989fa139c215864519ca16d400c407180e217222e3c0710b8d17760388e3a8b7b01c434c446980e211a2007c071001d163e03887648b1301c43aa457d80e2465a29ac0710a6915de038875a8ad3118476845578b6e1c022a9cda11f5643122a8c3130e8618e22a6c73f2185152e1a683e483ab48340ea450f816617a21b7c50f06dd14fe2798cbf03522e2a292cad5178a420465f41598a0a0562243c4172529056639b86cd02b111e683e8fe2889742843a3443d8536101e3d488430515))) (q (q (ReplayFast.packedGroup 6 0xc0c09f81bf03da09541a88cd901e106fe00382390a16118c003823901ca032c200836b051d03c60f681e901e2055c15084708277046475640e5800e08e424b823101ca0fcc24a85e7099204fc0df80cb027506765da85eb157105360478ee682773f7482b8fff035e1384002849505bd0396003813f047208c431084970276446c8b4814d03da100c8398007047208c406580f101c905360a68497000e08c411c813b027e079c31080cb06060394000911b22d20c9c14283111a09039602584e10e8a039428985eb10824b04578414d892e001c11882390276446c8b490e1027e079c310830303f217dc0a68007047208c406580f1009613843a280910cae144a09dc4ff000e079c11c823101960c347848737013a18f40ce813b03da0d8a09dc007061a08e411880cb092e0c0c09d8f270ad607e209dc0070472032c7848231013a0a1409d431182ae336414f831086a303c412a41e7800e032c11c81d304620d440f38007047208c40658363834e04ee09f804b02750d460ab8f0925710c8634e8ace8623055c2388f0f20e6446c3ca42e58a021a6a040ccd9037e018404042c7837e0b1a09dc4e102750b7e57385eb14b9001600285eb15da16dc57542db85ca074c15386e1008d0b461188006854b10a42ba923284c30984142c2a50a9a3a040d88fd484c3167c1308e2d01c902ae2ba80aa84ab012c12a42618b3e097627084c301c9095627080e50bd62bba0abcfb722963c0c8b6847082772bbc2f58a6681cb29a452b8ee914c5032e195800681232bac2f58a6280bb10742098bb8809710742098b30806b28745018a170a3e27da004c4e107d9001e246850b029600d40258497143a138400380e50012055c6d28a0323da2882025c50b0296039402584e1000e125c01a800902ae369402e8419092a024202ec00701ca369400484e1092e00d463a87ef0c42017492b404b8a16052c00380e50012055c01a84950a4a013c0068da5023e138428584eb18ea31043ac804b07d219fc0fb404b9f22409c7ff82910195001e0038035143d001e24b80090a16052c025850b029604bc07280350b92001a092c50b244d0396004807d0275033637f82910e05032e6048c07067e3012055c3052131016e02d80cc806b00d42858009091a052c24b804b945e140c182805d1e820b7429f827d06e605bc0254035891a00d424b850b0296032c00481250812145401c8157109a1dbc072825509e202aa092c0cb09c2049435d875914a6142c004825d0069049628584950012271c01a84970296032c2708125226e1a3428a884d0ede039412a875900fa3e447ff90270522184a12ec0390295095652880d514210496285825d0295013e1aa8579024900d62858463092e142c0a5812f0196002423684950992271c3a98ea51ffe3d547c89027009e00d407c81170f421ddc2df806f20ae06942f340cb891a142c065814a841712dc14540cb819604720abc30504b60c448b38e6302ad032e40087a909c24b6c04280cb00120954308842d07c212541054255900e1ff428a849504a9097601c80088417214492340cb8196125c12e82f909660be419180090ffe41fc105826100ba44ea105c20b1e2a333a130c20b184a32dc3f88cb284bb125c065800900ba0d9a065c2f90966145424a84c880bb032c0678305145e00ac0b780a5247e09f4923825f0c39001e003805c8347188472d40fb869e02941f040b198b60a6c5f6406b89021562028c3b1085a0ff2004c48d21ca125400484e1092e01440d188011086144425b84f114a64a0c072806b0bba0b6c4fb406b941e03545274051892e0024035861b085a142c058874d00a2177407d8c4080a3142c3a6861b04ba014415e90110d3a0b4465d405189c23344647841900a1097627082f90fba300a07dc41920bd02c6004806b085a18dc342848123a901ae285814b016213840048da500d6068c0c38a5280d7125400480b11b4a047c24b861b0a1613ac270846d001a03ec2ee8c751882149482f83e90eb240447ac8eb5209a3e5c148806b06c6451412e40fb801a00240588da5023e125c30d850b09d613fc12a85151082210c426907f0f521dbc142913b01f60fac26c847d04c219fc21b4261a232329a07dd05f1ffe3d541398c0118061be451440b18a16052c004850b092e1d3494184e1092a02c40d18a2b01f6200428a851101ca10c420584b721f20b6c4fc40b18a1613ac24b86f1023e1d341b380090c6e475424192830446086430d84ff08da11f426c83eb04c2177462085251ea63ff481e905d1fb23e34750858b00da02c2130c26108321454421884d0f521dbc142c2850536300406a8bdc850b32e406a8c2884c318bc17c832110021ea41304275882617aa130cc790ab62fca12ac50b08260a12124d08320fe06f690b926d21d900262468495092e002451581a31002210c28a841713fa292c3928a1a83471ea451f81918536280209dc50b092e1d4a07dc843109a1ea43b780e501f604e614d89f681f70a6c4ff80d513e9039650b8a3d01aa2822004c50b0296125c0d1850b092a003400487530c3604ec7b0811f076213fc07286bb08fa064426c80fb079e05a42c881f70b2e179c2ef853b0c661bac0e081390932053a0b4c2751e2103ee30f868520be3ffc7aa8ea52082053c2ce81bd01f6415c130882d0c5e) (ReplayFast.packedGroup 6 0x612019cbfd027a319c1208b43047644a4019822f005a0aec18f87ff1002420c83f87db199a2e3c5e48adb02be07240ee84bd037900ce6f3803317ce08bc5cf823b22562d4c120802d152a143c02b873d0cd6014c22882e50ffe2fdc84191a680af00b4019822f173e143c11d8b5304824a04029c1c917ce2bec3d58bd9212605fc8b7403384822d0c6f38c67005a10fc120823b00661354029867d045e00b421f8241015d014e9408033057608ec894824100a6057c02b848516c5014e016843f048208ec26a8fa880670aec11d9129045e17dc18f88010fb62e3c1e78bc8805b00cc016823d168500ce019802d046e2e3a016c02d01e100ce01681d90a720a4c078822b00662ff40ec82930a72057c1958fc680670694293852b010100b61208b4304760904016852b0cce19f433f822f034e0f6c77e402d8482090c0168b4318ce0aec5fe402d845e090411d8bfd1686014c0168681050a149c7d4402d805a08ec120822f04862ff45a1805300663efc0ba81730a4e14dc142874d0022125c255837707323222029c15f171d00ce120822f0692336432480d71f523e9472e806900663e8433b8d2500a603ac7648453051906b61218498805b00b419581b0810302040d681af037239ba0d6cfdf035a3a9a0d8c02d04863e8a016c0f3005902be1a48637053d00b601680f08103400473d81b11fa1015e1ef8a78805b015c11d8241005a19fc33e852b01022d0c5fe8f171f5207cc0af8b78810300b433e80570ba202bc7dd402d81ee08bc120823b0c92015c06b86370d061cf45a1829f17fa3c5c1a48fbf0f3205cc01682c703fa03b48c08080858f401c7fe84c7084e3fc214fccd9058e1002019c03300d1015e02b823b01e100ce7d280331f41015e29c824120d619dc339822f0cc20fdc5a1829f00ae0d2214fc01f0e6a41ac38e834925261fec14f801b060e17cc17844e583fa404226bc071238513567df9058882b0b5420a41e385fe078a25fd095211a43ba25bc2ff228112d615c8f6689330cac7d14485855e14c418e8b8910021ea414d886887bf057c53041df869e0f7a0eec1df0a8e0772241c7e1040605f40eb426d81f2040c2e341278f521d1c09384b504d911f6850829a823703fc08d4463885e187a12cc31b04b1113628280c908c50966226825917f506162178ce50309118e322854488a701a41e08fa681e3327c0788c6685d72f245a18bfd21de41ec17541d1818a00aa078c13d15b603c411081d081e303c4663845317910fee17c83fa81971884065445389f206fa0e9c1d30ac504de189813688a32fec1cf8afa889b3c5c15e8b4088670c4c78743f1871e014c1f4c577240d03c66338433199a331c22883e9044211347848c2f19920adc119926f01e23f521f4c45107d204f42268adb197a30bc2058cc887d30be43f98313249218841918801100a1ea43b583f119920fa41198b4288a31d4c226c49705f204f419187ff2106113456d8cbd232630ba226c39b05f20c8c40087a917022ff2219cc6703a3429c5c7408383a2020a218d20f05350fa62dc83e8875715dc3ba91fa839b0eac31285f9039a17b2205c2b70a6509661608afa82a705e4083415182a2054c3fb400f84b2003a1fdc2c110110fce2db8652815f3bfc05743eba0920faa173c0b32535045e173811687e3139496d43eb8972485c88880f9017a1b0408d43e98caa0f0485141158d8204521eac4f908f1017602e89e6855b0c4c39d928b05590f4e503808d16c10f465be91d914690f3e0af924e86e728f422a89fe86d7059c182831304b6047c92c817101d247542f18d3286c70c4c22f435b8d462a02135c26b18610d4689689d6864f1b243ac431190921afc60742df8d7e1d6216dc4170a290b4620b8c3a8317062c28a42a58c8e36bc08080fd0b8d032e06480ca8543104420989ec83c744b404b81e2851f102c20989d884c331f414d8bf284bb0dac83f84ff1cea4444267923484ab0ec4152424f8836172a10bc11f09d907e638f844c83db001400c41e985ee1ee20f3c2ff06b506fe17c8478833f44b45b9419d974e0e6c5d04179a176003a065c43324d102462db833f0721012e17e912a800f39940964005800e087c0038239000a0b44065804b01e212540bc404b8096032c00284e105a2125c0ce84950121012e0658007061a164c1688005009627420cec9cf138a03944e9417989c2294c5268a2b082e3ba44f840f18a023c242e640e58c52296204ec4171dd10206616846a80c329344e190ef14a50016002821f000d012e784809d050a3c9c0d34005892a012c00380cb09fe123427080e5027e08e424b82d10bce0c0c002801301e20184040821719b24a8488a819f081218ac94681f70339001627f848d09c204fc11c85e701e2336430f92ad08121884870911b20e6168400286af0022462c0fb81570472003409f85e706060c9c16d8fc502f2093c150819d886e0672078c4e10bce0982072c49701960b440038239027e13fc18687390c4213840028f09013a02462f38284800b167c16f8091000a196476085148097001c11c84970462012c24a85e68097001c09f80f101660394065906d047208c4285804b09fe0a1423180808097012c12e40f1800e039411c8231092e03c42f3836b074a1002078c00704720394285862709aa135c065906d0462)) (q (ReplayFast.packedGroup 6 0x2e60138143017204dc0bd802715d2042427084ff09e638bc28888410492294a05cc027028605ec05c8137021313847178a34817304dc013817b0212123424b80b909c208dc0db800509e647d428881e501ca02cc05d80bd1086211c3fe8a51119227941f787a90ed60bfc51687470256046c20b85b7012603fc0d081cb0cb6163c0c34109826e164c3e7848d09c2042451f81b71969042608482379c5e2932084c00509e606dc50788c113c6293c1458843108e1ff48fa81e50f521dac0d080b3017602f4084874707de024c515858f082e16dc0e5865b030f17ec2ff85348173061c11b8a3b148228f45128629082e02e211bc4f32416420c42085150832107463d418789e60fbc26980b30c4204d484187bb1082227c28a90ed1482107465b417b804e00e40a1817b09c200144e18a7f23d62ba43d4818715c505ee002809795be270c1a58a7e81231c7421c4027807202446308027012e2b52013c091004e00e4560853d188d025e17c84df0d650246048853d091a009c0488031048a313c04b823b03d9025e279823716e2210c04b817a812300e4018802701222b1c88c90a7138608ec53f409180722ac2013c0910a7a009c63041bd839241a2013c0910a7a0244018848d004e13fc279885f0a222104841907f037a31d2013c0270bd218dc059801f0926217c8fa423785163162048c0310072024210ccad70915024655890e50122122c2788ae2812303b42f44031806200e40488ad48063125c01841b7883a17aa0d0c69708921af412b8688806306dc01880918a7a3182018c1b7034214f40188c6c809f124c17784388063142c3a9813709e6035c27081e523ea14440728055016602ec423876b006212542468c7100aa13cc620804f021230443e78c74809f31642db821909c21444423882510861ea4285875312be313c1978129067e02445b883e9009e06942f3902c8063035c21783ef0b4e188462084170cb23d542db85bb1d4a03e4018895d075504a604a81030251086620882d083e716dc20b865a836f00e456a803915622b7c17c8323100e1ff428a8417092a2aea0cecad1036e06fa0c9ca7d214e2b1209bcba100a700e4029819d026e13845e88a8b028607b489787590d76218c5d3405d8542017209bca8b169e050c71389f080a706840298bb309c200e4545892f060a035c0c9819d17a207cc93986ab1f8a059c5d38aef056a222c09b87fe83e72f0c27084f3125e035c28881e789c213cc42081e71085067627080391516064c24b8bc503ca04440ce40538326128c01c8a8b03422f0c27080d7176624bc27980530ffe20040f3d0830f522c0428b813504da4b6a0ead1a30865064e01c8193151607540a18bcf15d22f444f884f309c247a416f81ed169d07560a18a8b17962f3c279830113e2107428a8841108e2114841907f0ed61da48f48b4f03da41248c98bd1174e40c45e58bcf06022bbc2dc8e6b0bee096c21986bb0dfe1a5413f81d302e203a209bc4f321063ee428b81350ef20bb4084813682a700dc0a9411b85fe1d1c044812b006e046a0d0c03921c9064e01c8a8b0a7a2eca09bc0370b8d014e5d986a3169d00e601c8053027e2eca040c4ef23d22d5201cc03900a604fc5f5407da3d22d42039d1e916b100e609e813f026e0c14029807300fa142c01c80810326128c18c84770ea648247888d110341064e1828192810301f4040850b0dea0c1418c811f0ea611dc788864124f60752040cc7101020e6c10c85ef049904de09f824b007300e4039407d800a04fc09b4073827a014c039813f00f907763618a1080fb01f451084e1143a1d648f686bb226e280a03ecc7500fa00140f683390d7644dc188407d89c201f419a913680fb13c403e84f109c247a48f68b6e80fb47a45ae4073827e014c03e8c7503ba001400c807309e2079c1998a1a83cf138401083271819077650f84f109c200840d1d1e916d901f60298c7500a601f4002801900e613841938c1080fb014c50f807d092e00640d184f109c20cc43ac888f0d7644dc5ae41a389e247ac0d181c923ca176c0f341b1829e39b20d7c6bf0d9228320d6c41323c9014e09e805282b70adc5ea40658c6a0ec40fc815b00ca0d34790419386d646120c2cc9b0d863082057c6bf1625014e0578a0100a602bc270907916b102be02980ae82b347ac5cb40af85f20c8c40087a906360d0c05781378072092a078c33b23d503ae24b8018815f2e6c8f58a5281030c6402bd22302b1014e02c81ec809b0cdc191402d835a00b4633403384a605fc8c98111053100b65fe8033009a04f415d8b43044e2f2415e8cc9055e30bc66382f515b600b41ea8ccc805b089c5e48233171e00b436a82f50d46200428287a9024e04dc14d80850c8218f4657819309d2014a026c13d0066331c17a802d15b60c7c3ff8801100a420c3d4876b00ae08841198b4305d633344338505009a0a6c657404d876210bc05184e90a5e42ac64485f70b76013421c865509b232f43108dbf2301015e5c782f515b60c7c40087a9006600b414d8caf00ae2f241138b4302be02043a78ccd0b660f1465e880909463322040c03315b600b402b844d1791015e17a831f10021ea414d8caf09d22e3c6638587024e33344338085085e0ec41df913919ca14bc28291170c2e0ff421c91770a8203141bb40539f7a) (ReplayFast.packedGroup 6 0x2ec061812908b204c43518a130e8e257c0a9413184d23994095812d1232054a061c4e1028609a4000802709de1444422876910861ea40298e2f060204a423680c31f8a218c1a386950d76169440e89e3149e1bfc574912d0e8e29341e880850b6e14bc515412984d20004013803902523744426876f14fe1a8c0988ab0825304a4134800100a6072409984e1004e142c6e881e51082213408887e10ede1a8c0a18c11036631d418981d708be05f43a9913f249106ce6e8884d0ede1a8c420907f02774124638412984d200040298133004e11b4098813b04b604a41b184e10a7a06ca094c46d09c2079409d810b23ea02f405d84ef041a0c4c15386bb02522e5a098c1430265003e38b87590d8a003a094c4ef09163744423876b10861ea44208833016613bc4858b6d16d2111c282847506be04a42318b66825320cc277844708ea13842088129039a15dc2c7881b0262072c29a91030d2e0cfc157420d89c2122c0d9413384d2000401384ef007204cc0e381a784d2000401c8a7e826709a4000802700a604cc12d81a7041a3744426876f0d46287c1808e28841b180491641a789c238bc4f1413389c2030e30681e50222283a000c0c3094600047b08ae10186069c246822709c208340008f6115aa04cc533420d80023d840d381431561069e10780011ec2006427781a7038f47a44e141a780023d8453f40018186128c000413b841a2e2a005cc6118e203146084001818609a412f8001001611640fd813a8267071c1e48076801713842798511109a1dbc4458b9705822b92000c4f309c2144400081430266096c18788410cca002c0d3413389c200040a180c3041e0894279851110861ea4420908309e6116413482ff025a04ac0498089026a04cc02a80f9020e1e4c2c489410222254a12fc2270001079e0f3825798c20444608422596de2d740628b6a83cf13cc1fc40018186128c000822903cd083e24680c2841b2e5c0628b6483cf182400090df03cd069e0d38c7483cf210484184f3018606b48c9811a83bf0bdc0508a3e8373125c53b41b396de2dcc16f8b6a82d7429c561405f8822017a09dc36f09c213cc3518b010ffe200484187a90a2e04d43a3805501f2024c044810701821e0c3c940c39ec204ec53f813b018613844f18b8502862dc40b58b9b123207ec0f38e0882d704ec270816b09e61444420908307362d948c98497171505ae09d80c302d6278a09dc13b01863d844e181431562429c5638343089a2b8a007c4f30a22210c42081e523ea01d43fb8055001d04ee27084f30a22210c3d480c303f61d1c5098093036628fc46080ff027506ce2798511109a1dbc0a181b30d4631620d9c4f30a22210c3d48a1301fe050c3a3809305fe210484181fb03661acc63a895f02c906ce279851110861ea4896884d0ede1a8c0a1844d189d069e0a181a682d7050c00540c39ec2142c06b82cd037206cc27984e10a22210406b836f018605ac00c81df04b60834187866516e5083612d830b03ef19945cd41df89e60834288416b81ae125c0b540c383660dbc0dc84f309c21444420908301ae05ac28580c30032464c354924116b906e671381b28187164c06141b381ae3d84092822d012d05ae0b581a7844a00020b5c16b09e60dbc08c416b9ec21ebc278800b15c5059625c85c7242d04ee0f285c723e9046e2468018823347a45b840c582220e5c25881e481870c5c285845f1bc5010e021813b1d01010e02187b71f51010e0d981191f85002e30c80c2800300041638f610a1605ac3a4800b091a12840b0801915ae179c0b28285216607dc27081df0a21002e2858f6121ae0b1c0b5874900020b4400584950bce0a1406290b3041e097c238400b9ec20b1c000816b05a21384285874900321bb42568ad70a22210442190830f52002c96685e1074a0e8c95a8541251a095c0d3861706e2010c1f081b9048a130408d919307a506e6270841307a1002e1bc86ed00320b44285874903f60a1406290b3041e09b42008429015a002c0dc827485a31d143b389d082d7430c2858f612321059627784e10a2221048418a6723262c3a000cf610a16096c18790d7237a447c7e2918524c2468c34585a5000212340b5814b103a13340b2832b1e010b1e116812483bf077c420908314562d7c046919314e1097e8d1825f1cd10586233816082b3056452742bb81a634ca0efc8430f5208340ef419f833e3142157c4dd1ba2111c22e42a186a2285214fc08f07a506b650781ad23ca2d9214cc41d082e28aa146c3b109950a2e35f8b1080b713fc1d8805a84ff181c421400b9d023cbc7fc800b1dc909d675b8e9b08e63962136d067208e11cc7c9400b8016403a12bc285234a069a129c2ff09c204aa124cf9108e64102122c7a909c2077a106c8430f52210483f84e123b22d944478b9a83bf1d1c4f140c5841a0a12061c50b1ba900ee27483b1018a030c01d81df005508de38e8505080906b661a841d141d05ee57182df15c10426620841718d9009e01380b90286006205cc027017204240a18039026e05ec00284df04ea278c26f827509e612348968407147d061e8f3912c82f7050c0028ae915c613c453f81ad1385042609b80b909be042413a84f3004e050c002811b108643ec526411b8f5244b44f14109804e02e409b80390286001453f856115bd)))) (q (q (q (ReplayFast.packedGroup 6 0x2a947df841700d2057c1138a5a802f003c00b853d009201f40b58a7a80fb0004024807d05ea041c53984110acd041e02490a70d46201c3fe8dd1016312345604017801e041c0078049002e122c277848d15a5005e0078049022e0bd425980490686374428a841701621c7400b860e822f000454d410789c211642798511109a1dbc42187a903ca47d435185af00aa0004484907525b600dc07c810700f605e2058c04909422af2025cb01020a2b2c0ce8a86801f0124000800f09c202c402584f30a22210c3d4811680972a34554804b034e1ea45578843092e37445554117822e2da414d8b50822f44b41298c45020a2f82069ca6f154e017c55640b18a7a003c02480cf0162374456780490536069c3d488010d4606e40c940cf800201f653690a71521003e00784e100922ac4279851110861ea4067800117d5003e29e800f00fa17a402480b11ba2145406981a708fa06e453e40d395962b2420b8495156902c6421884d0f521dbc14d86a314e901f629e8049000229b403e85e9152d01f610d8dd105b62a4c24a8a8e801f0124000807d09c2474c288884110861ea4058800f019f0a6c62c400fa0fe420c27080d700022a345f18b51126e43b490b84b904a61d1c17f862101f2040c2e385a703922f9414a800e80fb01f429e807f8092138403f8e09108602063d4829b159d01fe568829b0f5220041ad407d8092138417c86b300020d0c54e404b85362aa2024c13f000201f409e8081026634cc0698039019e0c1c08b80ad0c6e0c64194927d0a12047c250848d0032012c2048049029e20c40dd844f04ca4824377912106b2168c3cf846a809318dc194871d002a01fc96e86e50dbe1e7c1fe9071008e133c1a9846b0af60122025c4ef09c20004025850d10861ea42e78118826704f47b0824a823313bc2708513109a1dbc42187a9035a0a8208bc13f00fa020409e84e91ec212841a2824a815f09cc37f407fa592099c03f408180fa020409e811a810301f404080af022e0464209841909422dd208cc13d13b60a3c250807c822f13bc8f4813f022e13840408119225a1ea44218076823304f403e800113f2128c0a9411789c202bc0408117082641e48564117827a020451b813f214e2882057c13f02320204277813d0002068c08b80af035204cc0da8e8916f506a64f08e8913ad02be27080af16ad068e270800113ca2dfc5ad826f0a25046609f84ef0231054e50a8e89146504668f284e1010204f428988430f520a8489687e7146d020603e808102a6046420c818189422dda08cc13f09c213bc0408513109a1dbc420907f02a6000408b818105fa068c0d48e89023106a63cd8b6e83472dcc3928b9883032d6c2e08b5682a703c4040c081027e054c08b8181027a13840ef8e89149d060692d803882a704fc0d9413380022d9c0da8b50810313bc000813f022e071c0a98133010206040d141339ec204ca0a9c4e11ec200e40a98c6f20f22e520a9c4e1083a06a4289815316e5071e270813d0366077c0e382df1495077e16f8a1c838f138427782f908f20b7c7b089ee836713bc09e848b144106062ae8e89172104ce27081a900422d34090c41d0b05045e251807c81430acc361855680fb048403e813f18b101f67b0812100fa04f40508133022e15745c2411786ce02cc2368039025e13844ee88b3147a27a415e86a303921de458087ff0126022407e87e1040a080431091d505ca1aec50485b10302045a099cf61027a006427780390263054c44340a1892e3d8401c82f5024201f409e801909de04c44ee84e1014249f45c141318aba13bc270927d03be28ea090c131027e048409981a7092e31c20d3c29b0f52210c0d341ad8d461c944f041a784160ef20a9c2f5096504e615e91f0826304c409e8001003213bc6e888430f520a6c0394131827a00045218dd110861ea4098813f027104c609e8a431ba221343b788430f52000414d86a313a901f603e84e1027e3d8401c82fd02a604c427883a123d22da2098c13118b5054e09f807d027a29041a18a16826341e45c3407d827a048409884f1087a01f409841339ec200e203ec4f1027e000403e89f6826304fc63a41219ec2160401c40c38076014e090844f046d00062708000800f210c42687a90ede1a8c34740018186014c00382690002009c01c84ef0a2221343b786a31561030e0a182690002009c2778053000e00e40e34053834e001e2708053000e04c413480010186009c277846d0a2221341cd876f0d46079a029c269000e030c0a18001004e13bc0f2811107362ba40d64007826209a40008053004e04cc0a9828909de1444426876f0d46210c3d481c91cca001c0498c75001f079408591f50176003a0a9c133026209a4000802709de07942888111109a1dbc3518c1082670004099830904b609a4029802709de38bc28888410cca050c529413384d2000402980271c5e07940888143141d04c60618131073604c409982690002009c27787b316e104ce1348001004e3744184825b03ee2102098c2690002009c0f2811116c9030e0988269000200e406184e1004e01dc426876f0d462ac40a18269000200e40618027026213bc0e3413184d2000401c8a7f018713840614129876212840eb850511260ffa061c2690002009c2778511109a1dbc42187a900a6079408591f5017a) (ReplayFast.packedGroup 6 0x35c0d386471b5e316401b80fd18da04245d9895f23ea079403d80bd00e2163c246877d0192318204ec09d0a2a105c56f409d813a2ac2067c48d18b9032604c81cd01a5027e55882f9073e08cc533409d82722a6a013c0010442050c04e84e1004e310c17c83231602201c3fe80770106320c246809e804f027407584f1004e2ed461f81bf191502760648143013a04f463a84e105f21acc571409d81d61384083813d019e2ec404e8c6a819f13c417c853d019d041e27884e1020e04dc072848b18d9041e27084f10a2221343b7872518da08245d940cf95ba2abc23c8a88804f13c407584e101ae04f42888841108641fc3d4802703ca47d48248083019e04dc29e80f181ca2fa2067d07f21061c5c27082fd0c8e36bc0a8807b006e03f4067402789e21444426876f108241fc07887250b82009c08340f1955a039454240eb84760002067c3eb0b8d03261108000817301fc0e840b184b618b2057c0d7053d01962168064813711b418840078a0e001a04bc46d0171024609b8b9e80e70764039408384d2009a03fc09b010500963a1843a800f047c1964001800200940398180800301fc012811b0122001c0398dd1108241fc000809715d22e4a000cdd11082420c00080730092024453f88450ed2210c3d4807f09c202c45cb85b713c62d649168daf169e0d9435d80af0e01030e1a6818e816301cc0488dd1108241fc04bcb9720922e6a039c025094201cc03f809709e647a451540978122025c03984f30c0a138403f8025000e293c0588ae914a502c616f811a812f01cc279860505fe138403f80250002024452688c11402293c19782990b6e28d4289805f09d2210c423810101fa0914412876b010a022404b81a50161025e03984f30c0a01fc0488a4f0002280452680250bce274404b915c816302c419e9287203d02c61f88390812f142c7df906b02e61ae40ba8799002214dc0cb848d06ee1324221849e80e700942508073000e2ba403f8049012e26f40f58abc812f012403f89c30832270c0a48ae28123128c012407380fe012404b402580e62e140128073012200045ac409185fa0322012c02500e701240398acf1c4e01fc51f807380fe030c04880b101d6033c0398007009203c40d381590f4e2ba412e8cd081e3069c57040738092000454d84f300e503ae03f80b101e2000400b8a0081230244713800100fe02440758a00812301fc024800101222a6a078c0f1003103ae17d80c88187012406780c31c4e2aea061c0cf09ba030a067c0b100fe012400082ff019e032450040cf802e26ea064c4dd020a017a061c419031502c603f80eb00fe00042778dd110861ea48f4819081230bec26e810500be025a040cdd11d72210a03fc143000d017e279827f0a21014e20883b721f5012e27785c2807731640d38c70801f316c0d38c72800f01240078007156202cc8f040078092142c0a582f9001e02cc9288049000e29fa012c04914fd001e0128049019e012c2708049214e001c0c981a700ee02c455f4025801e0124012805314fe10fc024805f007613a4061405f8092045a029c049022e017c03f404b894600ee040925e804b0be40078049000203240258a7b14da29ac1918b010ffe0414217907f14ea0094274803b00a62a02025c0c905f202cc024804b02320c8c40088070f521ff414d8acf0122374456a411989c201240008a97026e072435187ff100e1f843fe8077040a2a4c31084d305b62a3a025c4e10092000435187ff100e41fc3fe81070096123456b8510820f2a5c54e8025026d01f62b2855a801f0124285800f0295005e0d38a4e801f005c03e800f020e17a45b884f309c23e3c3d4912d189d041e03e80491561024e62682df020d003e024807d23a6003c049848d09c21444420907f18c204ec63a40938946003a03ec53d009211140248ac7002e17a4024800f00bf123410c4017802e01f4279809300be2db462584e1030d017e049805e81a73c7c2db83c3071e11cc1b085bd0dfd024e1dd80d300fa005c06b8119012631b208cc4f309c2144442187a90002242c5a88b4d0c8e36bc01b91f503ca02ec26b409380fa13cc270851110861ea400784e90e8e0214049842f077e33940f086168127035c03e8093001e13cc270851110861ea43a380850942211c3b584e9002e0efc2fb84a30231024e27984e10a22039404940d389c201f427980170a22210c3d480d302662db48968c4a8267034c02fc01716e2017c6274107891a311a069c44d09c201f4279851110861ea4420908303f6005c06b8001020e067c25c92170126242c1528b508127210484184b910861ea427082ff04a61d1c04980d2820f035c007801700fa07ec08384e109e6144442187a91082420c0008be912b231bc3238daf020203f40b2410789c213cc28888430f5221040fd80d7000204cc0838b50826713a4423876b10861ea4420908309c207ec06b82ff04a61d1c01b80850a5e0efc2fb84a3023212e4069c0f901a5046663981f31885041e17e86471b5e040407e8b7301a7420c38b815102c901f6024801709c22ab4537800f01a613a403e8a8501ca2acc282842f012245dc55586211ba2210c42387a90ed61d1c042852f077e128c55285f7155e105c1f9407d889a01245378001151a2ab427484e123a6144442187a90e8e0214217852f2272)) (q (ReplayFast.packedGroup 6 0x3164032923300450086270802118d9012e00484f1000a00e40988009000a00e40da8c4e806f10b43088065051a008e07d8e6d000f00340034017801e002400280390096287a004c00500720004007800905ea01340f640098016002463a400b827e001600780050002142c11c814a800b001456f8023001600142708016804700240028ae2802f00845454005802e2f2c02b800b0046005c00283bb09c2107438b813709e6144c58984c30fde210442180b7016a188c84184b908de12ec1d787a905fa36bc03a84688047005c0048bd0802f1834005c9f100ae00242528060800b002c0028017177a06d409b4017826e13cc0048bbf00fa2f32002c005073a420c42082c3002e42046e88c96802f0b0c00482131949002e0028a4309e6002400589f3115227b44f3805d0e2e43ec26f84c316261fbc42086c50d8e188c84184b9021e042c237918d075a03043c285770afa17f41a0809500a5002e0048a53149a008c51a400980123d8403b4009801e002401c8072801301dc005927d006e138400b8009000207b427782f51e1900de00b8001001600240f684ef18da287c20e84a3006d01de0078073802e4392002c0050001002e00080170012001400c800b00770bd4026400b802e01cc5d98f61002e00240028ab1001601cc5d9801909c201dc42187a9143e142c17e812d0076156c0428c4f10164902039c01709c200240028019002e002450f8e2f156201dc42187a90a160bf4096803b0ab6021462784a109d20d1410b875302d244e200bc01700bf087c000405783da0002018c3b103f210a41b68254802f04fc0078001000a00642778ae9002e04dc4f88bcb1516107427080730a262f0c4208843108e420c3d4876b2326156c3238ba7177a02143eb8bcf09422edc1d885050b6e13a4243865b0c4217dc2da852901860f9200bc0010106005c270805f036e2a6c02b800f000a00642778083083a138428988430f5221043f4805f036e2a6c282830315c200c4043812d05960b2404c825b090644cc3108528810f13840db8acf088e13bc20e8513108e1dac57081cb108a1da442088330ffa237c0458087011e2a8c36181a121364304089810d0b1e208c88184870b6e189432d80cd0abe14d2047c25b03a900c60078005003213bc041841d09c2144c423876b104a1e3c42187a910821fa402f81b71536025c1648093158e023c07180b301320c0c18680308127003c00280190106107427081b700be2a6c277851310861ea442388250ed6025c164878f10821fa4181830d0126021407180b30062026655186c3091e08c4533403184b600c204bcd61025a2b1c0428093876213a42978abb0b6e196c2fb83e5248e0cf40b3824f14cd017e20e8505001e001400c84ef061a13840db85131086211c42287a90ed61da42ad864705362b1c0428acf076213a429784a315762b8424380a10b6e1884551865b0e7616d429485f70dca152c02340178002003c04189c309c2005c500805f149e015e3a0805680bf003c00080171402001400c8303061a031450791f504b602cc018c2a70546096c282827d24c2059c0748cd90246074a00bc505001e001400c8017113208c42518a0f0d4e00c200bc2fd001e2304002801903b2005c5278a3f00ee21044218847108a47d40f2805f0f5220943b58769017602f408581010c8e11a42c4877d013210440e680d3094228aa041c00f15d22b7c3068a4c80af0c3402b407b83ba294201bc4e1006d00c64f48a090062272a039c4ef07d900de1f68c5880670b541dc4031856200ca013c09b18e61b0c609400f828600260008221001e12ac000800f0476009c01b803100e608ec27984e118b2042463a800917d6085424b839b04ad01ce2708bb301ca31b202cd08320fe176409a90ed11260b9a01bc53d006304f4558813d000208840078027092e0be419188070ffa00dc6e88030806f09a456785811535009e251800f800208840a1800f18e214f40a1800f027a2abc01380590105009e0078027027a2abc01b8b01020a1284566404b89e204c2007c143009601cc279800f09c20004285807b060a025c0f2823b0466122c3a98257163a055412d81711372010a03dc073009613cc2458bea80e7050c013804b027a138403d8a8d010601dc426876f00e501ee09e805901061254549404b8286069c13480010a1608ec119875300f6186c0258b15224e0afc808404b834e0bf401384e100961254655407b8942009a007c143001d00c60418a92801f03ac2708031001e04dc03d80830a7a03c45f6407b89c201dc426876f023a0272007c031013e01ec049800f091a318a049c0eb0062027c03d81a7004e000405880c90046024c051852f0075024e2708093188903260678c5481632eb42448baa813f009c270809f05be1284007409f85fa1384025409d89c20b7c63a403189c200c409e8a9b02f6020a018c1a7027a00c42468ace806313840188ab305be2aaa018c2fd09c2012c56a40278062009c0a1853d188101ee17e84f309c2170a018c027027a2aea013c0010442050c0138c710a7a009c0184037827a2a62018c13d15c1009e01380010a1603ac01b8269060a00c46e8884d0ede1d4c03980c50a7a02c46084073800204f404f403781d604f404e853d17d613842798511108a1da4423876b104a210c3d4884100e6) (ReplayFast.packedGroup 6 0x29402d807b05ee191485f9079016612bc84440ab98f24464515407b9ec22aea02dcb7701d62aec04580a501c6035c02d8019023a1ffc40090830f52469c30180b306ba31e202dc11d011603bc00688010f52180c27e807b039e31e4273864506ca42fc36e80ab00b503be08e88010f52123413040a5814a3242071ca2b04422dda052c08b01ca03bc64780a5213e0c8c3ff907f2092038a077c0e5145602945bb8f4b0116423c24d8c7c814b03bc64680f5014a2aec27c82f901e1029607c811f01de3234006808b09ce184417c83230ffe200483f87a91ada00ec04280a525b612bc271872b18fa188422781b081e30f741118bb681df03bc0728f6105f20c8c3ff907f01e103be55d82f906461ffc07780f981ea446463c40f581ca28aa002d049000903c65db9285000903be138808a81d7050404540e5828a022a00fd0c30856139c27e800d0c6e009491e9139003e15a2071c49100310356324807e80cb035460085dd00ca32e206ac147026102ee17e82f9016d01fe03f80d7021a035405d80c7806e017a05dc0bb00e6042c07d851f01a6031c047811f084a20043d486030212038c74484930199038e08580730a3e034c21288010f52180c08484a109d20d1404140c78176042c06380fa81ab01fc05d810b01f6035c09f808f006e017c063c51f053a034c24680cc817702ec09f802300be03ec03980c3884a20043d4829b016102ee04780fb0046017c24b80cd0d4e02c205cc13f011d02c625180d280ff02c404b810d045e01cc07d813d011e02e404181150216090404e82b500fe125c06640b980ea03ec05c8241013902e617c82c50ffe20043f087a90056028489681bd0a1e0422058c143012d028e17a808d024d01e603c81d6812b012c5a440918a760df201dc4e7076200ea033c13d011d0016002801880af3fac7f9837f1ced001609e8491006e12342488497027a04fc02b8095000a019c07885730175019e24b8491027e019c024406b81220a6c072406780ae01ac699813f092e04f42488001091a3d84097846d00ce4a0c31b81310c3636248068ff71ee23d247e983e70b1a0da407c914680af04fc24b813d09220004246874d00ad025604a813d020d025601180b71ec2025428180d7092e030c000848d01d6147c14d827701fa1e9c16782510dce1f84156407d80fa127c07a80ee813712041ca921481331b0c145408188fe150a03ec49f00fa0e241bd8e9480fb3a1c1c1901680a70514015404d828a293201cc075045a002403a822b012d0086273916080130cac0704001806e000402f82bd0215001617c809901c6008c71e80b480030024002800102963c4408d8038800b00043968637000900260048001062611da004c1230042048c0048053024500060008123009a014e0118098809b01cc000812300130adc0118116800301cc03e8081009a04b4000822900a60024026812d00e608d4000408181020af4058405381260af4048400980e601f4026814b0e2e014c19187ff10021f8404d82bd013e0234004409b8172030203ec02300e60264160809b00fa052c0c6811301aa031c05140d58e2e1a8c3ff88010fc202e694f81e880ff0be4842808e80cf0c64194402b80c204f40a1813900560e6c24b8077011e1314066919301f500ae06a814902760884030830500fe0334517823304fa055c0b780b900ce00aa06ac13b026e04e4110814304a20b7423b86bb021601d407d80d5056e1ffc3f48e4f046602720a4c13b027a04dc047810b081603ea09dc13900c20c140a1825b24c20c4c23b86e50dbe05540cc8752827304dc09e82f9011e020c27c823b021a11e41108074826f050c03b41359c7a034a000c00104b104ce00081f0826300040fe412d80020e4a001c0010005038600080e0824b0004149412380022c1a090c00124dd046e0008828823300044ce41178002282a089c00113d5043e0008420821b0004663410b80023322084c001193d041e0008a188203000464e40fd8002302a07dc001185d03c60008a3881d7000462940e580022f02071c0011959034e0008cae819f000464a40cd800232f2064c00115b103160008c488187000463240c180022d4a05dc00113f502de0008be6816b00045fd40b180022ffa051c00113bd02860008b8e813f00045c6409d80022d0a04dc001139902660008a44812f0004523409580022eba049c001178d023e0008ada81170004644408780023282041c001199902060008cca80fb0004524407b8dc6190a03bc001028a319a023c71f0e42011a03ac001179101ce0008c6680cb0bd471e4061828a00b6000802c80bf00045fe405d86422a6a02bc0010c361392029c0011951013600089fb14320af4522404b96721a7457f40498002134201dc4fb09b100e63a98004806f0004179402380020572010c0010629005e0d7807a801f33c4916400b89ee0f72004c7db04d5001600080e114310006007800500be0002002c1250003005c005803b00460014283811f0042002402480370002001401c81b517523a242518bba8077005c0028001007202045e14023801600240108001004604845e5402380022eca010c001001e27c200bc00f00ad001e8b0828d069e001a000c00b002e035c00081ed000a00e401d804b0762035c00081ed000a141c0048039023e008421686110102))) (q (q (ReplayFast.packedGroup 6 0xc62b7856d0ae2013403481a5007a15ac2b780210ada15c402680690aaa069400181c1006202640b183d71ed23bc40ec80ac813315c4026856f006215ac010804f0bae06943df87c711420aac75280531fba06247c8906123f61f2400d801100c602a41da404f8a4602640a18099009e025a04cc5d30baa1d4a01ecffd1fd63dbc01e8f468127408c77883c3010b076c5be40538132409a01ec45b0079013602985d30bae0214651812d009902162b5856f0812174c02980210219014e2eb80ab024e10242b7856b00a6025c0108a3480a7050c2eb80ab024e10242b7856b0126025c07a810907c2014c8b080850142136c22540938bae02ac0938409028a28d42b7856b0041023e8138ea50016415a043ce4b022a391a03ac08700ea048c08e8e78810f3fac73b800b1ff501d673980fd1fd901ae7c481231eed01860898f7c8007051400140498092041c08b8e9080933a6c091901c805700ac81e8ea10226408a020c11d00163a82018c0691cfa0104742402b8056406408b8e8c8057048c04340078056001c09e8036800f0be4007805f006204f404b913b026610b43088007026900ae015800f011e0be419187ff24ba020c841925500e900c608491190055003e001807300c2025c000800f064a20043d486030211003e0308073012e00dc00080b3091a0064035800f094214141898031021a049c07c8325100a200c3b587690cb217d405840318a0a0c4c194863700a2060c8ee400f85f202d4049800f063a0324400811f0f52028c301809f021200c42748345009102ce0308001006e01cc02f843101a501ae15d814a80c301cc030803723561b540a58d3323aa0aa4059862102fa0be419187ff10021f843d48207094601aa030c39b00c102c607c8700813b04f404b404f809e002204ccea502264102046ce8f020e3a62044d025207e044c75140879d2e041c750407988aa2c5203bc099161a1b245a540718d861afc61c406f8b2e1a2c3838ed70ddd019e389861a80b33aa482981172085013e121804f028e025a027c1470071010e06d80df1c7100e612180c70472028417d823f013a057c01c808d04f21f7c3b687d921061d1c257920b017100b64e0812d1589000e0018071009e010a001c0530142013c033810d027a00b402c800308b20424047807700720c0412d84b700de0e6c0ea406781ae090c07a405980ce014c027807100b2035409281c903c6042202cc0d500b2089c03a405980b2035c07a805901de014c0278125021a01c4001810901f6027415a90930ffe2014419876b00f2042c7ab85b91cd6033432a80cb015501e602780530a7204940018459005a12ac4e3805b1fdd01c602980a080b3014c11e80390486043409e808f00b2028407d809d097e020a037c7d920fe43bc041405980a6013c115823d0486049429c830d01f6048404e850523663f943a08fd10572042a027c143005a04f4047800309c6014c05082ff01ae01dc191804f0ffe200440180750f521da4117822702564b6c086809d01fe040c02c80fb04b60c3c3328083237a0e6c35d810b026e3d9a02cc10d0646200c3b487ff2106046415a9193019a016404180f10971016608683170a02125c0858753233212d2027c053014200b400184e300ee1a8c40087a925b6022417f812b02061ffc84181190776116406b842f009e033485e9163016602f40388773105601642559219021e3a943a985e90e99016684180cd232603ec27b8059095a0e6c041404f80ee014c050802d085e0ec400184e30d4620043d492db01120bfc095810301fe1ffc3f0907f0392046406b80ed226a188487682050406020c05e87cf092e17a42bb80fb0ea6042c3ba817f056e01bc740400381a601e40018241021a04f411e8227005a01d403b808f05f20c8c027842f0ffe0334841907f2326469c87780fb016604a40414079800608f402980a100ee010e85381088007034c24680530162000c12180f3013a192403f8043014201e408080c5010e0fec0674079a14e01da021c02d00a6000c04e80431f8a0a0c88384a100f24b3407b8ec300f501e6029802d045e05dc008831304b601e2021c02d000608bc02986ad0d4a010c22080ed03c2063a021c6ad04b6010c09792c50022141421980e90dca18c42f2837700521a0403d40438d5a0c4c13d81311e1e1cbc37285e5008504c62198ec301d21b9431885e500520d2434087fb083e01ea079c4e9005a014c0b080f31f9d000e0988039094202743a980d70bce000c80280f5026f0b04085413183f6050c077412fa20e4612087c379021d002e1c5800a80db01b4005412d881e002a093c41b0015048e1c4800a823b0e1c005411b870a002a08bc383001504561c0800a82270dfc005410786f6002a07ec38d001503e62db800a800f13a400340318a0a00c2072c3a301c903d603b8a1e804b14b40124047808e065201fc743007d03c62c385c71c9903be1238053049903ae070809681cb12743b040e3857a27d2026c04d021901f676f807d254e3aea02bc057001502ae206800a814b0dd4200859500f500ae01580968117005c521407d81ba036c715405780ae473c73983831fd101ee1d3807d0015016e19f800b80b6002c620405b828e022a005c08b028a016c17c808b092200640758abb001628aa02dcbb701ca28ac07280ab0116) (ReplayFast.packedGroup 6 0x14c01b80ad1122437400c83770b4600fc021802b0072224c009807f0d06002c154803500ea0a440458c1f03de02bc0968ef4808702b444980b100fe00ac1ab8851000602ec01280110032224404d805f006b07141a482a900ed00ae056807f0162004c00180a1013e006401a8011080636ec308802b1126010c04c8915231608d41a4801b004a299458d8b4b055201dc06840438c22214404c402b800600d46dd80110162004c01b807f008600ac032828310a20012021c07f22e24a3403d8235227900ae0158915008d00d605680b1002600dc03f80350086398442884230d060a0c86e804980ca011e02c80470236045475040479d2e03f481e404380fe01ec005807511260ddc2d180530552161201ac0ad016200dc1438048805f01fc03380650055009e0ff80951e7e3f2c7cb8efb20be3ad481a8055005d006e04880bd2411005e0548fba8027004c05680030142006401b809f007a02ac05886f5003603340138017112208442018047016a3eec05e8639011a0b7416982810096002401a8ffd1cfe048c7f840098042070c339823500860024049808501ba38d2023c0ab006e02b4058803d0026006c4498027002e16644488003080608440508019008e0aa402e806f20dd017637a805d05064b340e185e480bb1bd487c85dd00e201f406c812d00d1011e0568003002602ac058803d006e006c00b8891080616641088027019a224c0508019013e1bd40488cf505b23b0c3748263223e3f14023804ba1f2177402e84f700fa0af41da823522560f740968b9c808f16ac02381c30ce608d402180090126021477d404781ce294a00bc027002602ac05680b1007a00dc00d80cd1126000c0508019012e01cc37a807500f2005c2d1809119ea3b0c37483771d9e3f142a480630806011c1fa8683237607bc11a834913a2012c81a9065023a0ed203cc01b11261bd47dd80bd0c7218dc040920905ba0b4c3418281237607bc11a83490796012c15e8078804f004c05580ad016200f401b801b019a028400186f50106009c7dd80bd0a39009e05686f5153e005e05580cd015a224c00c86f50552014c01386bf030a446400b40838036224c00c86f51122084420180450e0e0aa40379061206e048c75b406f8dea1afc0c28017025a0ed2022cfbb0c6e01ba00dc0050ec202fa009c09700e600dc04f803d015a000c05580b1008a006c05b80b9000a004c48a80be8037006437a8083251a0ddc00d801122e202ec05386110001020e0419139000218446dd83771122168c21b4083801a224c37a80151d9e1bb40388e22810302740398fbb0c6e168c92540358dea00d415b80e2808b02c4055800300490056041804507b23eac069801500220202065c00f011d032606480ca81b7048c08e8eac8197032c72940c981923dfc07e8f7c80c30ba41718bd28047008c7ba80611ca9008e011811702463dca065ce57022a3952043c08701963d3c08b8f5081ab01cc1fe40cb810e032c07e8f4c809f013c82a8eab022e4112069c3cd08c9030e170922880d700dc05f400b818601ac00580fd1ee9008e0118e50802718ec00940c9822e046c7c440bf81a6032405f81171d59034e82b904102363a92067c26d009e092405fc115019102161e08084811b482416c4009811a00f401b8008811b00f401b8eb1011a048c01b905a8133020c04c9160811b02fc04680d3019e026400083b100e6020c2b4847f0089034e6fc8dc10ade066a067c0cd006e40ca046c08d006e3ac2046c08d01fa02fc066803d1bd2033c23d803a819f02fc066803d1bd20114230803a808b02cc01d8045231614ec29b83c708ad033605880ad06ad023607e803d2041021e0438e48809f013c74c80fd207d0226044808d0246045c80d40cb8236045472440c9a08e03f474d40c7815a01fc37440c58b2a00c2013c6ed004e014a061ce551ca2047472b40419d5201047464069857a056a021c06900863b4a010cebd1e66037c72040018042000200fc01f000103060728000807f00fc000403b8076000205ec551000102ee2a98000804b009400040b98356000205bc21d000102d627a80008167368400040b1893a0002056c491000102ae253800081531d0c00040a389fa0002050c1470001027e0a08000813b10d400040998856000204bc51b0001020e273800080ff12a400040738a320002029c05300e63a8c08e8eaa80e7002c091905480bf00041d884e7002a0d3c0398d011a06017a039c0010762139c0398e011c06017a039c001076210ac27380fd1bde37c402fc0810075014e8158e8f01fa4092027c11502363a8a026c12d0f4901264488004807b1484000400f807a003c51a4039a18a000201bc523000100c62f380310bbd0026758905b022e412a000c0010006025a000c00900720002011c1071ca50006004864921a2000403f4009801201cc011805f0636035c0a5800101f6038418d80c30ea5003e055803d1499001e2f380311129001602480528003000409f800e800304fc0418073027a001c000888b0ffe41fc09e8007000a042a003c4a3000e04fc09e800f0e9e03aa003c09d01ae04fc324807f006e025c06984e3009a02dc83c80070181013601b80bb05361ea4400832300e500f6093812d194500c62e98031009e000c29080ea80630134027856b0ba6416c018800301d5)) (q (ReplayFast.packedGroup 5 0x32a006c00500fe02b4055800d006e0024005803d0162004c449800700063b3c01d80cd0195003e002807f015a02ac0068037012e002400580b10026168c1bb8011112601cc7d5800f1d9e00ec26c877f07ea00a4063400fa4124b2430a861703ea00e2005c0ab007a001403f8009000e01aa004c03d0156001403f800d016202b4005800f018a002400b8088801f00f40398053009e0d5c00a8e011bde03f4680400b815a000c00c8073006e02ac00680b100360074005802306ad002e00280ad016202ac006803700e6000c01e8019003600740478893055201fc0078023001601d4010801f0df6036c8164023912601fc4288015018600d2010c89305220a5c03a8d7f0029007e50681271865007600d80ad0006006401e80370156033a00dc03d006e02ac002807f018a002400d401781720302009ce15003a425a004c59900610016055809d0006002401b8005002e004c03f809f138202b452180b1001200ac00f80210ce602ca010c851147a03240438111020a28344ff918505060b5c019401b81720304002401780e6005c0048013016201fc00d866700a2100406083db005e1054154825b2345006e04b8009002602c4015807b003e0ec41f1866101a9005e01b80ad0012004c058807f0056005c04b801b003e02fc0158eca803f01fc060854f138e012200dc6ed004601ec02b8089052219cc61383e1004e307a00bc0ad0012004c058807f0036005c06b9209004a0d5200dc0a300fe01ec333803f0e72165c37782dd05a61a2c140802e8013004c058807f005602b40218047003a018c001809f006e01cc04b8019001200b400d80451f76007c31c80a50dde0b74169868b050201946538021008204b42f8404580ea002c37680530522309c0139139183d009e096805b0299006e0238063005602b40588013003a000c04f803700e6025c00c802d19aa0024021889300fe0aa420a80610b46006c84b803902aa1364063881d07ea3f14341806502da010411a81ef00da009a016c89306be01fc51e89c1088e138c27b83b3141a0aa476786bb00c2006c84b847502aa136441a8a5107521c5c3f24009815a00ac0238003003200dc0318043002602c403f8599007200247dd8045017a18e4377869105a60a04032804d06e50026021802b015a00e42cc80470006006401b809f00c6224c1af8013016201fc025801900fe002402692cd0bca08d483b8cd11dea00b4096912f183d0136339807f00ce329c032812d009a17c4010400980fe0aa420a80910e0e0b647e280650011012e51e89c1088e0ecc50682a9082a1c1c7e289ff00ca1152023c003015a22441bb85a30086) (ReplayFast.packedGroup 1 0x55800500fe02c40568037000600f400480070016168c1bb8011001e0034904918b0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30058 : (runProg 6 (evenMask 217) (s30058,get4 s30058 0) p30058).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h31 h62 h64 h76 h80 h88 h103 h108 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s30058 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,(R Z7718 u92 92),(R u1 Z3 1)⟩,⟨(R (R Z1169 u24 24) u31 31),(R (R Z4836 u62 62) u126 126),(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨(R u103 Z2026 103),(R (R Z5650 u62 62) u126 126),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2750,Z6666,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z233 65),Z3849,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1356 u74 74) u92 92),Z5221,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u108 Z2223 108),(R (R Z5777 u62 62) u126 126),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u88 Z2886 88),(R (R (R Z6838 u64 64) u68 68) u92 92),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R u14 Z476 14),(R (R Z4308 u62 62) u126 126),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1527 93),Z5352,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2420 109),(R Z6022 u68 68),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R (R Z3077 u44 44) u64 64),(R (R Z7057 u75 75) u92 92),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨Z953,(R (R Z4615 u62 62) u126 126),Z953,Z953⟩,⟨Z1824,Z5489,Z1824,Z1824⟩,⟨(R u49 Z2576 49),(R Z6408 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3375,(R Z7365 u75 75),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3649,Z7743,(R u65 Z27 65)⟩,⟨(R u88 Z1230 88),Z4858,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R Z2052 u39 39),Z5679,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2787,(R Z6708 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z286,Z3886,Z286,Z286⟩,⟨Z1404,Z5255,Z1404,Z1404⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5810,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z2975,(R Z6860 u68 68),Z2975,Z2975⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4366,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z5375,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z6084,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7099,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z986,(R (R Z4703 u62 62) u126 126),Z986,Z986⟩,⟨Z1856,(R (R Z5519 u62 62) u126 126),Z1856,Z1856⟩,⟨(R u113 Z2614 113),(R Z6510 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3427,(R Z7513 u92 92),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3758,(R Z7775 u64 64),(R u1 Z45 1)⟩,⟨(R u88 Z1246 88),Z4888,(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z2075,(R (R Z5715 u62 62) u126 126),Z2075,Z2075⟩,⟨(R u103 Z2830 103),(R Z6745 u68 68),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4041 u62 62) u126 126),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1431,Z5279,Z1431,Z1431⟩,⟨(R u109 Z2315 109),(R (R Z5860 u62 62) u126 126),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3006,(R Z6911 u74 74),Z3006,Z3006⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4469,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1731,Z5409,Z1731,Z1731⟩,⟨(R u113 Z2511 113),(R Z6184 u74 74),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3297,(R (R Z7180 u74 74) u75 75),Z3297,Z3297⟩⟩,⟨⟨(R u88 Z1022 88),Z4781,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1940,Z5567,Z1940,Z1940⟩,⟨Z2650,Z6552,Z2650,Z2650⟩,⟨Z3489,(R Z7545 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,(R Z7817 u64 64),(R u65 Z126 65)⟩,⟨(R u93 Z1292 93),Z5203,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2164 108),(R (R Z5741 u62 62) u126 126),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u88 Z2870 88),(R Z6798 u68 68),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4246 u62 62) u126 126),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1491 93),(R (R Z5310 u62 62) u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z5974 u68 68),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3041,(R Z6986 u92 92),Z3041,Z3041⟩⟩,⟨⟨Z904,(R (R Z4546 u62 62) u126 126),Z904,Z904⟩,⟨Z1773,Z5445,Z1773,Z1773⟩,⟨(R u49 Z2528 49),(R Z6274 u75 75),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3324,(R Z7312 u75 75),Z3324,Z3324⟩⟩,⟨⟨(R Z1118 u24 24),Z4810,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1973,Z5599,Z1973,Z1973⟩,⟨Z2676,(R Z6600 u64 64),Z2676,Z2676⟩,⟨Z3536,(R Z7622 u64 64),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3619,(R Z7725 u92 92),(R u1 Z10 1)⟩,⟨(R u88 Z1175 88),Z4842,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z2030,Z5656,Z2030,Z2030⟩,⟨Z2764,Z6674,Z2764,Z2764⟩⟩,⟨⟨(R u14 Z255 14),Z3857,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1360,Z5232,Z1360,Z1360⟩,⟨(R u108 Z2270 108),(R (R Z5781 u62 62) u126 126),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2916,(R Z6843 u68 68),Z2916,Z2916⟩⟩,⟨⟨Z524,Z4317,Z524,Z524⟩,⟨(R u93 Z1580 93),Z5357,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2424 109),Z6030,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u108 Z3081 108),(R Z7062 u75 75),(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨Z960,(R (R Z4667 u62 62) u126 126),Z960,Z960⟩,⟨Z1831,Z5494,Z1831,Z1831⟩,⟨(R u49 Z2586 49),Z6426,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3392,(R Z7371 u75 75),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3675,Z7754,(R u65 Z32 65)⟩,⟨(R u88 Z1234 88),Z4865,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u103 Z2057 103),(R (R Z5691 u62 62) u126 126),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2796,(R Z6717 u68 68),Z2796,Z2796⟩⟩,⟨⟨(R Z295 u78 78),Z3993,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1410 u75 75) u92 92),Z5261,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5838,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z2987,(R Z6871 u68 68),Z2987,Z2987⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4378,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u88 (R u80 Z1646 80) 88),(R (R Z5380 u62 62) u126 126),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u49 Z2492 49),(R Z6106 u75 75),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R (R Z3234 u31 31) u64 64),(R Z7120 u92 92),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨Z992,(R (R Z4716 u62 62) u126 126),Z992,Z992⟩,⟨Z1871,Z5533,Z1871,Z1871⟩,⟨Z2626,(R Z6520 u92 92),Z2626,Z2626⟩,⟨Z3452,(R (R Z7521 u64 64) u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3762,Z7789,(R (R Z87 u68 68) u74 74)⟩,⟨(R u88 Z1250 88),Z4897,(R u88 Z1250 88),(R u88 Z1250 88)⟩,⟨(R u45 Z2089 45),Z5720,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2840,(R (R Z6756 u68 68) u74 74),Z2840,Z2840⟩⟩,⟨⟨(R u103 Z336 103),Z4045,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u29 Z1469 29),Z5292,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2319 109),(R (R Z5866 u62 62) u126 126),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3018,(R Z6948 u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u80 Z823 80),(R (R Z4506 u62 62) u126 126),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1750,(R (R Z5415 u62 62) u126 126),Z1750,Z1750⟩,⟨(R u113 Z2515 113),(R Z6204 u74 74),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3311 u126 126),(R (R Z7245 u74 74) u92 92),(R Z3311 u126 126),(R Z3311 u126 126)⟩⟩,⟨⟨(R u29 Z1044 29),Z4790,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1950,(R (R Z5579 u62 62) u126 126),Z1950,Z1950⟩,⟨Z2654,(R Z6566 u64 64),Z2654,Z2654⟩,⟨Z3496,(R Z7563 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z147,Z3818,Z7844,Z147⟩,⟨Z1307,Z5207,Z1307,Z1307⟩,⟨Z2179,Z5746,Z2179,Z2179⟩,⟨Z2874,(R (R Z6807 u68 68) u92 92),Z2874,Z2874⟩⟩,⟨⟨(R u80 Z381 80),Z4270,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1495 93),Z5335,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2360 109),(R (R Z5986 u68 68) u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3046,Z6995,Z3046,Z3046⟩⟩,⟨⟨Z921,Z4556,Z921,Z921⟩,⟨(R Z1791 u39 39),Z5457,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2532 49),(R Z6288 u75 75),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3333,(R Z7324 u75 75),Z3333,Z3333⟩⟩,⟨⟨(R u88 Z1124 88),Z4819,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u103 Z2004 103),Z5604,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2680,Z6612,Z2680,Z2680⟩,⟨Z3572,(R Z7688 u92 92),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R (R Z7731 u64 64) u92 92),(R u65 Z19 65)⟩,⟨(R u88 Z1182 88),Z4848,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z2044,(R (R Z5661 u62 62) u126 126),Z2044,Z2044⟩,⟨Z2776,Z6683,Z2776,Z2776⟩⟩,⟨⟨Z263,Z3868,Z263,Z263⟩,⟨Z1370,Z5238,Z1370,Z1370⟩,⟨(R u108 (R u76 Z2275 76) 108),(R (R Z5788 u62 62) u126 126),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u113 Z2934 113),(R (R Z6847 u64 64) u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z531,Z4334,Z531,Z531⟩,⟨(R u93 Z1591 93),Z5362,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6062,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R u108 Z3090 108),(R Z7066 u75 75),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z971,Z4683,Z971,Z971⟩,⟨(R Z1844 u44 44),Z5503,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u49 Z2590 49),Z6436,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3399,(R (R Z7376 u64 64) u75 75),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3715,Z7761,(R u1 Z37 1)⟩,⟨(R u88 Z1238 88),Z4872,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u103 Z2062 103),Z5701,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2815,(R Z6725 u68 68),Z2815,Z2815⟩⟩,⟨⟨(R Z299 u78 78),Z4016,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1415,(R (R Z5266 u62 62) u126 126),Z1415,Z1415⟩,⟨(R u45 Z2298 45),Z5846,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z2994 u126 126),(R (R Z6877 u64 64) u68 68),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R (R (R Z745 u13 13) u16 16) u31 31),(R (R Z4414 u62 62) u126 126),(R (R (R Z745 u13 13) u16 16) u31 31),(R (R (R Z745 u13 13) u16 16) u31 31)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5386,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2500 49),Z6138,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3244,(R Z7144 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z999,Z4727,Z999,Z999⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5539,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2640,(R (R Z6532 u64 64) u92 92),Z2640,Z2640⟩,⟨Z3458,Z7527,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3767,Z7803,(R u1 Z91 1)⟩,⟨Z1254,Z4902,Z1254,Z1254⟩,⟨(R u109 Z2121 109),Z5724,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2852,(R (R Z6769 u68 68) u75 75),Z2852,Z2852⟩⟩,⟨⟨(R u103 Z345 103),Z4194,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u31 31),Z5297,(R (R u29 (R Z1483 u13 13) 29) u31 31),(R (R u29 (R Z1483 u13 13) 29) u31 31)⟩,⟨(R u109 Z2323 109),(R (R Z5872 u62 62) u126 126),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3030,Z6954,Z3030,Z3030⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4518,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1757,Z5432,Z1757,Z1757⟩,⟨(R u113 Z2519 113),(R Z6220 u74 74),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3315,(R Z7266 u74 74),Z3315,Z3315⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4797 u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1962,(R (R Z5586 u62 62) u126 126),Z1962,Z1962⟩,⟨Z2665,Z6578,Z2665,Z2665⟩,⟨Z3503,(R Z7583 u92 92),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3824,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1322,Z5212,Z1322,Z1322⟩,⟨Z2208,(R (R Z5750 u62 62) u126 126),Z2208,Z2208⟩,⟨Z2878,(R (R Z6817 u64 64) u68 68),Z2878,Z2878⟩⟩,⟨⟨(R u88 Z389 88),Z4280,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u93 Z1499 93),Z5339,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2385 45),(R Z5998 u68 68),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3050,Z7013,Z3050,Z3050⟩⟩,⟨⟨Z927,(R (R Z4583 u62 62) u126 126),Z927,Z927⟩,⟨(R u103 Z1808 103),(R (R Z5462 u62 62) u126 126),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2552 113),(R Z6358 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3341,(R (R Z7350 u75 75) u92 92),Z3341,Z3341⟩⟩,⟨⟨(R u88 Z1135 88),(R (R Z4824 u62 62) u126 126),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u103 Z2010 103),Z5614,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u113 Z2713 113),Z6624,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3582,(R Z7694 u92 92),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,Z7738,(R u65 Z23 65)⟩,⟨Z1193,Z4854,Z1193,Z1193⟩,⟨Z2048,Z5669,Z2048,Z2048⟩,⟨Z2783,Z6692,Z2783,Z2783⟩⟩,⟨⟨Z270,Z3882,Z270,Z270⟩,⟨(R Z1381 u31 31),Z5244,(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u108 Z2279 108),(R (R Z5805 u62 62) u126 126),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z2950,(R Z6854 u68 68),Z2950,Z2950⟩⟩,⟨⟨(R Z535 u12 12),(R (R Z4361 u62 62) u126 126),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1595 93),Z5368,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z6072,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7087,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z982,(R (R Z4688 u62 62) u126 126),Z982,Z982⟩,⟨(R u108 Z1849 108),Z5507,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2604 113),(R Z6448 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3420,(R Z7490 u92 92),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3724,Z7770,(R u1 Z41 1)⟩,⟨(R u88 Z1242 88),Z4884,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u103 Z2066 103),(R (R Z5707 u62 62) u126 126),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2822,(R Z6734 u68 68),Z2822,Z2822⟩⟩,⟨⟨Z308,Z4030,Z308,Z308⟩,⟨Z1422,Z5274,Z1422,Z1422⟩,⟨(R u45 Z2304 45),(R (R Z5850 u62 62) u126 126),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z2998 u126 126),Z6888,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R u80 Z758 80),Z4456,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5401 u62 62) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2507 113),Z6152,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3261,(R Z7162 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z1009,Z4769,Z1009,Z1009⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5555,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2646,Z6540,Z2646,Z2646⟩,⟨Z3464,Z7541,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3797,Z7810,(R u1 Z101 1)⟩,⟨Z1278,Z5196,Z1278,Z1278⟩,⟨Z2136,(R (R Z5736 u62 62) u126 126),Z2136,Z2136⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R (R Z6778 u64 64) u68 68) u75 75),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z354,Z4232,Z354,Z354⟩,⟨(R u93 Z1487 93),Z5304,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2328 109),(R Z5958 u68 68),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3034,Z6963,Z3034,Z3034⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4537,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1761,(R (R Z5441 u62 62) u126 126),Z1761,Z1761⟩,⟨(R u49 Z2524 49),(R (R Z6252 u75 75) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3319,(R (R Z7291 u64 64) u74 74),Z3319,Z3319⟩⟩,⟨⟨Z1095,Z4803,Z1095,Z1095⟩,⟨Z1967,Z5593,Z1967,Z1967⟩,⟨Z2671,Z6588,Z2671,Z2671⟩,⟨Z3527,Z7609,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3830,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1342,Z5217,Z1342,Z1342⟩,⟨(R Z2212 u44 44),(R (R Z5759 u62 62) u126 126),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u88 Z2882 88),(R (R Z6833 u68 68) u92 92),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u1 Z408 1),Z4298,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5345,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2398 45),(R Z6010 u68 68),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3056,(R Z7030 u64 64),Z3056,Z3056⟩⟩,⟨⟨Z933,Z4606,Z933,Z933⟩,⟨Z1818,Z5476,Z1818,Z1818⟩,⟨(R u113 Z2556 113),Z6382,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3357,(R Z7357 u75 75),Z3357,Z3357⟩⟩,⟨⟨Z1146,Z4829,Z1146,Z1146⟩,⟨(R u103 Z2021 103),(R (R Z5641 u62 62) u126 126),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2737,Z6656,Z2737,Z2737⟩,⟨Z3591,(R (R Z7704 u64 64) u92 92),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3616,(R Z7720 u92 92),(R u1 Z4 1)⟩,⟨(R (R Z1170 u24 24) u31 31),Z4838,(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨(R u103 Z2027 103),(R (R Z5652 u62 62) u126 126),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2755 u62 62),Z6668,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z244,Z3852,Z244,Z244⟩,⟨(R (R Z1357 u74 74) u92 92),Z5223,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨Z2229,Z5778,Z2229,Z2229⟩,⟨Z2887,(R Z6839 u68 68),Z2887,Z2887⟩⟩,⟨⟨(R u14 Z477 14),Z4311,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u93 Z1528 93),Z5353,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2421 109),(R Z6024 u68 68),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R (R Z3078 u44 44) u64 64),(R Z7058 u75 75),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨Z954,(R (R Z4616 u62 62) u126 126),Z954,Z954⟩,⟨Z1825,Z5490,Z1825,Z1825⟩,⟨(R u49 Z2577 49),Z6412,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3382,(R Z7366 u75 75),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3651,Z7745,(R u65 Z29 65)⟩,⟨(R u88 Z1231 88),Z4859,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R Z2053 u39 39),Z5688,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2789,(R Z6710 u64 64),Z2789,Z2789⟩⟩,⟨⟨Z289,Z3984,Z289,Z289⟩,⟨(R (R Z1407 u75 75) u92 92),(R (R Z5256 u62 62) u126 126),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R (R Z5812 u62 62) u126 126),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z2976,(R Z6861 u68 68),Z2976,Z2976⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4368,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z5377,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u108 (R u80 Z2480 80) 108),Z6092,(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨Z3211,Z7101,Z3211,Z3211⟩⟩,⟨⟨Z988,(R (R Z4704 u62 62) u126 126),Z988,Z988⟩,⟨(R u108 Z1858 108),Z5522,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2615 113),(R Z6512 u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3428,(R Z7514 u92 92),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,Z7784,(R u65 Z67 65)⟩,⟨(R u88 Z1247 88),(R (R Z4892 u62 62) u126 126),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2082,Z5716,Z2082,Z2082⟩,⟨Z2831,(R (R Z6747 u64 64) u68 68),Z2831,Z2831⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4042 u62 62) u126 126),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1434 u12 12),Z5281,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u109 Z2316 109),(R (R Z5862 u62 62) u126 126),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3009,(R Z6912 u74 74),Z3009,Z3009⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4472,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1735,(R (R Z5410 u62 62) u126 126),Z1735,Z1735⟩,⟨(R u113 Z2512 113),(R (R Z6192 u74 74) u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3298,(R Z7207 u74 74),Z3298,Z3298⟩⟩,⟨⟨(R u88 Z1028 88),(R (R Z4782 u62 62) u126 126),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1943,(R (R Z5570 u62 62) u126 126),Z1943,Z1943⟩,⟨Z2651,Z6556,Z2651,Z2651⟩,⟨Z3491,(R Z7556 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3811,Z7835,(R u65 Z127 65)⟩,⟨(R u93 Z1293 93),Z5204,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2170,Z5742,Z2170,Z2170⟩,⟨Z2871,(R Z6800 u68 68),Z2871,Z2871⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4247 u62 62) u126 126),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1492 93),(R (R Z5312 u62 62) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z5976 u68 68),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3042,(R Z6987 u92 92),Z3042,Z3042⟩⟩,⟨⟨Z906,(R (R Z4547 u62 62) u126 126),Z906,Z906⟩,⟨(R Z1787 u39 39),Z5449,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2529 49),(R Z6276 u75 75),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3325,(R Z7314 u75 75),Z3325,Z3325⟩⟩,⟨⟨(R Z1119 u24 24),(R (R Z4811 u62 62) u126 126),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1974,Z5601,Z1974,Z1974⟩,⟨Z2677,Z6606,Z2677,Z2677⟩,⟨Z3540,Z7625,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3620,(R (R Z7726 u64 64) u92 92),(R u1 Z11 1)⟩,⟨(R u88 Z1179 88),Z4844,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z2041,Z5658,Z2041,Z2041⟩,⟨Z2770,Z6676,Z2770,Z2770⟩⟩,⟨⟨(R u14 Z258 14),Z3860,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1362,(R (R Z5233 u62 62) u126 126),Z1362,Z1362⟩,⟨(R u108 Z2271 108),Z5783,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u113 Z2921 113),(R Z6844 u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z525,Z4325,Z525,Z525⟩,⟨(R u93 Z1581 93),Z5358,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2435,(R Z6036 u74 74),Z2435,Z2435⟩,⟨(R u108 Z3084 108),(R Z7063 u75 75),(R u108 Z3084 108),(R u108 Z3084 108)⟩⟩,⟨⟨Z962,(R (R Z4668 u62 62) u126 126),Z962,Z962⟩,⟨Z1834,(R (R Z5497 u62 62) u126 126),Z1834,Z1834⟩,⟨(R u49 Z2587 49),Z6428,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3393,(R Z7373 u75 75),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3689,Z7757,(R u65 Z34 65)⟩,⟨(R u88 Z1235 88),(R (R Z4866 u62 62) u126 126),(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R u103 Z2058 103),(R (R Z5696 u62 62) u126 126),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z2808 u39 39),(R (R Z6720 u68 68) u92 92),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z296,Z4006,Z296,Z296⟩,⟨(R (R Z1411 u75 75) u92 92),Z5262,(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u108 (R u76 Z2288 76) 108),(R (R Z5841 u62 62) u126 126),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z2988,(R Z6872 u68 68),Z2988,Z2988⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4386,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u88 (R u80 Z1652 80) 88),Z5381,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u49 Z2493 49),(R Z6108 u75 75),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R (R Z3235 u31 31) u64 64),(R Z7122 u92 92),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨Z993,(R (R Z4722 u62 62) u126 126),Z993,Z993⟩,⟨(R u45 Z1879 45),Z5535,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2628,(R Z6524 u92 92),Z2628,Z2628⟩,⟨Z3454,Z7523,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z88,Z3763,(R Z7790 u64 64),Z88⟩,⟨(R u88 Z1251 88),Z4898,(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨(R u109 Z2110 109),Z5721,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2841,(R (R Z6758 u68 68) u74 74),Z2841,Z2841⟩⟩,⟨⟨(R u103 Z341 103),Z4046,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u29 Z1470 29),Z5294,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2320 109),Z5867,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3023,Z6949,Z3023,Z3023⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R Z4507 u62 62) u126 126),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1751,Z5416,Z1751,Z1751⟩,⟨(R u113 Z2516 113),(R Z6212 u74 74),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3312 u126 126),(R (R (R Z7247 u64 64) u74 74) u92 92),(R Z3312 u126 126),(R Z3312 u126 126)⟩⟩,⟨⟨(R u29 Z1056 29),Z4792,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1951,(R (R Z5582 u62 62) u126 126),Z1951,Z1951⟩,⟨Z2660,(R Z6568 u64 64),Z2660,Z2660⟩,⟨Z3498,(R Z7565 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z148,Z3820,Z7846,Z148⟩,⟨Z1309,Z5208,Z1309,Z1309⟩,⟨(R Z2187 u74 74),Z5747,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u88 Z2875 88),(R Z6809 u68 68),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u88 Z382 88),Z4273,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u93 Z1496 93),Z5336,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2381 u78 78) u126 126),(R (R Z5988 u68 68) u92 92),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3047,(R Z7000 u64 64),Z3047,Z3047⟩⟩,⟨⟨Z922,Z4568,Z922,Z922⟩,⟨(R u103 Z1796 103),Z5458,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2549 113),(R (R Z6292 u64 64) u75 75),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3335,(R (R Z7331 u64 64) u75 75),Z3335,Z3335⟩⟩,⟨⟨(R u88 Z1132 88),Z4821,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u103 Z2007 103),(R (R Z5606 u62 62) u126 126),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u49 Z2682 49),Z6616,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3575,(R Z7689 u92 92),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3637,(R (R Z7732 u64 64) u92 92),(R u65 Z20 65)⟩,⟨(R u88 Z1183 88),Z4849,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2045,Z5662,Z2045,Z2045⟩,⟨Z2779,Z6684,Z2779,Z2779⟩⟩,⟨⟨(R u14 Z264 14),Z3875,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1374,Z5241,Z1374,Z1374⟩,⟨(R u108 Z2276 108),(R (R Z5800 u62 62) u126 126),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z2942,(R Z6848 u68 68),Z2942,Z2942⟩⟩,⟨⟨Z532,Z4350,Z532,Z532⟩,⟨(R u93 Z1592 93),Z5364,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6064,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u108 Z3092 108),(R (R Z7067 u64 64) u75 75),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z972,(R (R Z4685 u62 62) u126 126),Z972,Z972⟩,⟨Z1845,(R (R Z5504 u62 62) u126 126),Z1845,Z1845⟩,⟨(R u49 Z2591 49),Z6440,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3412,(R (R Z7387 u64 64) u75 75),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3716,(R Z7762 u64 64),(R u1 Z38 1)⟩,⟨(R u88 Z1239 88),Z4873,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u103 Z2063 103),Z5702,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u103 Z2816 103),(R Z6726 u68 68),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z300,Z4021,Z300,Z300⟩,⟨Z1417,Z5267,Z1417,Z1417⟩,⟨(R u45 Z2299 45),Z5847,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2995 u126 126),(R (R Z6880 u64 64) u68 68),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u31 31),(R (R Z4415 u62 62) u126 126),(R (R (R Z747 u13 13) u16 16) u31 31),(R (R (R Z747 u13 13) u16 16) u31 31)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5387,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2502 49),Z6146,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3258,Z7149,Z3258,Z3258⟩⟩,⟨⟨Z1003,(R (R Z4730 u62 62) u126 126),Z1003,Z1003⟩,⟨(R u109 Z1905 109),(R (R Z5540 u62 62) u126 126),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2642,Z6534,Z2642,Z2642⟩,⟨Z3460,(R Z7530 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3774,Z7805,(R u1 Z92 1)⟩,⟨(R u29 Z1255 29),(R (R Z4903 u62 62) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2122 109),Z5733,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2861 u64 64),(R (R Z6770 u68 68) u75 75),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u103 Z346 103),Z4210,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1484 93),Z5299,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),Z5935,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3031,Z6956,Z3031,Z3031⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4529,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1758,Z5438,Z1758,Z1758⟩,⟨(R u113 Z2521 113),(R Z6228 u74 74),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3316 u126 126),(R Z7269 u74 74),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨(R u93 Z1077 93),Z4798,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1963,Z5588,Z1963,Z1963⟩,⟨Z2667,Z6580,Z2667,Z2667⟩,⟨Z3505,(R Z7585 u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z164,Z3825,Z164,Z164⟩,⟨Z1323,Z5213,Z1323,Z1323⟩,⟨Z2209,Z5751,Z2209,Z2209⟩,⟨(R u88 Z2879 88),(R (R Z6829 u68 68) u92 92),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u88 (R u80 Z393 80) 88),Z4288,(R u88 (R u80 Z393 80) 88),(R u88 (R u80 Z393 80) 88)⟩,⟨Z1500,Z5340,Z1500,Z1500⟩,⟨(R u45 Z2386 45),(R Z6000 u68 68),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3051,Z7014,Z3051,Z3051⟩⟩,⟨⟨Z930,(R (R Z4584 u62 62) u126 126),Z930,Z930⟩,⟨(R u103 Z1809 103),Z5463,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2553 113),(R Z6360 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3351,(R Z7353 u75 75),Z3351,Z3351⟩⟩,⟨⟨(R u88 Z1136 88),Z4825,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u103 Z2013 103),(R (R Z5615 u62 62) u126 126),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u113 Z2714 113),(R Z6626 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3585,(R Z7697 u92 92),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3644,Z7739,(R u65 Z24 65)⟩,⟨Z1200,Z4855,Z1200,Z1200⟩,⟨Z2049,(R (R Z5670 u62 62) u126 126),Z2049,Z2049⟩,⟨(R Z2784 u126 126),Z6696,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z276,Z3883,Z276,Z276⟩,⟨(R Z1382 u31 31),(R (R Z5245 u62 62) u126 126),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u108 Z2280 108),Z5806,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z2961,(R (R Z6855 u64 64) u68 68),Z2961,Z2961⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4362 u62 62) u126 126),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1606,Z5370,Z1606,Z1606⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6078,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7089,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z983,Z4692,Z983,Z983⟩,⟨Z1850,(R (R Z5508 u62 62) u126 126),Z1850,Z1850⟩,⟨(R u113 Z2605 113),(R Z6496 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3422,Z7493,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,Z7771,(R u1 Z42 1)⟩,⟨(R u88 Z1243 88),Z4885,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2068,Z5708,Z2068,Z2068⟩,⟨(R u103 Z2823 103),(R Z6735 u68 68),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z314,Z4036,Z314,Z314⟩,⟨Z1424,(R (R Z5275 u62 62) u126 126),Z1424,Z1424⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z5852 u62 62) u126 126),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2999,(R Z6890 u92 92),Z2999,Z2999⟩⟩,⟨⟨(R Z776 u75 75),(R (R Z4462 u62 62) u126 126),(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5405,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2508 113),(R Z6166 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3263,Z7165,Z3263,Z3263⟩⟩,⟨⟨(R Z1012 u24 24),Z4771,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨Z1924,Z5556,Z1924,Z1924⟩,⟨Z2647,Z6546,Z2647,Z2647⟩,⟨Z3465,Z7542,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3799,(R Z7811 u64 64),(R u1 Z102 1)⟩,⟨(R u93 Z1281 93),Z5197,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2156,Z5737,Z2156,Z2156⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6793 u68 68),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z357,Z4240,Z357,Z357⟩,⟨(R u93 Z1488 93),(R (R Z5305 u62 62) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2329,(R Z5960 u68 68),Z2329,Z2329⟩,⟨Z3035,(R Z6970 u64 64),Z3035,Z3035⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4538,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1762,Z5442,Z1762,Z1762⟩,⟨(R u49 Z2525 49),(R Z6256 u75 75),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3320,(R (R Z7292 u64 64) u74 74),Z3320,Z3320⟩⟩,⟨⟨Z1114,Z4804,Z1114,Z1114⟩,⟨Z1969,Z5595,Z1969,Z1969⟩,⟨Z2672,Z6592,Z2672,Z2672⟩,⟨Z3528,Z7610,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3840,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1351,Z5218,Z1351,Z1351⟩,⟨(R u108 Z2217 108),Z5770,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2883,(R (R Z6834 u68 68) u92 92),Z2883,Z2883⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4300,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u29 Z1505 29),Z5347,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6012 u68 68),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3061,(R Z7035 u64 64),Z3061,Z3061⟩⟩,⟨⟨Z934,Z4608,Z934,Z934⟩,⟨Z1819,Z5478,Z1819,Z1819⟩,⟨(R u113 Z2557 113),Z6392,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3359,(R Z7358 u75 75),Z3359,Z3359⟩⟩,⟨⟨Z1148,Z4833,Z1148,Z1148⟩,⟨(R u103 Z2022 103),Z5644,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2738,Z6658,Z2738,Z2738⟩,⟨Z3594,(R Z7706 u92 92),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3617,(R (R Z7722 u64 64) u92 92),(R u1 Z5 1)⟩,⟨(R (R Z1172 u24 24) u31 31),Z4839,(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨(R u103 Z2028 103),Z5653,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2757,(R Z6670 u64 64),Z2757,Z2757⟩⟩,⟨⟨Z247,Z3854,Z247,Z247⟩,⟨(R Z1358 u74 74),Z5224,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2241 u75 75),Z5779,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z2893,(R Z6840 u68 68),Z2893,Z2893⟩⟩,⟨⟨(R u14 Z478 14),Z4312,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1531 93),Z5354,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6026 u64 64) u68 68),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3079,(R Z7059 u75 75),Z3079,Z3079⟩⟩,⟨⟨Z957,Z4660,Z957,Z957⟩,⟨Z1828,(R (R Z5492 u62 62) u126 126),Z1828,Z1828⟩,⟨(R u49 Z2578 49),Z6416,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3384,(R Z7368 u75 75),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3656,Z7746,(R u65 Z30 65)⟩,⟨(R u88 Z1232 88),Z4861,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R Z2055 u39 39),Z5689,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2791,(R Z6712 u64 64),Z2791,Z2791⟩⟩,⟨⟨Z292,Z3987,Z292,Z292⟩,⟨(R Z1408 u92 92),Z5258,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u108 Z2285 108),Z5813,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z2982,(R (R Z6862 u64 64) u68 68),Z2982,Z2982⟩⟩,⟨⟨(R u14 Z688 14),Z4375,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z5378,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u80 Z2481 80),(R Z6098 u64 64),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R Z3232 u64 64),(R Z7106 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z989,(R (R Z4714 u62 62) u126 126),Z989,Z989⟩,⟨(R u108 Z1861 108),Z5526,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2616 113),(R Z6514 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3430,(R Z7516 u92 92),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,Z7785,(R u65 Z68 65)⟩,⟨(R u88 Z1248 88),Z4895,(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨Z2083,Z5718,Z2083,Z2083⟩,⟨(R u103 Z2833 103),(R (R Z6754 u68 68) u74 74),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4043 u62 62) u126 126),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1437 u12 12),Z5282,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 Z2317 109),Z5863,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3011,(R Z6918 u75 75),Z3011,Z3011⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4500,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1736,Z5411,Z1736,Z1736⟩,⟨(R u113 Z2513 113),(R Z6196 u74 74),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3299,(R (R Z7226 u64 64) u74 74),Z3299,Z3299⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z4785,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z1946,(R (R Z5575 u62 62) u126 126),Z1946,Z1946⟩,⟨Z2652,Z6560,Z2652,Z2652⟩,⟨Z3493,Z7559,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,(R Z7841 u64 64),(R u65 Z130 65)⟩,⟨(R u93 Z1299 93),Z5205,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u108 Z2173 108),Z5744,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2872,(R Z6802 u68 68),Z2872,Z2872⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4248 u62 62) u126 126),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1493 93),(R (R Z5325 u62 62) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z5978 u68 68),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3043,(R (R Z6991 u64 64) u92 92),Z3043,Z3043⟩⟩,⟨⟨Z907,(R (R Z4548 u62 62) u126 126),Z907,Z907⟩,⟨(R Z1788 u39 39),(R (R Z5452 u62 62) u126 126),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2530 49),(R Z6280 u75 75),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3327,(R Z7316 u75 75),Z3327,Z3327⟩⟩,⟨⟨(R Z1121 u24 24),Z4812,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1975,Z5602,Z1975,Z1975⟩,⟨Z2678,Z6608,Z2678,Z2678⟩,⟨Z3559,(R Z7626 u64 64),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3632,(R Z7727 u92 92),(R u1 Z15 1)⟩,⟨(R u88 Z1180 88),Z4846,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2042,Z5659,Z2042,Z2042⟩,⟨Z2772,Z6680,Z2772,Z2772⟩⟩,⟨⟨(R u14 Z261 14),Z3861,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1368,Z5236,Z1368,Z1368⟩,⟨(R u108 (R u76 Z2272 76) 108),(R (R Z5784 u62 62) u126 126),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u113 Z2927 113),(R Z6845 u68 68),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z528,Z4326,Z528,Z528⟩,⟨(R u93 Z1583 93),Z5360,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6052,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R u108 Z3086 108),(R Z7064 u75 75),(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨Z967,Z4680,Z967,Z967⟩,⟨Z1837,Z5500,Z1837,Z1837⟩,⟨(R u49 Z2588 49),Z6430,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3394,(R Z7374 u75 75),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z35,Z3691,(R Z7758 u64 64),Z35⟩,⟨(R u88 Z1236 88),Z4867,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u103 Z2059 103),Z5699,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R Z2810 u39 39),(R Z6721 u68 68),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z297 u78 78),Z4012,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1412 u75 75),Z5264,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u108 Z2289 108),Z5844,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z2992,(R (R Z6873 u64 64) u68 68),Z2992,Z2992⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4411,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5383,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2497 49),Z6120,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3242,(R Z7123 u92 92),Z3242,Z3242⟩⟩,⟨⟨Z997,(R (R Z4723 u62 62) u126 126),Z997,Z997⟩,⟨(R u45 Z1880 45),Z5536,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2633,(R Z6528 u92 92),Z2633,Z2633⟩,⟨Z3455,Z7525,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3764,(R Z7795 u64 64),(R u1 Z89 1)⟩,⟨(R u88 Z1252 88),(R (R Z4899 u62 62) u126 126),(R u88 Z1252 88),(R u88 Z1252 88)⟩,⟨(R u109 Z2115 109),Z5722,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2843,(R (R Z6760 u68 68) u74 74),Z2843,Z2843⟩⟩,⟨⟨(R u103 Z342 103),Z4048,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1472 29),Z5295,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2321 109),(R (R Z5868 u62 62) u126 126),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3026,Z6951,Z3026,Z3026⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4508 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1755,Z5420,Z1755,Z1755⟩,⟨(R u113 Z2517 113),(R Z6214 u74 74),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3313 u126 126),(R Z7257 u74 74),(R Z3313 u126 126),(R Z3313 u126 126)⟩⟩,⟨⟨(R u29 Z1057 29),Z4794,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1956,Z5583,Z1956,Z1956⟩,⟨Z2662,Z6570,Z2662,Z2662⟩,⟨Z3500,(R Z7566 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z160,Z3821,(R Z7848 u64 64),Z160⟩,⟨Z1315,Z5209,Z1315,Z1315⟩,⟨Z2189,(R (R Z5748 u62 62) u126 126),Z2189,Z2189⟩,⟨(R u88 Z2876 88),(R Z6812 u68 68),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u88 (R u80 Z387 80) 88),Z4276,(R u88 (R u80 Z387 80) 88),(R u88 (R u80 Z387 80) 88)⟩,⟨(R u93 Z1497 93),Z5337,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2382,(R Z5992 u68 68),Z2382,Z2382⟩,⟨Z3048,Z7010,Z3048,Z3048⟩⟩,⟨⟨Z923,Z4576,Z923,Z923⟩,⟨(R u103 Z1797 103),Z5460,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2550 113),Z6350,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3337,(R (R Z7344 u75 75) u92 92),Z3337,Z3337⟩⟩,⟨⟨(R u88 Z1133 88),Z4822,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u103 Z2008 103),Z5607,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2705,Z6620,Z2705,Z2705⟩,⟨Z3577,(R Z7691 u92 92),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,Z7733,(R u65 Z21 65)⟩,⟨(R u88 Z1184 88),Z4850,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2046,Z5666,Z2046,Z2046⟩,⟨(R Z2781 u126 126),(R Z6686 u64 64),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u14 Z265 14),Z3880,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1376,Z5242,Z1376,Z1376⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5802,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z2946,(R Z6850 u68 68),Z2946,Z2946⟩⟩,⟨⟨(R Z533 u12 12),Z4352,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1593 93),Z5366,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6068,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R u108 Z3095 108),Z7082,(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨Z979,(R (R Z4686 u62 62) u126 126),Z979,Z979⟩,⟨(R u108 Z1846 108),Z5505,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2602 113),Z6444,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3413,(R Z7390 u75 75),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3718,(R Z7767 u64 64),(R u1 Z39 1)⟩,⟨(R u88 Z1240 88),(R (R Z4874 u62 62) u126 126),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u103 Z2064 103),(R (R Z5703 u62 62) u126 126),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u103 Z2819 103),(R Z6728 u68 68),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z302,Z4024,Z302,Z302⟩,⟨Z1418,Z5270,Z1418,Z1418⟩,⟨(R u45 Z2300 45),(R (R Z5848 u62 62) u126 126),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2996,(R (R Z6882 u64 64) u68 68),Z2996,Z2996⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u31 31),(R (R Z4416 u62 62) u126 126),(R (R (R Z748 u13 13) u16 16) u31 31),(R (R (R Z748 u13 13) u16 16) u31 31)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5388 u62 62) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2505 49),Z6148,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3259,Z7150,Z3259,Z3259⟩⟩,⟨⟨Z1004,(R (R Z4731 u62 62) u126 126),Z1004,Z1004⟩,⟨(R u109 Z1906 109),Z5548,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2644,Z6536,Z2644,Z2644⟩,⟨Z3462,Z7531,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3793,Z7806,(R u1 Z99 1)⟩,⟨(R u29 Z1266 29),Z5193,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2128 109),Z5734,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z6771 u68 68) u75 75),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z347,Z4216,Z347,Z347⟩,⟨(R u93 Z1485 93),(R (R Z5301 u62 62) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),(R Z5954 u68 68),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3032,(R Z6958 u64 64),Z3032,Z3032⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4532,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1759,Z5439,Z1759,Z1759⟩,⟨Z2522,(R (R Z6232 u64 64) u74 74),Z2522,Z2522⟩,⟨Z3317,(R (R Z7271 u64 64) u74 74),Z3317,Z3317⟩⟩,⟨⟨(R u93 Z1083 93),Z4800,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1964,Z5589,Z1964,Z1964⟩,⟨Z2669,Z6582,Z2669,Z2669⟩,⟨Z3506,(R (R Z7587 u64 64) u92 92),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3826,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1327,Z5215,Z1327,Z1327⟩,⟨(R Z2210 u44 44),(R (R Z5752 u62 62) u126 126),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2880,(R (R Z6830 u68 68) u92 92),Z2880,Z2880⟩⟩,⟨⟨(R u88 Z395 88),Z4292,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R u29 Z1501 29),Z5341,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2394 45),(R Z6006 u68 68),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3052,(R Z7015 u64 64),Z3052,Z3052⟩⟩,⟨⟨Z931,Z4588,Z931,Z931⟩,⟨(R u103 Z1810 103),Z5464,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2554 113),Z6378,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3352,(R Z7354 u75 75),Z3352,Z3352⟩⟩,⟨⟨(R u88 Z1137 88),Z4826,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u103 Z2015 103),Z5616,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2731,(R Z6628 u64 64),Z2731,Z2731⟩,⟨Z3586,(R Z7699 u92 92),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,(R Z7740 u64 64),(R u65 Z25 65)⟩,⟨(R u88 Z1228 88),Z4856,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2050,Z5671,Z2050,Z2050⟩,⟨(R Z2785 u126 126),(R Z6700 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z277,Z3884,Z277,Z277⟩,⟨(R Z1383 u31 31),Z5246,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5808,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z2962,(R Z6857 u68 68),Z2962,Z2962⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4363 u62 62) u126 126),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R Z5371 u62 62) u126 126),(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R (R Z1627 u16 16) u24 24) u31 31)⟩,⟨(R u80 Z2476 80),Z6080,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7094 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z984,(R (R Z4701 u62 62) u126 126),Z984,Z984⟩,⟨(R u108 Z1852 108),Z5512,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2612 113),(R Z6500 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3424,Z7495,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,Z7773,(R u1 Z43 1)⟩,⟨(R u88 Z1244 88),Z4886,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z2070,Z5713,Z2070,Z2070⟩,⟨(R u103 Z2827 103),(R (R Z6737 u68 68) u92 92),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z317,Z4039,Z317,Z317⟩,⟨Z1426,Z5276,Z1426,Z1426⟩,⟨(R u109 Z2313 109),(R (R Z5855 u62 62) u126 126),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3003,Z6898,Z3003,Z3003⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z4463 u62 62) u126 126),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1712,Z5407,Z1712,Z1712⟩,⟨(R u113 Z2509 113),(R Z6168 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3295,(R Z7166 u64 64),Z3295,Z3295⟩⟩,⟨⟨(R u88 Z1016 88),Z4774,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1936,(R (R Z5557 u62 62) u126 126),Z1936,Z1936⟩,⟨Z2648,Z6548,Z2648,Z2648⟩,⟨Z3467,Z7543,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3800,Z7812,(R u1 Z103 1)⟩,⟨(R u93 Z1286 93),Z5198,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2157 u44 44),Z5739,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2867,(R (R Z6795 u68 68) u92 92),Z2867,Z2867⟩⟩,⟨⟨Z360,Z4243,Z360,Z360⟩,⟨(R u93 Z1489 93),Z5307,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2330 45),(R (R Z5964 u68 68) u74 74),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3037,(R Z6982 u92 92),Z3037,Z3037⟩⟩,⟨⟨Z883,Z4541,Z883,Z883⟩,⟨Z1763,Z5443,Z1763,Z1763⟩,⟨(R u49 Z2526 49),(R Z6260 u75 75),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3321,(R Z7310 u75 75),Z3321,Z3321⟩⟩,⟨⟨(R Z1116 u24 24),Z4806,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1971,(R (R Z5596 u62 62) u126 126),Z1971,Z1971⟩,⟨Z2674,Z6596,Z2674,Z2674⟩,⟨Z3531,(R Z7611 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3842,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1354 u74 74) u92 92),Z5219,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u108 Z2218 108),(R (R Z5772 u62 62) u126 126),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u88 Z2884 88),(R (R Z6835 u68 68) u92 92),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u14 Z465 14),Z4304,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5349,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2411 109),(R Z6016 u68 68),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3067,(R Z7054 u75 75),Z3067,Z3067⟩⟩,⟨⟨Z936,Z4611,Z936,Z936⟩,⟨Z1821,(R (R Z5479 u62 62) u126 126),Z1821,Z1821⟩,⟨(R u113 Z2558 113),(R Z6400 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3372,(R Z7362 u75 75),Z3372,Z3372⟩⟩,⟨⟨Z1160,Z4834,Z1160,Z1160⟩,⟨(R u103 Z2024 103),(R (R Z5645 u62 62) u126 126),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2746,Z6660,Z2746,Z2746⟩,⟨Z3613,(R Z7709 u92 92),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3618,(R Z7724 u92 92),(R u1 Z9 1)⟩,⟨(R (R Z1173 u24 24) u31 31),Z4840,(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,⟨(R u103 Z2029 103),Z5654,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2763,(R Z6672 u64 64),Z2763,Z2763⟩⟩,⟨⟨(R u14 Z249 14),Z3855,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R (R Z1359 u74 74) u92 92),Z5228,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u108 Z2269 108),Z5780,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u49 Z2895 49),(R Z6842 u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z483 u12 12),Z4314,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R Z1552 u78 78) u126 126),Z5356,(R (R Z1552 u78 78) u126 126),(R (R Z1552 u78 78) u126 126)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6028 u64 64) u68 68),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3080,(R Z7060 u75 75),Z3080,Z3080⟩⟩,⟨⟨Z959,(R (R Z4666 u62 62) u126 126),Z959,Z959⟩,⟨Z1830,Z5493,Z1830,Z1830⟩,⟨(R u49 Z2579 49),Z6420,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3385,(R (R Z7369 u64 64) u75 75),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3670,(R Z7747 u64 64),(R u65 Z31 65)⟩,⟨(R u88 Z1233 88),Z4864,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨Z2056,Z5690,Z2056,Z2056⟩,⟨Z2794,(R (R Z6714 u68 68) u74 74),Z2794,Z2794⟩⟩,⟨⟨(R Z294 u78 78),Z3992,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1409 u75 75) u92 92),Z5259,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u108 (R u76 Z2286 76) 108),(R (R Z5814 u62 62) u126 126),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z2986,(R Z6869 u68 68),Z2986,Z2986⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4376,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5379,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u49 Z2490 49),(R Z6100 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z7118 u92 92),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨Z991,(R (R Z4715 u62 62) u126 126),Z991,Z991⟩,⟨(R Z1867 u68 68),(R (R Z5530 u62 62) u126 126),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2617 113),(R Z6516 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3451,(R Z7517 u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3761,(R Z7786 u64 64),(R u65 Z71 65)⟩,⟨(R u88 Z1249 88),(R (R Z4896 u62 62) u126 126),(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R u45 Z2084 45),Z5719,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2835,(R (R Z6755 u68 68) u74 74),Z2835,Z2835⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4044 u62 62) u126 126),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R Z1438 u12 12),(R (R Z5283 u62 62) u126 126),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u109 Z2318 109),(R (R Z5864 u62 62) u126 126),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3016,(R Z6922 u75 75),Z3016,Z3016⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4502,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1749,Z5412,Z1749,Z1749⟩,⟨(R u113 Z2514 113),(R Z6200 u74 74),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3308,(R (R Z7240 u74 74) u92 92),Z3308,Z3308⟩⟩,⟨⟨Z1042,Z4789,Z1042,Z1042⟩,⟨Z1947,Z5578,Z1947,Z1947⟩,⟨Z2653,Z6564,Z2653,Z2653⟩,⟨Z3495,(R Z7560 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3814,(R Z7842 u64 64),(R (R Z139 u68 68) u75 75)⟩,⟨Z1304,(R (R Z5206 u62 62) u126 126),Z1304,Z1304⟩,⟨(R u108 Z2176 108),(R (R Z5745 u62 62) u126 126),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u88 Z2873 88),(R (R Z6805 u64 64) u68 68),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4252,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1494 93),Z5330,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2357 109),(R Z5980 u68 68),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3044,Z6993,Z3044,Z3044⟩⟩,⟨⟨Z920,Z4550,Z920,Z920⟩,⟨Z1789,Z5455,Z1789,Z1789⟩,⟨(R u49 Z2531 49),(R Z6284 u75 75),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3328,(R Z7323 u75 75),Z3328,Z3328⟩⟩,⟨⟨(R u88 Z1122 88),Z4817,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1976,Z5603,Z1976,Z1976⟩,⟨Z2679,Z6610,Z2679,Z2679⟩,⟨Z3566,(R Z7629 u64 64),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,(R (R Z7729 u64 64) u92 92),(R u1 Z18 1)⟩,⟨(R u88 Z1181 88),(R (R Z4847 u62 62) u126 126),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2043,Z5660,Z2043,Z2043⟩,⟨Z2773,Z6682,Z2773,Z2773⟩⟩,⟨⟨(R u14 Z262 14),Z3866,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1369,Z5237,Z1369,Z1369⟩,⟨(R u108 Z2273 108),(R (R Z5786 u62 62) u126 126),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u113 Z2933 113),(R Z6846 u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z530,Z4332,Z530,Z530⟩,⟨(R u93 Z1590 93),(R (R Z5361 u62 62) u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z6060 u92 92),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3089,(R Z7065 u75 75),Z3089,Z3089⟩⟩,⟨⟨Z970,Z4682,Z970,Z970⟩,⟨(R Z1839 u44 44),(R (R Z5501 u62 62) u126 126),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2589 49),Z6432,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3395,(R Z7375 u75 75),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3708,Z7759,(R u1 Z36 1)⟩,⟨(R u88 Z1237 88),Z4870,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R u103 Z2060 103),(R (R Z5700 u62 62) u126 126),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R Z2813 u39 39),(R Z6723 u68 68),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R Z298 u78 78),Z4015,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1414,Z5265,Z1414,Z1414⟩,⟨(R u45 Z2297 45),(R (R Z5845 u62 62) u126 126),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2993 u126 126),(R Z6876 u68 68),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z724,(R (R Z4413 u62 62) u126 126),Z724,Z724⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5384,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2498 49),Z6132,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3243,(R (R Z7127 u64 64) u92 92),Z3243,Z3243⟩⟩,⟨⟨Z998,(R (R Z4724 u62 62) u126 126),Z998,Z998⟩,⟨(R Z1894 u39 39),Z5537,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2639,(R (R Z6530 u64 64) u92 92),Z2639,Z2639⟩,⟨Z3456,Z7526,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3765,(R Z7796 u64 64),(R u1 Z90 1)⟩,⟨(R u88 Z1253 88),(R (R Z4901 u62 62) u126 126),(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨(R u109 Z2116 109),(R (R Z5723 u62 62) u126 126),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2846,(R (R Z6766 u68 68) u75 75),Z2846,Z2846⟩⟩,⟨⟨(R u103 Z344 103),Z4190,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1477 29),(R (R Z5296 u62 62) u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),(R (R Z5871 u62 62) u126 126),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3029,Z6953,Z3029,Z3029⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4516,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1756,(R (R Z5429 u62 62) u126 126),Z1756,Z1756⟩,⟨(R u113 Z2518 113),(R Z6216 u74 74),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3314 u126 126),(R Z7259 u74 74),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨(R u93 Z1070 93),Z4795,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1961,(R (R Z5584 u62 62) u126 126),Z1961,Z1961⟩,⟨Z2663,Z6572,Z2663,Z2663⟩,⟨Z3501,(R Z7582 u92 92),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3823,(R Z7852 u64 64),(R Z162 u12 12)⟩,⟨Z1321,Z5211,Z1321,Z1321⟩,⟨Z2205,Z5749,Z2205,Z2205⟩,⟨Z2877,(R Z6813 u68 68),Z2877,Z2877⟩⟩,⟨⟨(R u80 Z388 80),Z4278,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u93 Z1498 93),(R (R Z5338 u62 62) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2383 45),(R Z5996 u68 68),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3049,Z7011,Z3049,Z3049⟩⟩,⟨⟨Z926,(R (R Z4582 u62 62) u126 126),Z926,Z926⟩,⟨(R u103 Z1798 103),Z5461,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2551 113),Z6352,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3339,(R (R Z7345 u75 75) u92 92),Z3339,Z3339⟩⟩,⟨⟨(R u88 Z1134 88),Z4823,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u103 Z2009 103),Z5611,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u113 Z2708 113),Z6622,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3581,(R Z7692 u92 92),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,Z7735,(R u65 Z22 65)⟩,⟨Z1186,Z4852,Z1186,Z1186⟩,⟨Z2047,Z5668,Z2047,Z2047⟩,⟨(R Z2782 u126 126),(R Z6688 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u14 Z267 14),Z3881,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1380,Z5243,Z1380,Z1380⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5803,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z2949,(R Z6853 u68 68),Z2949,Z2949⟩⟩,⟨⟨(R Z534 u12 12),Z4354,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1594 93),Z5367,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6070,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7084 u92 92),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z980,(R (R Z4687 u62 62) u126 126),Z980,Z980⟩,⟨Z1847,(R (R Z5506 u62 62) u126 126),Z1847,Z1847⟩,⟨(R u113 Z2603 113),(R Z6446 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3417,(R (R Z7396 u64 64) u75 75),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3719,(R Z7768 u64 64),(R u1 Z40 1)⟩,⟨(R u88 Z1241 88),Z4875,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u103 Z2065 103),(R (R Z5705 u62 62) u126 126),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u103 Z2821 103),(R (R Z6730 u64 64) u68 68),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z305,Z4028,Z305,Z305⟩,⟨Z1420,Z5271,Z1420,Z1420⟩,⟨(R u45 Z2302 45),Z5849,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z2997 u126 126),(R (R Z6883 u64 64) u68 68),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R (R Z750 u13 13) u31 31),Z4425,(R (R Z750 u13 13) u31 31),(R (R Z750 u13 13) u31 31)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5389,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2506 113),Z6150,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3260,(R Z7151 u64 64),Z3260,Z3260⟩⟩,⟨⟨Z1005,(R (R Z4732 u62 62) u126 126),Z1005,Z1005⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5549 u62 62) u126 126),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2645,Z6538,Z2645,Z2645⟩,⟨Z3463,Z7540,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3794,(R Z7807 u64 64),(R u1 Z100 1)⟩,⟨(R u29 Z1267 29),Z5194,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2133,Z5735,Z2133,Z2133⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z6773 u68 68) u75 75),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z353,Z4220,Z353,Z353⟩,⟨(R u93 Z1486 93),Z5302,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),(R Z5956 u68 68),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3033,(R Z6960 u92 92),Z3033,Z3033⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4534,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1760,Z5440,Z1760,Z1760⟩,⟨(R u49 Z2523 49),(R Z6244 u75 75),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3318,(R Z7285 u74 74),Z3318,Z3318⟩⟩,⟨⟨Z1091,Z4802,Z1091,Z1091⟩,⟨Z1965,Z5592,Z1965,Z1965⟩,⟨Z2670,Z6584,Z2670,Z2670⟩,⟨Z3510,Z7607,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3829,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1330,Z5216,Z1330,Z1330⟩,⟨(R Z2211 u44 44),Z5757,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u88 Z2881 88),(R (R Z6831 u68 68) u92 92),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u88 (R u80 Z399 80) 88),Z4294,(R u88 (R u80 Z399 80) 88),(R u88 (R u80 Z399 80) 88)⟩,⟨(R u29 Z1502 29),Z5342,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2395 45),(R Z6008 u68 68),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3054,Z7029,Z3054,Z3054⟩⟩,⟨⟨Z932,Z4602,Z932,Z932⟩,⟨Z1815,(R (R Z5471 u62 62) u126 126),Z1815,Z1815⟩,⟨(R u113 Z2555 113),Z6380,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3355,(R Z7356 u75 75),Z3355,Z3355⟩⟩,⟨⟨Z1140,Z4827,Z1140,Z1140⟩,⟨(R u103 Z2016 103),Z5638,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2734,Z6654,Z2734,Z2734⟩,⟨Z3589,(R Z7702 u92 92),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3647,Z7742,(R u65 Z26 65)⟩,⟨(R u88 Z1229 88),(R (R Z4857 u62 62) u126 126),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R Z2051 u39 39),Z5677,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R Z2786 u126 126),Z6704,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z283,Z3885,Z283,Z283⟩,⟨Z1401,Z5247,Z1401,Z1401⟩,⟨(R u108 Z2282 108),(R (R Z5809 u62 62) u126 126),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z2970,(R Z6858 u68 68),Z2970,Z2970⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4364 u62 62) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R Z1628 u24 24) u31 31) u64 64),Z5373,(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R (R Z1628 u24 24) u31 31) u64 64)⟩,⟨(R u108 Z2478 108),Z6082,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7096 u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z985,(R (R Z4702 u62 62) u126 126),Z985,Z985⟩,⟨(R u108 Z1855 108),Z5516,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2613 113),(R Z6504 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3425,(R Z7500 u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,Z7774,(R u1 Z44 1)⟩,⟨(R u88 Z1245 88),(R (R Z4887 u62 62) u126 126),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2072,Z5714,Z2072,Z2072⟩,⟨Z2828,(R Z6742 u68 68),Z2828,Z2828⟩⟩,⟨⟨(R Z322 u39 39),Z4040,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1428,Z5278,Z1428,Z1428⟩,⟨(R u109 Z2314 109),(R (R Z5858 u62 62) u126 126),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3005,(R Z6907 u74 74),Z3005,Z3005⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z4464 u62 62) u126 126),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1723,Z5408,Z1723,Z1723⟩,⟨(R u113 Z2510 113),(R (R Z6172 u74 74) u75 75),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3296,(R Z7171 u64 64),Z3296,Z3296⟩⟩,⟨⟨Z1019,Z4775,Z1019,Z1019⟩,⟨Z1937,Z5558,Z1937,Z1937⟩,⟨Z2649,Z6550,Z2649,Z2649⟩,⟨Z3488,Z7544,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3801,(R Z7816 u64 64),(R u1 Z104 1)⟩,⟨(R u93 Z1287 93),Z5199,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2159 u44 44),Z5740,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2868,(R Z6796 u68 68),Z2868,Z2868⟩⟩,⟨⟨Z366,(R (R Z4245 u62 62) u126 126),Z366,Z366⟩,⟨(R u93 Z1490 93),(R (R Z5308 u62 62) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),(R (R Z5968 u68 68) u75 75),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3038,(R Z6984 u92 92),Z3038,Z3038⟩⟩,⟨⟨Z894,(R (R Z4545 u62 62) u126 126),Z894,Z894⟩,⟨Z1765,Z5444,Z1765,Z1765⟩,⟨(R u49 Z2527 49),(R Z6272 u75 75),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3323,(R Z7311 u75 75),Z3323,Z3323⟩⟩,⟨⟨(R Z1117 u24 24),Z4808,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1972,Z5598,Z1972,Z1972⟩,⟨Z2675,(R Z6598 u64 64),Z2675,Z2675⟩,⟨Z3533,Z7618,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3845,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1355 u92 92),(R (R Z5220 u62 62) u126 126),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u108 Z2220 108),Z5773,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u88 Z2885 88),(R (R Z6836 u68 68) u92 92),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u14 Z466 14),(R (R Z4306 u62 62) u126 126),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5350 u62 62) u126 126),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6020 u68 68),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R (R Z3073 u44 44) u64 64),(R Z7055 u75 75),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨Z941,(R (R Z4614 u62 62) u126 126),Z941,Z941⟩,⟨Z1822,Z5480,Z1822,Z1822⟩,⟨Z2575,(R Z6406 u92 92),Z2575,Z2575⟩,⟨Z3373,(R Z7364 u75 75),Z3373,Z3373⟩⟩,⟨⟨Z1167,Z4835,Z1167,Z1167⟩,⟨(R u103 Z2025 103),Z5646,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2747,Z6664,Z2747,Z2747⟩,⟨Z3614,(R (R Z7711 u64 64) u92 92),Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30058 ok30058)
