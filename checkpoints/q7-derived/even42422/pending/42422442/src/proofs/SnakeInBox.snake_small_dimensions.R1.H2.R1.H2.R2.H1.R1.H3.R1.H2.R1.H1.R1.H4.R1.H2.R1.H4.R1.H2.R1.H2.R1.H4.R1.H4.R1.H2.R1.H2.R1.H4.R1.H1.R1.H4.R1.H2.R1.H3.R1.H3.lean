import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s38715 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224555201) (lf 936831191234314262) (lf 57349)) (node (lf 127005875364007) (lf 810743601377476654) (lf 127005875364007) (lf 127005875364007)) (node (lf 15369609413) (lf 7379472340983537303592) (lf 15369609413) (lf 15369609413)) (node (lf 7852564549) (lf 1130493676490096662) (lf 7852564549) (lf 7852564549))) (node (node (lf 109960357789828) (lf 3391797) (lf 140753058463800) (lf 109960357789828)) (node (lf 1062952877763674276) (lf 1144046255204073539) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306960629957) (lf 8855337969871575646252) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792429645) (lf 107762541953080) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 29139004465157) (lf 3162479) (lf 29139004465157) (lf 29139004465157)) (node (lf 1098981675319574692) (lf 105565196386356) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 103367511432038939215151126) (lf 7527172407557188288576) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303419363561) (lf 1071986461069115419) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10551816850382935736334) (lf 734173611149213724) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 9224227824150015983770) (lf 8855220867485170778140) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826911) (lf 1130494775330652172) (lf 1826911) (lf 1826911)) (node (lf 9372058511608756486326) (lf 666609714423037964) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1335435) (lf 3547567) (lf 7674593222366639472676) (lf 1335435)) (node (lf 57727112241161) (lf 1080962874132160564) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166948361) (lf 7379508369780556333096) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986815079) (lf 1130534358420930582) (lf 7986815079) (lf 7986815079))) (node (node (lf 42333143932939) (lf 3547567) (lf 8707908145663846449220) (lf 42333143932939)) (node (lf 855780147877691534) (lf 139648446742556) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1826959) (lf 7896026214343152943150) (lf 1826959) (lf 1826959)) (node (lf 132507057627309) (lf 936856485035114564) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 30238650327047) (lf 3187075) (lf 30238650327047) (lf 30238650327047)) (node (lf 93696104730989123407855638) (lf 109964048269376) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288983) (lf 9298239987019668127816) (lf 6510288983) (lf 6510288983)) (node (lf 16443662547) (lf 5534689829625983565832) (lf 16443662547) (lf 16443662547))) (node (node (lf 123158188507292) (lf 1144000075715338268) (lf 123158188507292) (lf 123158188507292)) (node (lf 12685058221) (lf 9371864809538799108124) (lf 12685058221) (lf 12685058221)) (node (lf 17114587295) (lf 1130538755796418572) (lf 17114587295) (lf 17114587295)) (node (lf 2056315) (lf 8707836057283482812428) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11074084997) (lf 3424537) (lf 9076734923155465437220) (lf 11074084997)) (node (lf 127554691580068) (lf 900825483422752832) (lf 127554691580068) (lf 127554691580068)) (node (lf 119311039013061) (lf 7896107275837910876200) (lf 119311039013061) (lf 119311039013061)) (node (lf 13282160193960349040712) (lf 1044925283906158628) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7527046286980775231620) (lf 3408215) (lf 9076861048134287851600) (lf 7527046286980775231620)) (node (lf 11216124835161132335144) (lf 98967321215016) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 132505178579145) (lf 9298239972726016966702) (lf 132505178579145) (lf 132505178579145)) (node (lf 13503521126143666995246) (lf 972891879123910736) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 3825393685) (lf 10469531676) (lf 3825393685) (lf 3825393685)) (node (lf 35737953558581) (lf 138552156323916) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827037) (lf 698140414741495816) (lf 1827037) (lf 1827037)) (node (lf 16980549875) (lf 8707601867903835865096) (lf 16980549875) (lf 16980549875))) (node (node (lf 88255274414891845003001860) (lf 1134993975838007326) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341871) (lf 8855220868584682405918) (lf 8523341871) (lf 8523341871)) (node (lf 17248821457) (lf 1044920335231418382) (lf 17248821457) (lf 17248821457)) (node (lf 141304224653533) (lf 675621311724306452) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 10134560903) (lf 3309861) (lf 9076861025044543668262) (lf 10134560903)) (node (lf 1417261) (lf 1135017065582231619) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 7084360466799689891884) (lf 44535388921869) (lf 44535388921869)) (node (lf 8855486620552901755048) (lf 936839992360697894) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1543675923) (lf 3162467) (lf 1153055660864077932) (lf 1543675923)) (node (lf 31339638579221) (lf 117659287601196) (lf 31339638579221) (lf 31339638579221)) (node (lf 16443482329) (lf 8855355988668131672116) (lf 16443482329) (lf 16443482329)) (node (lf 17114718383) (lf 1062968269717995608) (lf 17114718383) (lf 17114718383))) (node (node (lf 221195) (lf 13422362659) (lf 221195) (lf 221195)) (node (lf 94905178124558540946620442) (lf 9297870667660967264284) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321741) (lf 1062934733338279944) (lf 6510321741) (lf 6510321741)) (node (lf 69826975031351) (lf 8560172030501967134728) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1368103) (lf 783720904101576748) (lf 1368103) (lf 1368103)) (node (lf 17248559295) (lf 8855301933377975222302) (lf 17248559295) (lf 17248559295)) (node (lf 1876131) (lf 137998641856532) (lf 1876131) (lf 1876131)) (node (lf 9408965512754617893054) (lf 7969876226739257507860) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 548871) (lf 141303419248833) (lf 140747555143702) (lf 548871)) (node (lf 8486322021408760414342) (lf 900815593925050414) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1892553) (lf 6641611585233067819048) (lf 1892553) (lf 1892553)) (node (lf 16443580645) (lf 137998776074262) (lf 16443580645) (lf 16443580645))) (node (node (lf 109962438189188) (lf 3424567) (lf 140753461166136) (lf 109962438189188)) (node (lf 1062952877763625100) (lf 92369446043676) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854109071898132620) (lf 9298077842039919706156) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110016382146554406048989228) (lf 118757658394680) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12147925139) (lf 3342703) (lf 12147925139) (lf 12147925139)) (node (lf 1098981675319459988) (lf 123157382692916) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14967054551) (lf 9371846814931498893376) (lf 14967054551) (lf 14967054551)) (node (lf 132507057856721) (lf 1130537662727225452) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10671546511) (lf 774704902311346204) (lf 10671546511) (lf 10671546511)) (node (lf 4362575901) (lf 7527082315773431414812) (lf 4362575901) (lf 4362575901)) (node (lf 8523604055) (lf 936833944040112140) (lf 8523604055) (lf 8523604055)) (node (lf 17249001689) (lf 8559955859918876213260) (lf 17249001689) (lf 17249001689)))) (node (node (node (lf 872488965) (lf 3227913) (lf 936838887815708708) (lf 872488965)) (node (lf 31338833158153) (lf 1144013269854871604) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874249) (lf 9297969753449839362088) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798631) (lf 140747891458070) (lf 7986798631) (lf 7986798631))) (node (node (lf 9887797121270128132100) (lf 3260741) (lf 8560262142076933308496) (lf 9887797121270128132100)) (node (lf 1071961176664227982) (lf 98966650126366) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750395977) (lf 7527136368864564609070) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127393965) (lf 1044942876092203076) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118209782145171) (lf 3416479) (lf 118209782145171) (lf 118209782145171)) (node (lf 135801968418983) (lf 131954281152576) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564384969) (lf 9371909871923351961676) (lf 14564384969) (lf 14564384969)) (node (lf 16309182643) (lf 7969660047360073564168) (lf 16309182643) (lf 16309182643))) (node (node (lf 303139) (lf 783713201077731358) (lf 303139) (lf 303139)) (node (lf 16980091053) (lf 9371702681051725103134) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457348696) (lf 1130485979371716622) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2089211) (lf 7674512145478718750734) (lf 2089211) (lf 2089211)))) (node (node (node (lf 13221601413) (lf 3473693) (lf 8781695104366632828964) (lf 13221601413)) (node (lf 127554691563656) (lf 963875879145463872) (lf 127554691563656) (lf 127554691563656)) (node (lf 128106595131529) (lf 9371846801737359360040) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282160193960348811304) (lf 1071946881670430756) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1215988393071165446) (lf 3359067) (lf 9003056061838852423768) (lf 1215988393071165446)) (node (lf 1466419) (lf 112161460944936) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 8264961099116549947444) (lf 1728595) (lf 1728595)) (node (lf 140203907735783) (lf 1062963871671484496) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5973155863) (lf 11544059948) (lf 5973155863) (lf 5973155863)) (node (lf 4362543159) (lf 138552827412566) (lf 4362543159) (lf 4362543159)) (node (lf 1810587) (lf 747682759421771784) (lf 1810587) (lf 1810587)) (node (lf 16980549813) (lf 8560036922513145774088) (lf 16980549813) (lf 16980549813))) (node (node (lf 125905692598437) (lf 783718705078321192) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575583) (lf 7379508364282998194206) (lf 12953575583) (lf 12953575583)) (node (lf 942181) (lf 1071941932995690510) (lf 942181) (lf 942181)) (node (lf 9445872513899808129212) (lf 1153003977911222292) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11208351879) (lf 3227943) (lf 936856480001851448) (lf 11208351879)) (node (lf 59926403964965) (lf 1080976068271767587) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551661581) (lf 8264952087519248678956) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 1044926383417786406) (lf 15906726091) (lf 15906726091))) (node (node (lf 5570224147) (lf 3309923) (lf 5570224147) (lf 5570224147)) (node (lf 64325255864357) (lf 139649520484396) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443482309) (lf 7379562420672666271798) (lf 16443482309) (lf 16443482309)) (node (lf 62129856946257) (lf 1130537661385048152) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1269899) (lf 14362001443) (lf 1269899) (lf 1269899)) (node (lf 1548443) (lf 7379454319987958022172) (lf 1548443) (lf 1548443)) (node (lf 6241755165) (lf 1098963530357309448) (lf 6241755165) (lf 6241755165)) (node (lf 16577880247) (lf 8560226073697495678984) (lf 16577880247) (lf 16577880247))) (node (node (lf 56628540203047) (lf 810742495423397932) (lf 56628540203047) (lf 56628540203047)) (node (lf 614467) (lf 8855337962174994251806) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 1130517865612050452) (lf 1990891) (lf 1990891)) (node (lf 141304359002305) (lf 1153029266679037972) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1106053) (lf 3195139) (lf 1153035863883120662) (lf 1106053)) (node (lf 31338833174565) (lf 1135002771931029550) (lf 31338833174565) (lf 31338833174565)) (node (lf 1761415) (lf 7527055300772736909352) (lf 1761415) (lf 1761415)) (node (lf 15906676933) (lf 1130517865746268182) (lf 15906676933) (lf 15906676933))) (node (node (lf 2885804043) (lf 3506491) (lf 8707800059272789360708) (lf 2885804043)) (node (lf 3154436111) (lf 100066027552796) (lf 3154436111) (lf 3154436111)) (node (lf 16040730827) (lf 9298239971626505338924) (lf 16040730827) (lf 16040730827)) (node (lf 139104127639757) (lf 129752774836280) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12147925125) (lf 3228021) (lf 12147925125) (lf 12147925125)) (node (lf 31339772698647) (lf 105565330604086) (lf 31339772698647) (lf 31339772698647)) (node (lf 16577650899) (lf 9371864829330008408128) (lf 16577650899) (lf 16577650899)) (node (lf 1085498367919587536) (lf 1130537662861443182) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 8191210140077751713934) (lf 900805692213452828) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389107765) (lf 7527136358968959959068) (lf 8389107765) (lf 8389107765)) (node (lf 1843423) (lf 1044920335097200652) (lf 1843423) (lf 1843423)) (node (lf 16443580633) (lf 738667308461096972) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 1409392645) (lf 3195149) (lf 140748494667812) (lf 1409392645)) (node (lf 7046897705) (lf 900819985864613942) (lf 7046897705) (lf 7046897705)) (node (lf 15638012101) (lf 7896026211044618059816) (lf 15638012101) (lf 15638012101)) (node (lf 15638257831) (lf 90170355810340) (lf 15638257831) (lf 15638257831))) (node (node (lf 95118293049477) (lf 3375437) (lf 1153040265822011472) (lf 95118293049477)) (node (lf 7583686701) (lf 112160789856286) (lf 7583686701) (lf 7583686701)) (node (lf 1513271052884082760) (lf 8855337970971087274030) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 9298240007368015970476) (lf 1071964473856475204) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 118209782145159) (lf 3359103) (lf 118209782145159) (lf 118209782145159)) (node (lf 135802505322647) (lf 117661166649416) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101272265) (lf 9298240000213807661152) (lf 15101272265) (lf 15101272265)) (node (lf 68727329300533) (lf 7674521149379438624776) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1351843) (lf 864777994370547742) (lf 1351843) (lf 1351843)) (node (lf 4362592311) (lf 7527046288075924013086) (lf 4362592311) (lf 4362592311)) (node (lf 141302345490641) (lf 85221681070094) (lf 141302345490641) (lf 141302345490641)) (node (lf 68727329366109) (lf 1153011674090078222) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1105927) (lf 3408159) (lf 1153052357497307172) (lf 1105927)) (node (lf 7181033515) (lf 1135012670153392192) (lf 7181033515) (lf 7181033515)) (node (lf 12175328511995280900106) (lf 8855401018067335692328) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16175145189) (lf 1130538757407031332) (lf 16175145189) (lf 16175145189))) (node (node (lf 10671480971) (lf 3539291) (lf 1153052360986968152) (lf 10671480971)) (node (lf 12282405043) (lf 138549740404776) (lf 12282405043) (lf 12282405043)) (node (lf 1728659) (lf 7527136372163099492404) (lf 1728659) (lf 1728659)) (node (lf 140203907735727) (lf 1098992668690514000) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5973155849) (lf 11677491246) (lf 5973155849) (lf 5973155849)) (node (lf 3825639465) (lf 139653010145376) (lf 3825639465) (lf 3825639465)) (node (lf 1826971) (lf 882790748243132424) (lf 1826971) (lf 1826971)) (node (lf 16980549861) (lf 936823494652919816) (lf 16980549861) (lf 16980549861))) (node (node (lf 99517413499013) (lf 864783498371137576) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325175) (lf 7379517371482252951582) (lf 17114325175) (lf 17114325175)) (node (lf 942187) (lf 1130538755930636302) (lf 942187) (lf 942187)) (node (lf 14093884496544902398014) (lf 8560027921910960783380) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1368199) (lf 3162411) (lf 972891874627551288) (lf 1368199)) (node (lf 59926403915789) (lf 1144026466477916236) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082885) (lf 7527091331768779194412) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224444023324234301610) (lf 1071947981182058534) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013723795) (lf 3228009) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337380) (lf 109962840309806) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 990910679371776148) (lf 7896107283534492270646) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 7584211025) (lf 1062977065811017832) (lf 7584211025) (lf 7584211025))) (node (node (lf 10478164998020038606860) (lf 15033720928) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564827) (lf 6715389547731715719196) (lf 1564827) (lf 1564827)) (node (lf 16980386013) (lf 140747891343368) (lf 16980386013) (lf 16980386013)) (node (lf 16577781975) (lf 8707836055084459556872) (lf 16577781975) (lf 16577781975))) (node (node (lf 88859811120682653817520134) (lf 918828887084204067) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11953832472922519257092) (lf 9298077834343338311710) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1876069) (lf 1130531059751780372) (lf 1876069) (lf 1876069)) (node (lf 141304358904033) (lf 1153035863748902932) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 1153051257046138902) (lf 1138823)) (node (lf 2751782921) (lf 864790088998453300) (lf 2751782921) (lf 2751782921)) (node (lf 48933703852101) (lf 9297942731852075089960) (lf 48933703852101) (lf 48933703852101)) (node (lf 15369543845) (lf 1130531059885998102) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624270987) (lf 3408193) (lf 8560262135479863541828) (lf 13624270987)) (node (lf 61026049777679) (lf 117658213859356) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712271) (lf 7896017207143898185774) (lf 1712271) (lf 1712271)) (node (lf 132507057823949) (lf 138005084799032) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3691241495) (lf 3252619) (lf 3691241495) (lf 3691241495)) (node (lf 65425170161703) (lf 123157516910646) (lf 65425170161703) (lf 65425170161703)) (node (lf 16577650839) (lf 7896125307828606435400) (lf 16577650839) (lf 16577650839)) (node (lf 1990771) (lf 1130538762775740532) (lf 1990771) (lf 1990771))) (node (node (lf 15101075613) (lf 1080949679992627228) (lf 15101075613) (lf 15101075613)) (node (lf 12953559221) (lf 9371846795140289593372) (lf 12953559221) (lf 12953559221)) (node (lf 17114587351) (lf 1071941932861472780) (lf 17114587351) (lf 17114587351)) (node (lf 140753999134936) (lf 1098955282677432332) (lf 140753999134936) (lf 140753999134936)))) (node (node (node (lf 4630683653) (lf 3244303) (lf 8560226089090658467876) (lf 4630683653)) (node (lf 128104447402149) (lf 1135007172595253302) (lf 128104447402149) (lf 128104447402149)) (node (lf 14027399305) (lf 9371765736944066543656) (lf 14027399305) (lf 14027399305)) (node (lf 2023655) (lf 936838892849070116) (lf 2023655) (lf 2023655))) (node (node (lf 774704907278172292) (lf 3244369) (lf 9076843033735778336848) (lf 774704907278172292)) (node (lf 4362444841) (lf 138549069316126) (lf 4362444841) (lf 4362444841)) (node (lf 15101206729) (lf 9298077843139431333934) (lf 15101206729) (lf 15101206729)) (node (lf 69826572574827) (lf 1107993270875504708) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 963870385950048390) (lf 3506559) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1107989974220161174) (lf 139651399532616) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 778333) (lf 698136016694919176) (lf 778333) (lf 778333)) (node (lf 1675407238955302964) (lf 6125057697579801018376) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 1351717) (lf 963857187447791646) (lf 1351717) (lf 1351717)) (node (lf 4228309039) (lf 9371720695450234617886) (lf 4228309039) (lf 4228309039)) (node (lf 15101305041) (lf 936833944174329870) (lf 15101305041) (lf 15101305041)) (node (lf 14020088513050675216444) (lf 1153040261392826382) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1543626759) (lf 3178789) (lf 8707800042780114944038) (lf 1543626759)) (node (lf 15772000427) (lf 918844280247222339) (lf 15772000427) (lf 15772000427)) (node (lf 1925323) (lf 6715398563727063498796) (lf 1925323) (lf 1925323)) (node (lf 16175145161) (lf 91269867438118) (lf 16175145161) (lf 16175145161))) (node (node (lf 11745222791) (lf 3440993) (lf 9076861061328427384936) (lf 11745222791)) (node (lf 16308953267) (lf 100067101294636) (lf 16308953267) (lf 16308953267)) (node (lf 14564352197) (lf 8855337974269622157364) (lf 14564352197) (lf 14564352197)) (node (lf 16040943791) (lf 140751448268880) (lf 16040943791) (lf 16040943791))) (node (node (lf 1269787) (lf 12215148598) (lf 1269787) (lf 1269787)) (node (lf 516147) (lf 6420178592157042720796) (lf 516147) (lf 516147)) (node (lf 2056395) (lf 972862740790706184) (lf 2056395) (lf 2056395)) (node (lf 69826975260759) (lf 1098953083654176776) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 8412526040113757855906) (lf 1080956280485314600) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1581121) (lf 9297978755151535980574) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 1130493676355878932) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445881521099734106334) (lf 972858889278521364) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 9740205152082650513412) (lf 3211569) (lf 1044953867785797688) (lf 9740205152082650513412)) (node (lf 103915460010125) (lf 1135024762163740739) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301381) (lf 7527136367765052981292) (lf 121510062301381) (lf 121510062301381)) (node (lf 68726792478765) (lf 1107976778201088038) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1220629) (lf 3178861) (lf 1220629) (lf 1220629)) (node (lf 134702322573461) (lf 131953073193006) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098999269854576788) (lf 9298077847537477845046) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 7584161873) (lf 1130537662458789992) (lf 7584161873) (lf 7584161873))) (node (node (lf 8117414155484147122316) (lf 16912769148) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056371) (lf 6715398554930970476572) (lf 2056371) (lf 2056371)) (node (lf 1810589) (lf 698140415009931276) (lf 1810589) (lf 1810589)) (node (lf 135805995245751) (lf 9003074032256896827400) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 127005338443943) (lf 1080958479508570156) (lf 127005338443943) (lf 127005338443943)) (node (lf 13758963909) (lf 9372080983420424912926) (lf 13758963909) (lf 13758963909)) (node (lf 7047258149) (lf 1130534358286712852) (lf 7047258149) (lf 7047258149)) (node (lf 17249050849) (lf 7674584207470803320854) (lf 17249050849) (lf 17249050849)))))) (node (node (node (node (node (lf 90117) (lf 17248952545) (lf 972859988790149142) (lf 90117)) (node (lf 6715398561535624495238) (lf 819750800632234030) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13758931077) (lf 7527046293573482151976) (lf 13758931077) (lf 13758931077)) (node (lf 7852564517) (lf 747682760361295894) (lf 7852564517) (lf 7852564517))) (node (node (lf 900812293645844612) (lf 3424565) (lf 1099008059235991608) (lf 900812293645844612)) (node (lf 1062944631225090188) (lf 1144052854756982908) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886822541) (lf 9298059827641410191404) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792429613) (lf 138001863180344) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10182836931262867980292) (lf 3211631) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1098981675319574676) (lf 109963242962996) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 12618104422856315822102) (lf 7896107289032050409536) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 132507192074449) (lf 1071986464089030764) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10551960965571011592206) (lf 711654507528044572) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548349) (lf 9297942725255005323292) (lf 1548349) (lf 1548349)) (node (lf 6510338135) (lf 85221546852364) (lf 6510338135) (lf 6510338135)) (node (lf 17249001717) (lf 7231790286609372577804) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 1335443) (lf 3383707) (lf 8560036937906308562980) (lf 1335443)) (node (lf 3825541157) (lf 1135006073083625524) (lf 3825541157) (lf 3825541157)) (node (lf 57729259970569) (lf 7527082322370501181480) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 1130537656955863062) (lf 7047274535) (lf 7047274535))) (node (node (lf 42333143932933) (lf 3178821) (lf 9003056050843736145988) (lf 42333143932933)) (node (lf 1071961176664260774) (lf 92369580261406) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1958031) (lf 8855256906177794457646) (lf 1958031) (lf 1958031)) (node (lf 139104127590605) (lf 1130517868833275972) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 47832447049751) (lf 3219847) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104703966975552176150) (lf 112163071557696) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973401673) (lf 9372026963314640552008) (lf 5973401673) (lf 5973401673)) (node (lf 16443662515) (lf 6124985639985762959368) (lf 16443662515) (lf 16443662515))) (node (node (lf 15033958558) (lf 756694358199435294) (lf 15033958558) (lf 15033958558)) (node (lf 12685058205) (lf 9372080982320913285148) (lf 12685058205) (lf 12685058205)) (node (lf 1843297) (lf 140754333827084) (lf 1843297) (lf 1843297)) (node (lf 1024123) (lf 1153040261258608652) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13221568645) (lf 3375389) (lf 1153035864822644772) (lf 13221568645)) (node (lf 1044928033423917192) (lf 918839888039215168) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107132035269) (lf 8265042157312772997160) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282160193960349040680) (lf 1130531060825522212) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 918828892453707908) (lf 3424599) (lf 1153051260938453072) (lf 918828892453707908)) (node (lf 1369155862459154472) (lf 100066832859176) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 132506252353741) (lf 9372080992216517935150) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203907735787) (lf 1130522267685158992) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5972877333) (lf 10940039198) (lf 5972877333) (lf 5972877333)) (node (lf 31339772813353) (lf 139651667968076) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810643) (lf 1130485978969063432) (lf 1810643) (lf 1810643)) (node (lf 16443662517) (lf 1153011673687425032) (lf 16443662517) (lf 16443662517))) (node (node (lf 88255274414894044026257412) (lf 1144003926154002462) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341855) (lf 9297942726354516951070) (lf 8523341855) (lf 8523341855)) (node (lf 9445746397716005191888) (lf 1130531059349127182) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 9445872513900345131228) (lf 7674521155976508391444) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 11208302727) (lf 3326245) (lf 1153051258119880742) (lf 11208302727)) (node (lf 3020251173) (lf 963882476215304227) (lf 3020251173) (lf 3020251173)) (node (lf 59928820162629) (lf 7379508371979579588652) (lf 59928820162629) (lf 59928820162629)) (node (lf 1925227) (lf 1130517866820010022) (lf 1925227) (lf 1925227))) (node (node (lf 3422724115) (lf 3195235) (lf 1153056760375722092) (lf 3422724115)) (node (lf 64324987412517) (lf 123156845821996) (lf 64324987412517) (lf 64324987412517)) (node (lf 16443449541) (lf 9298077846437966217268) (lf 16443449541) (lf 16443449541)) (node (lf 9372026984762366017710) (lf 1130533263338471512) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1286299) (lf 13422362691) (lf 1286299) (lf 1286299)) (node (lf 1564861) (lf 9371657643955939688476) (lf 1564861) (lf 1564861)) (node (lf 8389402717) (lf 1130533257969762312) (lf 8389402717) (lf 8389402717)) (node (lf 13798700558169410289718) (lf 8707745983091911983112) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 30239724216359) (lf 783720897659125804) (lf 30239724216359) (lf 30239724216359)) (node (lf 17248559293) (lf 9298023791147809767454) (lf 17248559293) (lf 17248559293)) (node (lf 1925351) (lf 882790749048438804) (lf 1925351) (lf 1925351)) (node (lf 17249067261) (lf 8560172037099036901396) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 548875) (lf 9482770506746634698944) (lf 1153029266813255702) (lf 548875)) (node (lf 8486322024707295297670) (lf 900815587818102830) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646727) (lf 6715398561528040243240) (lf 1646727) (lf 1646727)) (node (lf 15638241477) (lf 882790749182656534) (lf 15638241477) (lf 15638241477))) (node (node (lf 1138699) (lf 3506487) (lf 140753863868472) (lf 1138699)) (node (lf 1433647) (lf 94568469331996) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 9371864818334892130348) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091627) (lf 138003205521464) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 99516339626117) (lf 3482023) (lf 99516339626117) (lf 99516339626117)) (node (lf 1499191) (lf 131953475846196) (lf 1499191) (lf 1499191)) (node (lf 16577667287) (lf 7896125303430559924288) (lf 16577667287) (lf 16577667287)) (node (lf 141303419347153) (lf 1108015261108060268) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12819095703) (lf 783715955829489692) (lf 12819095703) (lf 12819095703)) (node (lf 8389140541) (lf 8855247889082935050268) (lf 8389140541) (lf 8389140541)) (node (lf 6376054815) (lf 1130517865075179532) (lf 6376054815) (lf 6376054815)) (node (lf 16577798361) (lf 8707538819708075819020) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 1409359877) (lf 3293449) (lf 1044925280483213348) (lf 1409359877)) (node (lf 57728185999397) (lf 864791194952532022) (lf 57728185999397) (lf 57728185999397)) (node (lf 57730333745161) (lf 9371756729744811786280) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040927463) (lf 140754333909014) (lf 16040927463) (lf 16040927463))) (node (node (lf 95118293049483) (lf 3293509) (lf 8707836094666878156880) (lf 95118293049483)) (node (lf 8781505959233624260750) (lf 100066161770526) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843418185) (lf 8855301942174068244526) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298240007368016167116) (lf 1130531062973005892) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 100615985488007) (lf 3473789) (lf 100615985488007) (lf 100615985488007)) (node (lf 135801968418967) (lf 138551351017536) (lf 135801968418967) (lf 135801968418967)) (node (lf 1777879) (lf 9298239989218691383372) (lf 1777879) (lf 1777879)) (node (lf 9224480056519836713138) (lf 8707529810309797806088) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 319523) (lf 810737553727979550) (lf 319523) (lf 319523)) (node (lf 16980091037) (lf 6420241643651337650206) (lf 16980091037) (lf 16980091037)) (node (lf 1585320401457348688) (lf 738675560569667598) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2056435) (lf 8559955861018387841038) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11074183301) (lf 3490077) (lf 1153049058962374692) (lf 11074183301)) (node (lf 1400875) (lf 1008911880586788928) (lf 1400875) (lf 1400875)) (node (lf 119311039013001) (lf 8265060171711282511912) (lf 119311039013001) (lf 119311039013001)) (node (lf 13282160193960214593576) (lf 1130534359360454692) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1215997189164187654) (lf 3391835) (lf 1153049062452035672) (lf 1215997189164187654)) (node (lf 3691421747) (lf 117659019165736) (lf 3691421747) (lf 3691421747)) (node (lf 12470512451469747699730) (lf 8855256909476329340980) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16175194343) (lf 1130533262801600592) (lf 16175194343) (lf 16175194343))) (node (node (lf 3825377289) (lf 11543273516) (lf 3825377289) (lf 3825377289)) (node (lf 3825655849) (lf 139652339056726) (lf 3825655849) (lf 3825655849)) (node (lf 1827027) (lf 1130494775062216712) (lf 1827027) (lf 1827027)) (node (lf 2007269) (lf 8707610875103090622472) (lf 2007269) (lf 2007269))) (node (node (lf 99517145063557) (lf 810740302842593320) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114341567) (lf 7527082316872943042590) (lf 17114341567) (lf 17114341567)) (node (lf 827459) (lf 1130534357884059662) (lf 827459) (lf 827459)) (node (lf 9335178535360133824700) (lf 738671706507608084) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1171591) (lf 3260711) (lf 972885277557686328) (lf 1171591)) (node (lf 3020201997) (lf 1080976071694614604) (lf 3020201997) (lf 3020201997)) (node (lf 100344827939109294114947140) (lf 8855247897879028072492) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726059) (lf 1130531060959739942) (lf 15906726059) (lf 15906726059))) (node (node (lf 10134659219) (lf 3342691) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864341) (lf 98967723868206) (lf 64325255864341) (lf 64325255864341)) (node (lf 14832672917) (lf 7527136373262611120182) (lf 14832672917) (lf 14832672917)) (node (lf 7584211053) (lf 1130538760896692312) (lf 7584211053) (lf 7584211053))) (node (node (lf 1286173) (lf 14362632278) (lf 1286173) (lf 1286173)) (node (lf 2056381) (lf 7527028272577902870556) (lf 2056381) (lf 2056381)) (node (lf 8389369885) (lf 1130537656016338952) (lf 8389369885) (lf 8389369885)) (node (lf 17114783975) (lf 8707800026287440527368) (lf 17114783975) (lf 17114783975))) (node (node (lf 88858040197222780681601030) (lf 819749701120606252) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 680003) (lf 9298059819944828796958) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 972862741596012564) (lf 1925283) (lf 1925283)) (node (lf 17249067249) (lf 7969930269934786052116) (lf 17249067249) (lf 17249067249))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 1153040261929697302) (lf 1138821)) (node (lf 22542605918217) (lf 1144009973803499566) (lf 22542605918217) (lf 22542605918217)) (node (lf 1892487) (lf 7895990182247599030312) (lf 1892487) (lf 1892487)) (node (lf 15906676901) (lf 972862741730230294) (lf 15906676901) (lf 15906676901))) (node (node (lf 9597722763) (lf 3522875) (lf 9002947964452679057476) (lf 9597722763)) (node (lf 7449468967) (lf 105563585773596) (lf 7449468967) (lf 7449468967)) (node (lf 14027415695) (lf 9372080991117006307372) (lf 14027415695) (lf 14027415695)) (node (lf 139104127639725) (lf 138004547862584) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 810733704834072708) (lf 3277173) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 65424767508519) (lf 109963377180726) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430134423) (lf 8855401031261475225664) (lf 14430134423) (lf 14430134423)) (node (lf 1153054011731837136) (lf 1108016360619688046) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 12953313437) (lf 918823944650850332) (lf 12953313437) (lf 12953313437)) (node (lf 4094009373) (lf 8855301932278463594524) (lf 4094009373) (lf 4094009373)) (node (lf 17114603743) (lf 1130531059214909452) (lf 17114603743) (lf 17114603743)) (node (lf 17248887001) (lf 7674584201973245181964) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 2483134469) (lf 3244301) (lf 7674728330355460833316) (lf 2483134469)) (node (lf 7046766601) (lf 918834384642424867) (lf 7046766601) (lf 7046766601)) (node (lf 13490495625) (lf 8264961092519480180776) (lf 13490495625) (lf 13490495625)) (node (lf 16577847527) (lf 137999715598372) (lf 16577847527) (lf 16577847527))) (node (node (lf 112710479093893) (lf 3457357) (lf 8707908152260916215888) (lf 112710479093893)) (node (lf 4362461225) (lf 117658348077086) (lf 4362461225) (lf 4362461225)) (node (lf 14027432137) (lf 9298059828740921819182) (lf 14027432137) (lf 14027432137)) (node (lf 9298226494919463764140) (lf 1130534361507938372) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 819742003734659206) (lf 3383707) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135801968320663) (lf 123158724870216) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843417) (lf 138003205521435) (lf 1843417) (lf 1843417)) (node (lf 1675407238955417700) (lf 7969669054559328321544) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1368227) (lf 900806791725080606) (lf 1368227) (lf 1368227)) (node (lf 4362592303) (lf 7895981169550786134046) (lf 4362592303) (lf 4362592303)) (node (lf 15101321425) (lf 137998239203342) (lf 15101321425) (lf 15101321425)) (node (lf 68727329366077) (lf 1153012773601722382) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1006706695) (lf 3440927) (lf 1044926379994841126) (lf 1006706695)) (node (lf 90068884478223274941366282) (lf 1135012667535679552) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679563) (lf 8855446054063609479208) (lf 1679563) (lf 1679563)) (node (lf 132506789388457) (lf 140748494503963) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11745222795) (lf 3318163) (lf 1153055659521900632) (lf 11745222795)) (node (lf 12148170899) (lf 139649252048936) (lf 12148170899) (lf 12148170899)) (node (lf 16309215443) (lf 8855301945472603127860) (lf 16309215443) (lf 16309215443)) (node (lf 16175194287) (lf 1130537660848177232) (lf 16175194287) (lf 16175194287))) (node (node (lf 1261038683465875464) (lf 12080021539) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 4362543145) (lf 138554572243056) (lf 4362543145) (lf 4362543145)) (node (lf 1728715) (lf 1130511267736879112) (lf 1728715) (lf 1728715)) (node (lf 139104664461493) (lf 972852292208754696) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 125906229502117) (lf 918826688060915747) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819226783) (lf 7527091324072197799966) (lf 12819226783) (lf 12819226783)) (node (lf 876611) (lf 140747891392526) (lf 876611) (lf 876611)) (node (lf 14093884496544365527102) (lf 7231871355800711905300) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1122313) (lf 3195179) (lf 1062963868517138488) (lf 1122313)) (node (lf 90673421238057828838834188) (lf 1144026463994478659) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306155323595) (lf 7896026213243641315372) (lf 130306155323595) (lf 130306155323595)) (node (lf 1941613) (lf 1130534359494672422) (lf 1941613) (lf 1941613))) (node (node (lf 14161207443) (lf 3260777) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 112161863598126) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269854691476) (lf 8855337975369133785142) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 62129722695761) (lf 1130533264412213352) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10537312397) (lf 15033172035) (lf 10537312397) (lf 10537312397)) (node (lf 2056383) (lf 7379472334386467536924) (lf 2056383) (lf 2056383)) (node (lf 15101304989) (lf 140754333794312) (lf 15101304989) (lf 15101304989)) (node (lf 16577781943) (lf 1153040260990173192) (lf 16577781943) (lf 16577781943))) (node (node (lf 88859811120685952352403462) (lf 918828892922937388) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681079912863791333380) (lf 9371864810638310735902) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 1062934734143586324) (lf 7315726437) (lf 7315726437)) (node (lf 141304358904001) (lf 1153040261795479572) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1153055655092715542) (lf 1204359)) (node (lf 7046766631) (lf 918833285130780707) (lf 7046766631) (lf 7046766631)) (node (lf 57729796874309) (lf 9371729708147047514152) (lf 57729796874309) (lf 57729796874309)) (node (lf 9003074085041038983332) (lf 1062934734277804054) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7453250302387237781643) (lf 3440961) (lf 8707836088069808390212) (lf 7453250302387237781643)) (node (lf 131403384971431) (lf 123155772080156) (lf 131403384971431) (lf 131403384971431)) (node (lf 16040730767) (lf 8855247898978539700270) (lf 16040730767) (lf 16040730767)) (node (lf 132507057823917) (lf 138005219033144) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5838725143) (lf 3277175) (lf 5838725143) (lf 5838725143)) (node (lf 65424633159703) (lf 131953610063926) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571222) (lf 8855355999663247949896) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986913395) (lf 140753864188020) (lf 7986913395) (lf 7986913395))) (node (node (lf 12886196380) (lf 1134996726765027356) (lf 12886196380) (lf 12886196380)) (node (lf 12953559213) (lf 7896125283639350624284) (lf 12953559213) (lf 12953559213)) (node (lf 14967038111) (lf 1130534357749841932) (lf 14967038111) (lf 14967038111)) (node (lf 135256306680024) (lf 140746884055052) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 4630814725) (lf 3293455) (lf 8707800041680603316260) (lf 4630814725)) (node (lf 128104447402121) (lf 1135007169977540662) (lf 128104447402121) (lf 128104447402121)) (node (lf 15638143177) (lf 7379562412976084877352) (lf 15638143177) (lf 15638143177)) (node (lf 16577781927) (lf 1130517866685792292) (lf 16577781927) (lf 16577781927))) (node (node (lf 918820095354028164) (lf 3293521) (lf 1153049061915164752) (lf 918820095354028164)) (node (lf 7583670313) (lf 139648580960286) (lf 7583670313) (lf 7583670313)) (node (lf 16174948553) (lf 9371864819434403758126) (lf 16174948553) (lf 16174948553)) (node (lf 69826572574767) (lf 1130538759554515012) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 963870386419851398) (lf 3539327) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1107986125593821334) (lf 117661435084876) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 761939) (lf 1130481580922486792) (lf 761939) (lf 761939)) (node (lf 16980549875) (lf 738665109437841416) (lf 16980549875) (lf 16980549875))) (node (node (lf 29140078370853) (lf 1008895937332641822) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228309023) (lf 6715398556030482104350) (lf 4228309023) (lf 4228309023)) (node (lf 17248821469) (lf 1130517865209397262) (lf 17248821469) (lf 17248821469)) (node (lf 14020088513050138345532) (lf 8707908115977032499214) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 2617368583) (lf 3195173) (lf 1153040263003439142) (lf 2617368583)) (node (lf 11745452171) (lf 963880277192015939) (lf 11745452171) (lf 11745452171)) (node (lf 1663115) (lf 7379481350381815316524) (lf 1663115) (lf 1663115)) (node (lf 16175145129) (lf 137999849816102) (lf 16175145129) (lf 16175145129))) (node (node (lf 11745353871) (lf 3490145) (lf 1153052362060709992) (lf 11745353871)) (node (lf 16308920467) (lf 105564659515436) (lf 16308920467) (lf 16308920467)) (node (lf 16443449555) (lf 9298059832039456702516) (lf 16443449555) (lf 16443449555)) (node (lf 17114718439) (lf 140754334384208) (lf 17114718439) (lf 17114718439))) (node (node (lf 237595) (lf 12214362166) (lf 237595) (lf 237595)) (node (lf 516123) (lf 6715326497336932417564) (lf 516123) (lf 516123)) (node (lf 1663131) (lf 1130522262853320712) (lf 1663131) (lf 1663131)) (node (lf 69826975260727) (lf 140746615619592) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 8412490009117514285188) (lf 1134999476013858856) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592313) (lf 9371765731446508404766) (lf 4362592313) (lf 4362592313)) (node (lf 1892581) (lf 747682760227078164) (lf 1892581) (lf 1892581)) (node (lf 9445881521099734106302) (lf 1062930883168108564) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 110512261111943) (lf 3244337) (lf 1098997064119550008) (lf 110512261111943)) (node (lf 130304812884133) (lf 1144031961552699459) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323589) (lf 8855301941074556616748) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727060930637) (lf 140748628738075) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1946329107) (lf 3195245) (lf 1946329107) (lf 1946329107)) (node (lf 103915996881045) (lf 138550143057966) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 9371864823832450269238) (lf 1761367) (lf 1761367)) (node (lf 132507192107241) (lf 1130538761970434152) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1302559) (lf 16912449603) (lf 1302559) (lf 1302559)) (node (lf 1400987) (lf 7084333436405832597532) (lf 1400987) (lf 1400987)) (node (lf 16980353229) (lf 738675560435449868) (lf 16980353229) (lf 16980353229)) (node (lf 140204310323383) (lf 9076861008551869251592) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 100616656707719) (lf 1135001675037114412) (lf 100616656707719) (lf 100616656707719)) (node (lf 112713432342661) (lf 6420241649148895789096) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852630117) (lf 1130537656821645332) (lf 7852630117) (lf 7852630117)) (node (lf 17249050817) (lf 1153011674626949142) (lf 17249050817) (lf 17249050817)))))) (node (node (node (node (node (lf 548869) (lf 17248952513) (lf 1044917583901818902) (lf 548869)) (node (lf 8486322024707362447522) (lf 864786790463569966) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1026932878649892996) (lf 7895981175048344272936) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 6778560549) (lf 1130494776001740822) (lf 6778560549) (lf 6778560549))) (node (node (lf 900812293645844612) (lf 3359031) (lf 1108015258624950328) (lf 900812293645844612)) (node (lf 1062952877763674252) (lf 1144052852273938499) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707854109071898132676) (lf 7896125292435443646508) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792233005) (lf 114359611818040) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 99516339626131) (lf 3244399) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098977826827436180) (lf 112162266251316) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12618104422856248672278) (lf 8855337980866691924032) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303419363537) (lf 1130534364192292972) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10551960982613777399830) (lf 756690501989851164) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575925) (lf 9371729701549977747484) (lf 4362575925) (lf 4362575925)) (node (lf 8523620447) (lf 137998104985612) (lf 8523620447) (lf 8523620447)) (node (lf 16577896681) (lf 7674512144379207122956) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 729663413244969092) (lf 3178761) (lf 8707610890496253411364) (lf 729663413244969092)) (node (lf 2751766537) (lf 1135006070465912884) (lf 2751766537) (lf 2751766537)) (node (lf 57730333810761) (lf 8264952085320225423400) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986864231) (lf 1130538756467507222) (lf 7986864231) (lf 7986864231))) (node (node (lf 42334217805837) (lf 3195205) (lf 9076861041537218084932) (lf 42334217805837)) (node (lf 1071952929991475342) (lf 94568603549726) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1071978771065159822) (lf 9297978763947629002798) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 139104127590573) (lf 972885282054144068) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 100615985488019) (lf 3375485) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104730989123407757334) (lf 117660629778496) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288969) (lf 9372081006510169096264) (lf 6510288969) (lf 6510288969)) (node (lf 16577880275) (lf 666607515399782408) (lf 16577880275) (lf 16577880275))) (node (node (lf 15033958556) (lf 774708756708950046) (lf 15033958556) (lf 15033958556)) (node (lf 16980091061) (lf 6420223629252828135454) (lf 16980091061) (lf 16980091061)) (node (lf 12986944728738600517712) (lf 698139315632504846) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1040507) (lf 9076861010750892507148) (lf 1040507) (lf 1040507)))) (node (node (node (lf 10000375941) (lf 3391773) (lf 1153040262869221412) (lf 10000375941)) (node (lf 1044928033423917192) (lf 918839882200670272) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912455598217) (lf 8855337967672552390696) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807456308923179341512744) (lf 1062939682415673380) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1171471) (lf 3490135) (lf 1153055658985029712) (lf 1171471)) (node (lf 1369155863667130408) (lf 105564391079976) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 132506252353737) (lf 7379517383576880857140) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194347) (lf 1044949473161969744) (lf 16175194347) (lf 16175194347))) (node (node (lf 3825393673) (lf 10603749406) (lf 3825393673) (lf 3825393673)) (node (lf 3825655861) (lf 123159664394326) (lf 3825655861) (lf 3825655861)) (node (lf 1810635) (lf 738675560167014408) (lf 1810635) (lf 1810635)) (node (lf 16980549861) (lf 747672308692598792) (lf 16980549861) (lf 16980549861))) (node (node (lf 99517413531813) (lf 774711497837576227) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575607) (lf 9371729702649489375262) (lf 12953575607) (lf 12953575607)) (node (lf 843877) (lf 1062934733740933134) (lf 843877) (lf 843877)) (node (lf 9445872513900345131196) (lf 7969669061156398088212) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1122439) (lf 3162407) (lf 1153052357631524902) (lf 1122439)) (node (lf 3020251149) (lf 963882476215304259) (lf 3020251149) (lf 3020251149)) (node (lf 44535388872717) (lf 7527082324569524437036) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976939) (lf 972868789379727398) (lf 7449976939) (lf 7449976939))) (node (node (lf 5570207763) (lf 3228003) (lf 5570207763) (lf 5570207763)) (node (lf 64324987412501) (lf 131952938975276) (lf 64324987412501) (lf 64324987412501)) (node (lf 14564237461) (lf 9371864822732938641460) (lf 14564237461) (lf 14564237461)) (node (lf 1974385) (lf 1071975468972752984) (lf 1974385) (lf 1974385))) (node (node (lf 1302683) (lf 13690830883) (lf 1302683) (lf 1302683)) (node (lf 1548467) (lf 6641584557038233780252) (lf 1548467) (lf 1548467)) (node (lf 6510321693) (lf 1071941932593037320) (lf 6510321693) (lf 6510321693)) (node (lf 17114783987) (lf 1153029265873731592) (lf 17114783987) (lf 17114783987))) (node (node (lf 56628540153895) (lf 810742494416699427) (lf 56628540153895) (lf 56628540153895)) (node (lf 140750441922748) (lf 7527172388865490616350) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990887) (lf 1130511268542185492) (lf 1990887) (lf 1990887)) (node (lf 141304359002353) (lf 8707745989688981749780) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 548883) (lf 3162371) (lf 7969930271034297679894) (lf 548883)) (node (lf 1384489) (lf 1008901984982138926) (lf 1384489) (lf 1384489)) (node (lf 15503909065) (lf 7084333443002902364200) (lf 15503909065) (lf 15503909065)) (node (lf 15638241445) (lf 1130511268676403222) (lf 15638241445) (lf 15638241445))) (node (node (lf 1006739467) (lf 3359035) (lf 7969930296323065118788) (lf 1006739467)) (node (lf 3154468879) (lf 95667980976156) (lf 3154468879) (lf 3154468879)) (node (lf 8707854109071898083468) (lf 8855401020266358947884) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057873101) (lf 127553751547960) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10537312389) (lf 3178869) (lf 10537312389) (lf 10537312389)) (node (lf 31339772796951) (lf 138550545711156) (lf 31339772796951) (lf 31339772796951)) (node (lf 14564384919) (lf 8855355995265201438784) (lf 14564384919) (lf 14564384919)) (node (lf 9445818464107210014928) (lf 1130538762238869612) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14966579351) (lf 864780749122306076) (lf 14966579351) (lf 14966579351)) (node (lf 4094074925) (lf 7527091322972686172188) (lf 4094074925) (lf 4094074925)) (node (lf 8523603999) (lf 972862741059141644) (lf 8523603999) (lf 8523603999)) (node (lf 17248985321) (lf 1153003977374351372) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 2483101701) (lf 3326217) (lf 1062939679261130788) (lf 2483101701)) (node (lf 57727112224777) (lf 864791188510081078) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027399365) (lf 7084369471799921393704) (lf 14027399365) (lf 14027399365)) (node (lf 16577798375) (lf 747687708499165220) (lf 16577798375) (lf 16577798375))) (node (node (lf 112710479093899) (lf 3342661) (lf 9002983999846767853648) (lf 112710479093899)) (node (lf 3154485289) (lf 105563719991326) (lf 3154485289) (lf 3154485289)) (node (lf 62128917192781) (lf 9298023799943902789678) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007368016167084) (lf 1062957274601717828) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 118208171532423) (lf 3506557) (lf 118208171532423) (lf 118208171532423)) (node (lf 105015642742935) (lf 139650862661696) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272279) (lf 9372081008709192351820) (lf 15101272279) (lf 15101272279)) (node (lf 2007157) (lf 1153002877594271752) (lf 2007157) (lf 2007157))) (node (node (lf 352291) (lf 819744752982736926) (lf 352291) (lf 352291)) (node (lf 9298023808193998979228) (lf 6641602572536254922782) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1585320401457315920) (lf 747682759824424974) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2056427) (lf 1153003977508569102) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13221666949) (lf 3522845) (lf 9076861023945032040484) (lf 13221666949)) (node (lf 3154485291) (lf 1080969474624847936) (lf 3154485291) (lf 3154485291)) (node (lf 128107132035209) (lf 8855355982071061905448) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175145191) (lf 1130537657895387172) (lf 16175145191) (lf 16175145191))) (node (node (lf 9961448981879698046982) (lf 3473755) (lf 9076861052532334362712) (lf 9961448981879698046982)) (node (lf 7717969971) (lf 123156577386536) (lf 7717969971) (lf 7717969971)) (node (lf 1761491) (lf 9371765743541136310324) (lf 1761491) (lf 1761491)) (node (lf 132507192058031) (lf 1071971070926241872) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5972860937) (lf 11677319203) (lf 5972860937) (lf 5972860937)) (node (lf 35737953542185) (lf 131956428636256) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827019) (lf 85221278416904) (lf 1827019) (lf 1827019)) (node (lf 16443547829) (lf 1153012773199069192) (lf 16443547829) (lf 16443547829))) (node (node (lf 125906229469349) (lf 810740296400142376) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819292335) (lf 8855247890182446678046) (lf 12819292335) (lf 12819292335)) (node (lf 942183) (lf 1130537656418992142) (lf 942183) (lf 942183)) (node (lf 2089087) (lf 7231862348601457147924) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11208417415) (lf 3309863) (lf 1098986069003108408) (lf 11208417415)) (node (lf 7315234853) (lf 1080976068271767619) (lf 7315234853) (lf 7315234853)) (node (lf 100344237589254090412032012) (lf 9297969755648862617644) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943819) (lf 1062940781927301158) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013707411) (lf 3178857) (lf 12013707411) (lf 12013707411)) (node (lf 64324987297813) (lf 100067235512366) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443285653) (lf 8855301946572114755638) (lf 16443285653) (lf 16443285653)) (node (lf 62129856913489) (lf 140751985139800) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10478020865789331144716) (lf 14362001475) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564851) (lf 6420241642551826022428) (lf 1564851) (lf 1564851)) (node (lf 1843421) (lf 1107970729612066824) (lf 1843421) (lf 1843421)) (node (lf 17114783959) (lf 1153035862943596552) (lf 17114783959) (lf 17114783959))) (node (node (lf 88859811120685952419553314) (lf 819749694678155308) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1613893) (lf 7896125284738862252062) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 1130522263658627092) (lf 1990819) (lf 1990819)) (node (lf 17249067233) (lf 8560226080294565445652) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 1204357) (lf 3227907) (lf 1153049058022850582) (lf 1204357)) (node (lf 57727112241189) (lf 819754099167117364) (lf 57727112241189) (lf 57727112241189)) (node (lf 126458200129670) (lf 8264925063722461151272) (lf 126458200129670) (lf 126458200129670)) (node (lf 16443547845) (lf 1130522263792844822) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476770955) (lf 3350935) (lf 9076734940747651481668) (lf 11476770955)) (node (lf 7449468943) (lf 109961632350236) (lf 7449468943) (lf 7449468943)) (node (lf 1827025) (lf 7084360467899201519662) (lf 1827025) (lf 1827025)) (node (lf 130307900154029) (lf 130852286480440) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1237015) (lf 3162487) (lf 1237015) (lf 1237015)) (node (lf 65424767508503) (lf 112162400469046) (lf 65424767508503) (lf 65424767508503)) (node (lf 16577716439) (lf 9371909865326282195008) (lf 16577716439) (lf 16577716439)) (node (lf 1153054011731804368) (lf 1130538762373087342) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 15100797085) (lf 918820090991370268) (lf 15100797085) (lf 15100797085)) (node (lf 8389107757) (lf 9298023790048298139676) (lf 8389107757) (lf 8389107757)) (node (lf 15101321375) (lf 1062934733606715404) (lf 15101321375) (lf 15101321375)) (node (lf 1153056760913527000) (lf 1153011673955860492) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 4630618117) (lf 3162383) (lf 1153029267752779812) (lf 4630618117)) (node (lf 57728185999369) (lf 918834384642531382) (lf 57728185999369) (lf 57728185999369)) (node (lf 14564335817) (lf 8855256902879259574312) (lf 14564335817) (lf 14564335817)) (node (lf 1958119) (lf 882795697320525860) (lf 1958119) (lf 1958119))) (node (node (lf 112711552835717) (lf 3490125) (lf 8781695128555888640080) (lf 112711552835717)) (node (lf 7583686697) (lf 123155906297886) (lf 7583686697) (lf 7583686697)) (node (lf 15101206733) (lf 9371846805035894243374) (lf 15101206733) (lf 15101206733)) (node (lf 9298240007367613317292) (lf 1098986071620747332) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 963857191810515078) (lf 3408255) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 855784546461073558) (lf 131954818023496) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1777865) (lf 698134917183275016) (lf 1777865) (lf 1777865)) (node (lf 1675407238955417652) (lf 8707538817509052563464) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 1400995) (lf 918823944785068062) (lf 1400995) (lf 1400995)) (node (lf 4362592287) (lf 8855211861385427648542) (lf 4362592287) (lf 4362592287)) (node (lf 17248821471) (lf 882790748645785614) (lf 17248821471) (lf 17248821471)) (node (lf 14020088513050675347548) (lf 140747018272782) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1543577607) (lf 3490079) (lf 140748628885542) (lf 1543577607)) (node (lf 11745468587) (lf 1144019869408149568) (lf 11745468587) (lf 11745468587)) (node (lf 15772262603) (lf 9298239969427482083368) (lf 15772262603) (lf 15772262603)) (node (lf 15638241481) (lf 140748495478820) (lf 15638241481) (lf 15638241481))) (node (node (lf 96217938911367) (lf 3375457) (lf 8781713156148537688168) (lf 96217938911367)) (node (lf 16308936883) (lf 95669054717996) (lf 16308936883) (lf 16308936883)) (node (lf 14430134419) (lf 9298023803242437673012) (lf 14430134419) (lf 14430134419)) (node (lf 17114718443) (lf 1107999867945271376) (lf 17114718443) (lf 17114718443))) (node (node (lf 1261056277933637652) (lf 12080930868) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 516157) (lf 139654083887216) (lf 516157) (lf 516157)) (node (lf 2056403) (lf 936833943771676680) (lf 2056403) (lf 2056403)) (node (lf 16980549813) (lf 1044909887320424456) (lf 16980549813) (lf 16980549813))) (node (node (lf 125905692565637) (lf 1008898686447255592) (lf 125905692565637) (lf 125905692565637)) (node (lf 17114325167) (lf 7896026205547059920926) (lf 17114325167) (lf 17114325167)) (node (lf 942147) (lf 140754333843470) (lf 942147) (lf 942147)) (node (lf 115457101795695841518534718) (lf 7674593213570546450452) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4899020807) (lf 3457325) (lf 1098992666072973368) (lf 4899020807)) (node (lf 95119232770189) (lf 1080981569252753494) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871749) (lf 9371765739143089799212) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930667) (lf 1098969578946330662) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 14161436819) (lf 3309929) (lf 14161436819) (lf 14161436819)) (node (lf 93091568025198314593222676) (lf 117659421818926) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1098997070428668052) (lf 7896125297933001785398) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 7584194665) (lf 1071984265065775208) (lf 7584194665) (lf 7584194665))) (node (node (lf 12684861581) (lf 16107462768) (lf 12684861581) (lf 12684861581)) (node (lf 1466539) (lf 7527046286976412385308) (lf 1466539) (lf 1466539)) (node (lf 1810637) (lf 698136016963354636) (lf 1810637) (lf 1810637)) (node (lf 16577650871) (lf 8707908112678497615880) (lf 16577650871) (lf 16577650871))) (node (node (lf 100617059377319) (lf 963864889196724268) (lf 100617059377319) (lf 100617059377319)) (node (lf 11953940559313576148996) (lf 9298239963929923944478) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852597349) (lf 1130533258775068692) (lf 7852597349) (lf 7852597349)) (node (lf 141304358772929) (lf 8707908119275567382548) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1153056754604359702) (lf 1335431)) (node (lf 31338833174537) (lf 918833285130903604) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120437257) (lf 6715425583125804515368) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 1130533258909286422) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3506497) (lf 9002983993249698086980) (lf 1155085)) (node (lf 105015105872015) (lf 131951865233436) (lf 105015105872015) (lf 105015105872015)) (node (lf 1958091) (lf 7379517380278345973806) (lf 1958091) (lf 1958091)) (node (lf 139104396091597) (lf 17181139000) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5838921751) (lf 3342711) (lf 5838921751) (lf 5838921751)) (node (lf 93694038668630720082395158) (lf 138550679928886) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1777753) (lf 9298077857433082495048) (lf 1777753) (lf 1777753)) (node (lf 7986896979) (lf 140754334679156) (lf 7986896979) (lf 7986896979))) (node (node (lf 15033680028) (lf 1134992876326379548) (lf 15033680028) (lf 15033680028)) (node (lf 12953559197) (lf 8855355975473992138780) (lf 12953559197) (lf 12953559197)) (node (lf 2089183) (lf 1098963530625744908) (lf 2089183) (lf 2089183)) (node (lf 140753999036632) (lf 7969876222341210996748) (lf 140753999036632) (lf 140753999036632)))) (node (node (node (lf 9463472261) (lf 3178773) (lf 8781587017975575740452) (lf 9463472261)) (node (lf 128104447385737) (lf 1144014371850010678) (lf 128104447385737) (lf 128104447385737)) (node (lf 14564270217) (lf 8855301938875533361192) (lf 14564270217) (lf 14564270217)) (node (lf 1892519) (lf 972867689868099620) (lf 1892519) (lf 1892519))) (node (node (lf 918828891447050372) (lf 3293523) (lf 8781713142954398154832) (lf 918828891447050372)) (node (lf 7583834157) (lf 94569274638376) (lf 7583834157) (lf 7583834157)) (node (lf 16175079633) (lf 8855401021365870575662) (lf 16175079633) (lf 16175079633)) (node (lf 69826438324271) (lf 140750642962500) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7896026205551422750854) (lf 100066497421366) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1107989974220062870) (lf 123158993305676) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 778315) (lf 698139315229851656) (lf 778315) (lf 778315)) (node (lf 2007283) (lf 7674584199774221926408) (lf 2007283) (lf 2007283))) (node (node (lf 88253503491431971867082756) (lf 1080953531370700830) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341879) (lf 7379481342685233922078) (lf 8523341879) (lf 8523341879)) (node (lf 15101272273) (lf 972862741193359374) (lf 15101272273) (lf 15101272273)) (node (lf 114852565098911132447113276) (lf 9076861011850404134926) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 2617434119) (lf 3227941) (lf 8707908129171172032550) (lf 2617434119)) (node (lf 15772016811) (lf 1080973872671359048) (lf 15772016811) (lf 15772016811)) (node (lf 15772246155) (lf 7527055302971760164908) (lf 15772246155) (lf 15772246155)) (node (lf 132506789159081) (lf 882796796832153638) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 783713206178758790) (lf 3514795) (lf 9076870070726705397868) (lf 783713206178758790)) (node (lf 8929043885775664726162) (lf 109962706092076) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16443400389) (lf 9371846808334429126708) (lf 16443400389) (lf 16443400389)) (node (lf 140203773452463) (lf 1044953871208480856) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 253979) (lf 12886237248) (lf 253979) (lf 253979)) (node (lf 1007679) (lf 7084261378811794538524) (lf 1007679) (lf 1007679)) (node (lf 9224371956932425629850) (lf 1044920334828765192) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 69826975162455) (lf 7674728314962298044424) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 8412526037914533249156) (lf 1144006675268616232) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362575929) (lf 7379562407478526738462) (lf 4362575929) (lf 4362575929)) (node (lf 1925349) (lf 1130494775867523092) (lf 1925349) (lf 1925349)) (node (lf 9445881521099733975230) (lf 140747420925972) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 110512261111941) (lf 3277107) (lf 140751984590904) (lf 110512261111941)) (node (lf 130303739076749) (lf 1144037461594194016) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 9371810775139363586092) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727060930605) (lf 140748629696550) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 29139004465171) (lf 3244397) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702322458773) (lf 139649654702126) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254295) (lf 9298239977124063477814) (lf 65426915254295) (lf 65426915254295)) (node (lf 141303419363565) (lf 140753058881640) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 34636696838159) (lf 17046986878) (lf 34636696838159) (lf 34636696838159)) (node (lf 2056363) (lf 7379481341585722294300) (lf 2056363) (lf 2056363)) (node (lf 14832738461) (lf 1130493675819008012) (lf 14832738461) (lf 14832738461)) (node (lf 140204310192311) (lf 1153051256106614792) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 127005875314855) (lf 1135001672419401772) (lf 127005875314855) (lf 127005875314855)) (node (lf 15369576645) (lf 6641602578033813061672) (lf 15369576645) (lf 15369576645)) (node (lf 7315693637) (lf 140754333892628) (lf 7315693637) (lf 7315693637)) (node (lf 141304224686305) (lf 1153012774138593302) (lf 141304224686305) (lf 141304224686305)))))) (node (node (node (node (node (lf 90119) (lf 17248821441) (lf 1062931982679736342) (lf 90119)) (node (lf 8486285992611741450374) (lf 900815587817930787) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1761481) (lf 8855211866882985787432) (lf 1761481) (lf 1761481)) (node (lf 15906709733) (lf 85222217941014) (lf 15906709733) (lf 15906709733))) (node (node (lf 109962438189190) (lf 3408183) (lf 140753326932024) (lf 109962438189190)) (node (lf 8707709974640019669132) (lf 86871887822876) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8117504253868195217548) (lf 8855355984270085161004) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 110016824881924623630630956) (lf 138002668585016) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10537312403) (lf 3285391) (lf 10537312403) (lf 10537312403)) (node (lf 9002857884217955877012) (lf 117659824472116) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384979) (lf 9298059838636526469184) (lf 14564384979) (lf 14564384979)) (node (lf 141303419347177) (lf 1099008061853302892) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10551960982613777399822) (lf 774708756574732316) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575917) (lf 7084360458003596869660) (lf 4362575917) (lf 4362575917)) (node (lf 6510338079) (lf 882790748511567884) (lf 6510338079) (lf 6510338079)) (node (lf 17249001705) (lf 7969660049559096819724) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 1089541) (lf 3211529) (lf 1153012775078117412) (lf 1089541)) (node (lf 7046766629) (lf 1144013272338382900) (lf 7046766629) (lf 7046766629)) (node (lf 48933703852041) (lf 8855247895680004816936) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449927719) (lf 140747554906134) (lf 7449927719) (lf 7449927719))) (node (node (lf 9887652997285959254020) (lf 3227973) (lf 1153051260133146692) (lf 9887652997285959254020)) (node (lf 1071961176664260750) (lf 95668115193886) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1712209) (lf 9371765740242601426990) (lf 1712209) (lf 1712209)) (node (lf 130307497500845) (lf 1130522266879852612) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 118208171532435) (lf 3391869) (lf 118208171532435) (lf 118208171532435)) (node (lf 100617327796375) (lf 123158187999296) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272279) (lf 9298122895628379537484) (lf 15101272279) (lf 15101272279)) (node (lf 16577880243) (lf 7674512142180183867400) (lf 16577880243) (lf 16577880243))) (node (node (lf 1335331) (lf 783715955963707422) (lf 1335331) (lf 1335331)) (node (lf 12684992669) (lf 8855193846986918133790) (lf 12684992669) (lf 12684992669)) (node (lf 12986944728738600517712) (lf 698140415144149006) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2072827) (lf 7231790287708884205582) (lf 2072827) (lf 2072827)))) (node (node (node (lf 11074117765) (lf 3440925) (lf 8707908128071660404772) (lf 11074117765)) (node (lf 127554691580040) (lf 963875884313002048) (lf 127554691580040) (lf 127554691580040)) (node (lf 128107668906181) (lf 9298059825442386935848) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282128667113555558440) (lf 1130533259848810532) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 9961448981879698046982) (lf 3539287) (lf 8707908156658962727000) (lf 9961448981879698046982)) (node (lf 1369155863667114024) (lf 109962437656616) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 1080987069898653896) (lf 7527091336166825705524) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192090799) (lf 1130531063778312272) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5972877321) (lf 11275624488) (lf 5972877321) (lf 5972877321)) (node (lf 35737953558569) (lf 131955757547606) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056413) (lf 1130493675550572552) (lf 2056413) (lf 2056413)) (node (lf 2072821) (lf 7674593206973476683784) (lf 2072821) (lf 2072821))) (node (node (lf 95119098552453) (lf 774711505823563816) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575599) (lf 7084360459103108497438) (lf 12953575599) (lf 12953575599)) (node (lf 876645) (lf 1130533258372415502) (lf 876645) (lf 876645)) (node (lf 9445872513900345000124) (lf 8707538824106122330132) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 10134610055) (lf 3211559) (lf 1153055656166457382) (lf 10134610055)) (node (lf 7315234859) (lf 1008918477656555596) (lf 7315234859) (lf 7315234859)) (node (lf 59928820162573) (lf 7896017206044386557996) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960235) (lf 1130522264866586662) (lf 16040960235) (lf 16040960235))) (node (node (lf 3422740499) (lf 3260771) (lf 3422740499) (lf 3422740499)) (node (lf 31339638464533) (lf 138550008840236) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443449493) (lf 9298239976024551850036) (lf 16443449493) (lf 16443449493)) (node (lf 62129856946281) (lf 1130534362850115672) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1269907) (lf 13690830915) (lf 1269907) (lf 1269907)) (node (lf 1548459) (lf 6715371533333206204444) (lf 1548459) (lf 1548459)) (node (lf 8389369933) (lf 1130534357481406472) (lf 8389369933) (lf 8389369933)) (node (lf 16577880279) (lf 7969930263337716285448) (lf 16577880279) (lf 16577880279))) (node (node (lf 30239724199943) (lf 810742501865848876) (lf 30239724199943) (lf 30239724199943)) (node (lf 565315) (lf 7896107270340352737310) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 936833944576983060) (lf 1892515) (lf 1892515)) (node (lf 141304359002337) (lf 8781532965983954173972) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 8707800033984021921814) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 1135002774548742190) (lf 2751782949) (lf 2751782949)) (node (lf 1892567) (lf 7379481348182792060968) (lf 1892567) (lf 1892567)) (node (lf 16443613413) (lf 936833944711200790) (lf 16443613413) (lf 16443613413))) (node (node (lf 5033271307) (lf 3391803) (lf 8560226106682844512324) (lf 5033271307)) (node (lf 7449468971) (lf 98966515908636) (lf 7449468971) (lf 7449468971)) (node (lf 1712331) (lf 9298122878036193493036) (lf 1712331) (lf 1712331)) (node (lf 132507057873069) (lf 138004279394360) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12147990677) (lf 3195253) (lf 12147990677) (lf 12147990677)) (node (lf 65424767508531) (lf 139650057355316) (lf 65424767508531) (lf 65424767508531)) (node (lf 135804250415255) (lf 9298077853035035983936) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153054011731837160) (lf 140754334613612) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12819095695) (lf 864776894858919964) (lf 12819095695) (lf 12819095695)) (node (lf 4094074909) (lf 9297978754052024352796) (lf 4094074909) (lf 4094074909)) (node (lf 15101321431) (lf 1130522263121756172) (lf 15101321431) (lf 15101321431)) (node (lf 17248985305) (lf 6125057699778824273932) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 4630585349) (lf 3178765) (lf 1107975676205924388) (lf 4630585349)) (node (lf 3825541129) (lf 900819991971561526) (lf 3825541129) (lf 3825541129)) (node (lf 14564270277) (lf 7379517376979811090472) (lf 14564270277) (lf 14564270277)) (node (lf 1908967) (lf 1130494776941264932) (lf 1908967) (lf 1908967))) (node (node (lf 112711552835723) (lf 3162443) (lf 9076770976141740277840) (lf 112711552835723)) (node (lf 4362461229) (lf 109961766567966) (lf 4362461229) (lf 4362461229)) (node (lf 62128917192777) (lf 7527172397661583638574) (lf 62128917192777) (lf 62128917192777)) (node (lf 8855504637150434525356) (lf 1130533261996294212) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 118209782210711) (lf 3539325) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802505322663) (lf 112163608428616) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564384969) (lf 9298239994716249522262) (lf 14564384969) (lf 14564384969)) (node (lf 68727329415221) (lf 675614714654539784) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 417827) (lf 864780749256523806) (lf 417827) (lf 417827)) (node (lf 1564735) (lf 6715389548831227346974) (lf 1564735) (lf 1564735)) (node (lf 1585320401323098192) (lf 1130494775464869902) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 2072701) (lf 7674584203072756809742) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221798021) (lf 3359007) (lf 1153051257985663012) (lf 13221798021)) (node (lf 3154468875) (lf 1080969471201927232) (lf 3154468875) (lf 3154468875)) (node (lf 8560262142083443753096) (lf 9298077839840896450600) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257833) (lf 1107975678689460260) (lf 15638257833) (lf 15638257833))) (node (node (lf 96217938911371) (lf 3490139) (lf 1153051261475323992) (lf 96217938911371)) (node (lf 92487031301390908245950482) (lf 131952670539816) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1990867) (lf 7379562419573154644020) (lf 1990867) (lf 1990867)) (node (lf 17114734831) (lf 1130534362313244752) (lf 17114734831) (lf 17114734831))) (node (node (lf 5973155861) (lf 11678277678) (lf 5973155861) (lf 5973155861)) (node (lf 4362543157) (lf 138553498501216) (lf 4362543157) (lf 4362543157)) (node (lf 2056415) (lf 137997836550152) (lf 2056415) (lf 2056415)) (node (lf 2007221) (lf 882780298319167496) (lf 2007221) (lf 2007221))) (node (node (lf 125905424130181) (lf 819747502097350696) (lf 125905424130181) (lf 125905424130181)) (node (lf 12819292319) (lf 7084369466302363254814) (lf 12819292319) (lf 12819292319)) (node (lf 843843) (lf 1107970730014720014) (lf 843843) (lf 843843)) (node (lf 14093884496544902529118) (lf 7674584206371291693076) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1237127) (lf 3326247) (lf 140750642249784) (lf 1237127)) (node (lf 7315234829) (lf 1135019264605519939) (lf 7315234829) (lf 7315234829)) (node (lf 100344827939109294114947084) (lf 9371756731943835041836) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943787) (lf 1130533259983028262) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161191059) (lf 3211625) (lf 14161191059) (lf 14161191059)) (node (lf 93089501971846011145191444) (lf 105564793733166) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1098999269854691524) (lf 9298023804341949300790) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 7584211049) (lf 140754334449752) (lf 7584211049) (lf 7584211049))) (node (node (lf 10478164998020038606868) (lf 15033172003) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564843) (lf 6641602571436743295004) (lf 1564843) (lf 1564843)) (node (lf 15101305037) (lf 1130538755527983112) (lf 15101305037) (lf 15101305037)) (node (lf 17114783927) (lf 8560262102494514708488) (lf 17114783927) (lf 17114783927))) (node (node (lf 88859811084653856798556166) (lf 864785690951942188) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11953940561512800755778) (lf 8855355976573503766558) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1089999768121016482) (lf 1044920335634071572) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 17249067201) (lf 8707800032884510294036) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 1335429) (lf 3293443) (lf 9076861016248450646038) (lf 1335429)) (node (lf 3825541159) (lf 864790095440904244) (lf 3825541159) (lf 3825541159)) (node (lf 1646665) (lf 8855220874082240544808) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 1044920335768289302) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476787339) (lf 3375425) (lf 1153035866970128452) (lf 11476787339)) (node (lf 25841409253391) (lf 112160655638556) (lf 25841409253391) (lf 25841409253391)) (node (lf 1958097) (lf 7527082325669036064814) (lf 1958097) (lf 1958097)) (node (lf 139104396091621) (lf 138004682096696) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2080563219) (lf 3211639) (lf 2080563219) (lf 2080563219)) (node (lf 65424633258007) (lf 117659958689846) (lf 65424633258007) (lf 65424633258007)) (node (lf 14967038103) (lf 9298239982621621616704) (lf 14967038103) (lf 14967038103)) (node (lf 1153054011597586640) (lf 140754334629998) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 15101075615) (lf 963856087936163868) (lf 15101075615) (lf 15101075615)) (node (lf 8389107741) (lf 8855337961075482624028) (lf 8389107741) (lf 8389107741)) (node (lf 1827031) (lf 1130533258238197772) (lf 1827031) (lf 1827031)) (node (lf 140753999134952) (lf 1062926485121597452) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 2483200005) (lf 3211535) (lf 7969930278730879074340) (lf 2483200005)) (node (lf 92919941079177) (lf 1008906383028650038) (lf 92919941079177) (lf 92919941079177)) (node (lf 15638077641) (lf 9297978760649094119464) (lf 15638077641) (lf 15638077641)) (node (lf 16040911015) (lf 1130511269615927332) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552966797) (lf 3539277) (lf 9003056057440805912656) (lf 112711552966797)) (node (lf 7583834159) (lf 131951999451166) (lf 7583834159) (lf 7583834159)) (node (lf 16174948557) (lf 8855355985369596788782) (lf 16174948557) (lf 16174948557)) (node (lf 1957999) (lf 1130537660042870852) (lf 1957999) (lf 1957999))) (node (node (lf 963870386419851410) (lf 3441023) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1107989974220161190) (lf 138551887888456) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101272265) (lf 1130480481410842632) (lf 15101272265) (lf 15101272265)) (node (lf 1675403390463279156) (lf 1153003977105915912) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 1466531) (lf 963859941058854942) (lf 1466531) (lf 1466531)) (node (lf 8523358271) (lf 9297933719155262193694) (lf 8523358271) (lf 8523358271)) (node (lf 15101305049) (lf 1130511268139532302) (lf 15101305049) (lf 15101305049)) (node (lf 14020088513050675347516) (lf 8707800029585975410702) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 2617319431) (lf 3522847) (lf 1153029267886997542) (lf 2617319431)) (node (lf 11611234443) (lf 1144019866924638272) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 6641611587432091074604) (lf 13758980235) (lf 13758980235)) (node (lf 15638241449) (lf 140754334023716) (lf 15638241449) (lf 15638241449))) (node (node (lf 10671480967) (lf 3408225) (lf 9003074085033454960744) (lf 10671480967)) (node (lf 12282388627) (lf 98967589650476) (lf 12282388627) (lf 12282388627)) (node (lf 16309182611) (lf 7527172400960118521908) (lf 16309182611) (lf 16309182611)) (node (lf 140203773485231) (lf 1130538760359821392) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1261056277933637640) (lf 12080144436) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 499763) (lf 139654889193596) (lf 499763) (lf 499763)) (node (lf 1728667) (lf 1130517864806744072) (lf 1728667) (lf 1728667)) (node (lf 2023543) (lf 1062924286098341896) (lf 2023543) (lf 2023543))) (node (node (lf 6641602578041397330052) (lf 1080956277062172707) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325151) (lf 8855256897381701435422) (lf 17114325151) (lf 17114325151)) (node (lf 548899) (lf 738675560972320788) (lf 548899) (lf 548899)) (node (lf 141304358953199) (lf 936830091722686484) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 4899282953) (lf 3178801) (lf 140751447654456) (lf 4899282953)) (node (lf 130303739125925) (lf 1080981565829988419) (lf 130303739125925) (lf 130303739125925)) (node (lf 112713566560397) (lf 7379562415175108132908) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792478797) (lf 1130537658029604902) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7748434236364146507923) (lf 3342697) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 123156980039726) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269451923604) (lf 8855355989767643299894) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 7584194641) (lf 1130534363923857512) (lf 7584194641) (lf 7584194641))) (node (node (lf 121506572181645) (lf 16107044931) (lf 121506572181645) (lf 121506572181645)) (node (lf 1466523) (lf 9371720694350722990108) (lf 1466523) (lf 1466523)) (node (lf 2072797) (lf 698139315498287116) (lf 2072797) (lf 2072797)) (node (lf 140204310421687) (lf 1153049057083326472) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 96218610196615) (lf 1008900885470511148) (lf 96218610196615) (lf 96218610196615)) (node (lf 11953940561512599404548) (lf 9372026940224896368670) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047258181) (lf 1071941933398343700) (lf 7047258181) (lf 7047258181)) (node (lf 17249050865) (lf 9076861015148939018260) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 747687701855387684) (lf 1204363)) (node (lf 57728185999399) (lf 1008905283517022260) (lf 57728185999399) (lf 57728185999399)) (node (lf 57730333745221) (lf 7084360464600666636328) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449944167) (lf 1071941933532561430) (lf 7449944167) (lf 7449944167))) (node (node (lf 24740957888523) (lf 3522881) (lf 1153040265016705092) (lf 24740957888523)) (node (lf 131403384938639) (lf 138548935098396) (lf 131403384938639) (lf 131403384938639)) (node (lf 1663119) (lf 7527091332868290822190) (lf 1663119) (lf 1663119)) (node (lf 139104396091565) (lf 17181925432) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 30238650327059) (lf 3449251) (lf 30238650327059) (lf 30238650327059)) (node (lf 93696104730989123407855654) (lf 139650191573046) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348809) (lf 8855401035659521736776) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577896691) (lf 140754334695542) (lf 16577896691) (lf 16577896691))) (node (node (lf 123158188507292) (lf 1144003926019784732) (lf 123158188507292) (lf 123158188507292)) (node (lf 16980123837) (lf 9298077833243826683932) (lf 16980123837) (lf 16980123837)) (node (lf 1826975) (lf 1107970729880502284) (lf 1826975) (lf 1826975)) (node (lf 140753864818904) (lf 7969930265536739541004) (lf 140753864818904) (lf 140753864818904)))) (node (node (node (lf 10000343173) (lf 3375385) (lf 9002947946860493013028) (lf 10000343173)) (node (lf 92919873962120) (lf 1144014369366499382) (lf 92919873962120) (lf 92919873962120)) (node (lf 15638012041) (lf 7527172394363048755240) (lf 15638012041) (lf 15638012041)) (node (lf 1908841) (lf 1130522264732368932) (lf 1908841) (lf 1908841))) (node (node (lf 918828892453707914) (lf 3359063) (lf 9003074071839315427408) (lf 918828892453707914)) (node (lf 7583834153) (lf 95668786282536) (lf 7583834153) (lf 7583834153)) (node (lf 123709085556937) (lf 9298122879135705120814) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826438291503) (lf 140754334285892) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1543675913) (lf 10940022812) (lf 1543675913) (lf 1543675913)) (node (lf 9076653868811560468630) (lf 131955086458956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608356753915930) (lf 1130484879457419272) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16443662517) (lf 8560027915313891016712) (lf 16443662517) (lf 16443662517))) (node (node (lf 88255274378863047984037892) (lf 1134996726899245086) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228243487) (lf 7895990176750040891422) (lf 4228243487) (lf 4228243487)) (node (lf 17248821465) (lf 1130522263255973902) (lf 17248821465) (lf 17248821465)) (node (lf 141304224719085) (lf 1153052356020912142) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 9597689991) (lf 3260709) (lf 1153049059096592422) (lf 9597689991)) (node (lf 15771984011) (lf 1080973869248479299) (lf 15771984011) (lf 15771984011)) (node (lf 1679437) (lf 7895990184446622285868) (lf 1679437) (lf 1679437)) (node (lf 15638012073) (lf 1130511269750145062) (lf 15638012073) (lf 15638012073))) (node (node (lf 1204243) (lf 3539297) (lf 9076897092324469669996) (lf 1204243)) (node (lf 1482805) (lf 112161729380396) (lf 1482805) (lf 1482805)) (node (lf 14161584277) (lf 7896125296833490157620) (lf 14161584277) (lf 14161584277)) (node (lf 16040911023) (lf 1130531064315183192) (lf 16040911023) (lf 16040911023))) (node (node (lf 221203) (lf 12885450816) (lf 221203) (lf 221203)) (node (lf 417835) (lf 7526983236581629083676) (lf 417835) (lf 417835)) (node (lf 1810525) (lf 1130531058946473992) (lf 1810525) (lf 1810525)) (node (lf 69826975162423) (lf 7969876220142187741192) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 8412526040113556504708) (lf 783720896249823267) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1441187619047702584) (lf 7527136360068471586846) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990885) (lf 85222083723284) (lf 1990885) (lf 1990885)) (node (lf 9445881521099197104318) (lf 7674728321559367811092) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 92368171745412) (lf 3309875) (lf 1062977062656868408) (lf 92368171745412)) (node (lf 846771849111306380) (lf 1135039055815114819) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130306155323533) (lf 7527172396562072010796) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129722466349) (lf 140754334040102) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3557007381) (lf 3309933) (lf 3557007381) (lf 3557007381)) (node (lf 846776247694688404) (lf 100067638165556) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 12617996333166656897046) (lf 9372080996614564446262) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 132507192107217) (lf 140754334580840) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 52228882882575) (lf 17046683715) (lf 52228882882575) (lf 52228882882575)) (node (lf 2056347) (lf 7527055294175667142684) (lf 2056347) (lf 2056347)) (node (lf 16980353181) (lf 747682759690207244) (lf 16980353181) (lf 16980353181)) (node (lf 135805189939383) (lf 1153055654153191432) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 100617059360903) (lf 1144008874291871788) (lf 100617059360903) (lf 100617059360903)) (node (lf 13490495621) (lf 7084324435803647606824) (lf 13490495621) (lf 13490495621)) (node (lf 7315693605) (lf 738675561106538518) (lf 7315693605) (lf 7315693605)) (node (lf 141304224686273) (lf 882787994900561942) (lf 141304224686273) (lf 141304224686273)))))))
set_option maxRecDepth 524288 in
private def p38715 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x124935527588a612928fbc1ab23ed4956189831124aa4102939c6650d1149c60b980baa4df05cc0cd522b8c5e10ec915526d8c0e0124218926b89061012934c5110ab9499e2cb855ca4cb0f9c1fa519b8c5a10ec8cd5247a48e40a2931c173008a02ea930c7650bdd0ca6194832f0701410e8219038a4bf10c4330491d912a2472471c92311c61762104c1b3041124564908914a087410c9259036a0871e4c821525d8356015c8fbc62923ed496e1f39256a4b3145c2ae5257805e0fd292ac5191ff1494e4228850a3db47b44525251805e4902927c50d248d493614881eea4970544814524983de23de47b886ea477248c91d5247828a3fe2922c5e90dc5490e14981eea4830f9c30083f4a47f133428d523d8e3e18542f7523b914a0fd291cc04502e647fa47bc89511ee190a7c9c02d00523e4a415c8d310550cf631c806508290cee19d836d067948de01e920ca39306a48e45235808248ce0328084a46304e400a8080a45f06ac189821f03e24794324522d90d220e648c8838a457143420a5229802a00440995227802204d2184c76d0ede04da182c30906ca0c1289fc071227d48962ce86cf0fb1452e1ea914a827704ec66a839518c104ee1c58385070e31b209bc13b003604da8cec76f23391ad60d8804703ad1ac607581128bbb1ad42ee86b0a44712fc2b7848c90eb242c43a52218c32077a90fc3330481487626f855ca437024c05c420b879e0f4c1055219879a0cd290bc0eb026948562ed85dd0dc5484e44a88f6837f06a40198271037d48460878302a41f024c06e520d812602f2905c0eb01260092904c1b3240f18ec1055205878e4542901c93b11270d844508892a4030c8449b8889923e22228ffc093017547f60b48163017547ee267872a921f248c48751f9836a095c01251f7862607c28fac85f1227241c48951f385a20e028f8c1b30c6e17ba8f7c89f1049216e03c885b23db248c41351eb91e221ee48c887aa3d319148f3c1ef23cb227c47648bb91a622ea8f1c92110ed478612a82a09bf73a641738dfaa3bf17bc3d587250ab9249e0d491390385206e493881b23bb235c2d451db87120f7a8ecc5630f690fce1f383f2a3af15242ad8486a3ab0c4c61751d3835206fa3dbc7a30f6d474603080808f6b1e8c3da47218f561c828e7c3e70bee106c1f951cd906621728e5c4dd0ab91c86390855ca3930b9c2fc80370381471e2fb841f0c8d025e12a809701b947163aa87c6818716841eb87de817f02fc00980c2a38715d41fc8486a38305741dd8119030946fe1e587a90eca1fbc3ee51bd8e8217ba8ddc3950d0a1eea8dcc8db11ba22723e4c7a90796164c3fa87dd0c660e7c2b887c9236f199c04451b38b2646ca8dac7a70aee1d1c3e551b38f521fd48d8c3cb0fbd46be28091ad903a214a409c57b0f9102263d387c70f921c7c30785ee810f022400880869023003c4098810a3571ea43b287dd0a961caa8d4c5ab0fa6469e49888d49083247c42051a587aa1f828d1c60d047219828d0c6ef0c3e19228cfc5f9037d46761e887daa337142c20a519989ba13a42ae5197873a06728b7c1a30ae6066a004c009000245ba8cac2d90701464e2ba8488a3231d3c3cd518f886e46363178414a3170b4419b51898312037400f8134a30f20140d1516d82c645b28c2c0eb02711f863d487e0a30706c40278024a30313342ae517f8aea15728bec25504fd24064908900a2f7123c24a85130ab945e66e58dc90ab945de30c804f080922ae46988aaa2eb0624099801f01b945ce491885aa2e3143421a841490c703b41c048199032218a04dc169013545be2fb8647225a0fd28b6c55d06d605e28b5c56f08a612d42435165838e00928abc49922c9213e8ab884ea2d31adc15351678c261aba8b2c497054d458e3d4820b0c6e18ec3f051618c7608228afc1b3041545760788132a2b703ac099515981b60a9a8abc93311a9455608681070049454e06d915184aa0a9a8a7c57509e1453646285aaa2971ea42ce86e10fbd45260d9863d0415451e2b784bf090d45164538833923220ca47ec91911f9450e3d387c8a283248c452513f8c7a082289ec009000217f434483f311fa246445348bf926622fa89dc84511ad231687888d691872374462481d903a230a89cc8ab11a6218289bc39b223544d632f844ea267220c48f8846a263197c3ce47db8f521f6a897c009000217dc1f98647225b229449188eea2570adc57851298cce1ab2893c2550545449640f892ca2470274339911aa243044420184f8a20f0e4c883511f9262249288ec1b5036e0e0288dc2550509446643289211145445e87f8b34a22b0d9c1515113857e2cd2888c7a707521aa43e550f98f4643e287dc3b121f5443e87e83de90e32264422c9291089203e407887104a544360e2910b874209fa440c9291101442607c872d09e5441e2b5867d0f754416168910384aa0e841c0510182b615ac0b750ff857a2b7287ed0f11131208e41188bf0a0143ee1658320a1f315ac3dc50f790b2227e49088649043208444f48e1901e23842ec50f581d60092879c4cd09e543c64948926a1df225c876c933109d43ae49c885591ba2152498c933126143a61d08280909724c44998896903f207c42550e782b615941c4816e8b5f05742c383b5030916b62d785390b594396338837b0ab9) (ReplayFast.packedGroup 6 0x1f463d287d08f9f1e943e748cd8f46441a3dcc7a30f711eee3d187ba8fa71e943e948a1883e4b4a42bc8a110ad2136450884c90ff237443f48b591ba236a44ac8dd116920b644a882c8997234c265481791a6205a41dc8d3107522ce48588b29107247c441487d925221f2439c92910e5223e499888e910b24cc4424815920e2052465c907123522e648c88b884a7248c1294831924620c2228c92108a12036490880c8bb323ac2ec48c991d2176245ec8e70bb122be47285d88a7f234429f4891919a14fa447c8c90a7d21fe467853e90fb232c29f44cb917a132a228c8af08a10d86448836090e7223c1b042cf90fe0b3a40ac87d059d094e4398252801f2054007480d901a003a40bc817001d082e0d9820aa06f06c491050338f5647ea0dfc5ff037d40a63d4922490271e9c4095021845647227e7c7a923613ebe03791709c7318c48d140f782ce03da395c7ab0e551f663d487d88fbb1ea43ee47df8f521f7a103c1b3040d08160d9820482f3058c0bc41df8362077a0eec1b103b907660d881d883b706c40ed42038366080a338c7ad0ce11f1e3d387c68f8b1e9c3e247c38f4e1f0a16ec1b705b9075e0d881d6832305940c847cb8f4e1f2a48ec39721f12296036916090cb16748d248358c724a7a061c7a9018513e6038914883e315ec88840c988fa1012045c37506de0cda004cf3d09f201840f8902910ca10f481b814f1f9e03ac0d9803f004a022c48e8433206617dc20b8407258a485c820817b031218847d792e30c8e23b449088350192247479e84f903e240a4432843d206e053c7e78061080e4b148208621082e10cc81992e30011219679e84f9205218f403084150a1a40e2144c71b0e6d07c6810891d0436247479e88a5086640cc21e9037082e408431184f92476471c7e788ed01d62484432891d0c4606ac79e84f900c2101c144813503e2062402d8fae914b408479e9255123a188c0d58f3d09f201844529037255e143420a92310c6a0c2c972903c914b24743118e39094640f49609033083e471c4778923114a4b7c00091e69c7324743118f3d09f201847d7903b0a26145c71c9033083e48ec942503b9f5e016c48e86231e7a13e4030841525b618d42e3903d05221bbc48492a49c73016c71c891d0c4606ac148903b24914b9e20f923aa5cb0a4c37788f703d94b6e79e84f900c2105431a903d123a188c7d7805b04361bbc47b92a4a07f171c3604e3b8e8e202a71cce391e7a247471d85f50bee40fc96d9032a5c708c448e52e18e3e1e0296fc3f512394ade31181ab256e07c2144cf3d086640cc21e9037082e101c48e862306163cf427c8061027200540758fcf259648ea141c28306ce0a2296ec54509494b6e0218615080a13a426e9296a5b31b4c388503b9e7a010c71c891d1c761bd4377903b207a184424e917f08094b5e3738640a59314fc1b092c9119d3fe6377864289f313e481b8ff9029240a296ac04308660212969c03907e94b460b98113003e02e28f4c21b23d113e67fc90291e7a10f403284f8a59f10f4285833ca59b199c355433182f6068a0c5c331031604ca965c20d00fd49ae308926aa20b0f3488252c991ba2242962c0eb25894abe957891c90df225443752a384624a8a93bc21f24ed4b1e1e981a2a58b0ccc09c51e7843606ac8d0829323cd4b0e2298488a5833cf402192bf80be02028f4c1ab05261bbc8f452bda3ca191295dc139002a01fa91dc0392476471a95cc21f23ee4ade8f28646a2c306cc199916087eb0f9c2fb83f4a43b116435544eb89d6487295ac1ab053207ba91dc8ef07ce17dc91d52b3893a157292bc3e70bee495a958c1ab03e149de0d5862324ed4abe2fa903f0bee138c819520780da06cc19992068007000c03c52ad82e6044a927c0d30049492e2b685c29e7b3cf4925924ea54b18f431a9021207a490e0d59242a49f40dc79e9029249e40a481b92a51e7a2474119814502963fe47e7806f01d6485c09c83cf03123ebc02992ad0a6a1052956cfaf2052247430e86390c7a18d419b9021207a0aa416882910dde30241a7927aa557188c92652a98bee187c3778644a54f19a42ae52a5923a18fc1245213a42620b28d2c6e123494a8e37a8644a4d3145493452a190de176444a88eaa45701bc91544a18942157294fc06f0a32105294ec57509e54a6e026840509d64a5a8d4c58523514a661ec819a91f7248c47d529788a6157294ac04301094a4e4908834920b2464482529184de17f42349272a3c7478c161527b835649ea947c03f01092426360886f112a2422943c18902694a169468fcea48f010c040488d926622341b0448d8aea123248ec91d00ca3cf40379246a507195c2f7524d8356086492652818b22170a92ac20d010d410e30386670df61aba81cd0372506020227cc4f9010124768218f3d207210fc814891d24aa48ac9429036a27f06cc89f5255923a40a421f92871ff12476814862f087e105411d902124aa2474915903725024a3601f8080a51748b40655281a50240a248ec23b2042083481484fb1ff201740a490370f161e44820903f0c5247dc38d8763123a21ba944c77506754a1e04284f9807e05047e744f589ea150c27c5285810a4a0e01f9281829e3f3a93fc03f00fd49f601e807ea4f707bc16291e3a3c6219293cc03d010149de18881f0a4d7)) (q (ReplayFast.packedGroup 6 0x4dae14c931aa69701fc7bd802d005e4134852861926d2437487190d921821bb403f8f7b0e222cd4217934aa6d310b406453678c0a49929b2c60b0886032602480c8a6c711bc448c8b311214d8613582c2a66f08e499b44a1893e1282921c62724854d7e0b9921aa6b30ba49ac534d80fe3dec0a8814526994d7622f935b8c0a0fca9acc6030381438e871935780fe3dec0a89084a6ab18148e250e3a1c643329a9c4550ce14d461688338a69f01e48f781eea6874d0c80b43f1a2820fc29a6d017245643329a5d08502a243329a4c43108094d1e31e8206a68b421403f822f1ef54d0e09f8ff6a67f018c93e407f80fe4212994c43d01094c8e45c84b0a07300cc13591d280ff01fc99f90d88a2f017418892b080ff01fc83082170a2e188c21e933d2652190c476889f23124c8c7de805d0946405c86e850d052607b41859038a653145c2fb85f5214a138c86f53238c4646240f793231f7901fe28b843d0a2e01fc11b904d26520ba417390df09ce3fda9a0c4e51fed4ca699f90d904624ca4031808080ff01fc031928f1fee4d0417582e721be4134020861703b94d06031933f21b208c4042932980860104852932920994cfe28b90e38f26438a03fc517267e01fc3c890d880ff145c99f84e3214a0b7c0318231265201fc82653298bee00ec0e09173267a23bc32586430836187c994533f80c64cfc182928d087a145a99fc06300ff010411b807ea64f0b441e68338a3d70b0c8f5864aa64b150428d53218742446a98fd17311de1912933c4cd24cd49562ba92c2a41722b440c81c0a1eb09ac99c4517a64e018486690f5004e010c020803d214a41347d2826b24164c7c86c918d0a26145c92a826b0c0a3c34785933923a61064992885d10c243047de887b1156123c24b83f70aba437422f82950ada0b0c37284c6a63f089c20f9338a417105c21f9339044e436287ad327219a4c7c7de90f5041a4bb287ac061241641848e88417086610fc21c90a521b243042fb86230df219148dd88ef1f4a45040499237114241347fb81b121e9482e03080810366018420b8433087e10e485290d921821be432588ef228222848b18ff724163e9298fd32700c203148e88417086610fc21c90a521b243042fb93210df2418484282310c9623bc8a0807f046e4c7a99ec6f90dde4ca699490c0a643105c990532385264c8a99dc04101014ce630291d322724992992c41926494c9e80b932721994cde318860d266b082410381dd220a076a999c61903b9045e08b880ca6630abc57a532f8c32076a996c43f010d4c86219843926414cae02081d6a653125c86e52b786224ada993c14921094c9624c90c098630cec1888c30a46f00ec2fc864511de45048b983f323a6117c1309236a647128c86e5321a182429410d91b31f794c7e826803b24c946ce31191b2a63b105c2178435214a43043769174a637188c11081eea6331a843885317836618f4989931522bd0a7e14f863722bd40f614f903ca62b009409280dca62707d406d8136a37746ec8b15311879e0ce2987c78109ae1c9c07b530d878a0f92985c5a910fa235a2e3c5c7260523ce3b188cb11e54c2612e85eea60f152c2a984a486630f64198527188a6116c938530581ee0092981c2950d814c062f186aaa5ff167c0c852fda2c611949164641a25a190297dc5a3034545162fe808d006a09bc054914507e5488610d9220a5f3019403f52f788c6473a916d22d09614bd62ba92f388a61212978c3d107014bbe2d1819ca5db018403f52eb908a439a974c5f30de6190293bc05d24ed4b964478842a367462437c91b2a443462437c889f24414b8e0b9809aa5bf17dc32352db8bee4ada969c45323854b4608480f6a58b17d43235163806a458a678c6f90c952f9e37284b097a32f445f3811919e12f4608e811b17a14b0689683eea57320dc06552af8b3e0f3c0c852ab852207ba007c00f01954a9602192a38c161012872c29121c94a7e1208086a52b4a2c0f5529180864a160328080807300e4920524d85a603da924c2d701ed4106820902b0436407a91dc5c507e5003e41c800ea46313c42a98486a45f114c243522d9172229a912c4050c2a13ca910c8ed0c97192c2e28648a3f71be462251e98c224b0a8f3c065231947962d08190a393115c04d51c588ca0fca8ddd12d22e946ce8f29174a36345d42fb8039234b23bc8d1d14124c9467e22d84a4a313016c148862303dd45d62fb8644a2e318d420a50498df21bc4824516388ca473a8b0c79f0e3e1e728a4c03108ca0fc2890c5f50c9544463088404a20f195c3c587910e5617ba87dc93521f343c446650e5819648b40f750418462085c811503d8c6e081a81dc63d082940e603392309267188c9174929808a4b42491c62323d124862f992a2923f188c8f3491b8c464ae2223c4472529246603391749217019c8c449078366458a475c7ad21c923a602992aa91cf1bac94848e580ae493246ec1a9233d236e3d191ba91a71e9c8e247c98f9246ca468c575224105be0ad816e830305740c0418782ba061a3dec7a30f79070e0d481c2837b06a40de41c1835207020b8c15b02e105b60ad816c87df0f9c1f743f187ce0fc21fbc3e707ed233e1a090fa830b05740c2418382ba060a0f9c1ab03e507ae0d581ea83df06ac0f741ed835607b23eac7a50fa9) (q (ReplayFast.packedGroup 6 0xed41ef5419a832119c2318d86a83336242348ea0a82f505c10782251a91505e71682191a895056a0a8227043638b2a0ace41041e39a2a09c36906f60a140b38169004a36540d88e4504d62522a08c16702d2503e0d98024a63f089c98f88dca81b05446c6540b82ce05a44f08024a81309b46bd54058366059c0b49405046634d4a03c041004950160b481670c3e06cc012940382d2059c8c18d870082012c69a8d77084646c2a00c57711a70e944694f7b8c7a01c47bd53ff814a05c2346c68d0d3217ba9fec6110c1e13ba9fdc563221e1eea9d6c7f727594fe62cd8775025e146a9fbc7f7075615fc9ed91430e764f929fac88911354fce3d6866d0ab94fc62b29374a7df04443a784f4a7db049c0968024a7d716143d2815b0aca21f29f4c4cd0a5213c29f3c25b054d4f9634b868b0bdd34562c185851a29472e1d5857f0f4e1a7425b84530f96472c242484f909e16b29f1c0b302f115362a9854d0a354f8642785a8a7bf12dc93a53dd8af21fe43a393daa7331e8c9cc53db87561f1a9ecc57f275940967a09047044240929ebc61703bd4f561ea82a98eda16643ee42a585520dbc15253d38fd61db481453d180d6105246dc56126f2236a9e7c1f506754f1e3f886d1278d4e669cc87baa79b07d49e5c08b05454f262c987ed278f0f543ef52458ae249129e2c4d501ed4f0e41a903b066d4f0635d93bf878616343e953bd88b6026a9ddc61303b54e0e07c9382a48b20048a145e58bca49129dcc5670f754ede39390e2a76b03148b4420380da080a0ecc61303b14ece3b787dca7631e943d18d24a75f07d415153ad8756450a9d5c56711b54ea61af826305e14e9e32d8248a74b1fe446948c983fe486240bc81711914e8e34d868f0bdd4e861db87d0925724ac280539f8ae20ea42c987e707a2450c3ee87df0d264e3a3fec3a90ff94e7635d87d2a7370b4418153938e8e4e4a9ccc87f12594e5e0fd8334a72b13cc2a98488a7270ea43fc85710f8d225644a846aa723222442947fd8ae21ff29c7c63301114e3649887d2a6f70b5c26880f68ffb1ff49bd538b84fe184c0ee53898f7e0a029c3c1c506014e1620785eea7071cb4181538181f20c129bfc06900494df633d87b4a6f71a7c8a15379925a22d42d2537780de456a9bac0ff02dd4dce1ba8280a6e31334277536f86de0a0226dc4db0ab94db63b087d085c70b2c446427385c609ca448c89108d524ae4618938912b225449648b38c2e0762237c92b116611ba9abc27f269b0964355534b809a44429a2c04b03ad4d0e08a875706714d060fa82a0a67b18340ec53358c0a40e298ec60d0082076a8f3c43f23cd497e305925e8a1300ec9ac9139248101fe28484a300fd468e2e281eea1c703b416e429f80d20a7a86fc02d10b6418286ec6230bf21be432250d98b261f7281ec069207943362038138a18302340f590a5818e421608f8810805700ac2109264a09b011c0ed4ff785ce06f203fd08500fe4d3486c4fbd84720772391c72305b93dee30c804f2669171e025861705fa077203fc5c700fe3dec7de805304663fdc82690a49fef01fc7bd8fbd00a6171c03f8f7b04663fdc03c882b11ea4cf43254ff780fe3dec0158ff709ca43322e3c50900fe171c7bd50618bf240e2826c02f0bee01e47d2d1a3104d192643d82c28b8f10a424b90c08a13438c86c90dd268a1424324904d0b8e3e9480bc5f90c3e1bbc98f90389e1b00a402980788c93192441588f50a12438c86c934521ba192c3768f0d2181192632490170a12171c7d290dd21c6436430f934500fe3dec86f805100ae014c8308fbd0932430437691bb214a4a2c866d35721994a2e286842f2075437e284807f1ef6171c7d28029268a01e2324c50900fe3dec2e38fa500524d1402a80790a12437487190d90c3e4d1441588f521be43043768648a1bf4a2c8268f0da1be42942168f0ca1bf209c8a0850900fe3dec2e38fa50052438c1fa90d89e1b438c86c90dd105623d4284861f268a45dc23c84710c8e438c86c8f0d1e1617d486f84dd26394a2e87190d90bf201fc7bd80550a12171c7d28029268a01e44139173207114269458509202d4c7624a855ca517171c7d290e321b201fc7bd8429218210ac86690dd1f5e18f424c90611f7a015c14c808d25164daa284d0e321b201fc7bd842b219a108c852813f2681141e28485070ab9171e87190d900fe3dec2e384290856108c86090cd214a4da42ed84e51f5e4d0a989c45f07e5171e87190d90b8e41342fc90dd0c3e4d14989931d105623d4323531380fe3dec028805500ae014c80b90611f7a438c86c934521ba062490784990e221bbc5678b35080e4c4a98ed34b268a01fc03c8f7aa62f01140b986b105be482c93245c7a6964d1403f8f7b262e3ef40298079262e3ef486e90e321b2187c9a288251056240447a86ef0b8e191298bc04701264db47fb934b21ba438c86c849921821bb4035861f268a01fc7bd8711159e2cd4203814d219a4c7447a882b00f2015402b9017262e41829b6c07f1ef6011c0d8936d1f7a01ac049802501d6405c02a934b268a01e441488b901de438c86c90dd1e1a3c2c24c84a1218205dc37684b108be47fa9b6c047269601fc7bd805321ba438c86c861f268a1bbc14a8079105220ac43d88f5058645d43228261214a17d481b82fd21bd) (ReplayFast.packedGroup 6 0x15240b482c11052374c8c1804b0396122c8a28c6508d25012632c16316ea319407f8de30cbe1e4463f84211bd545162a4855709ed374e039823e97f70fcc484d1ed00f120a6160826f00e60da41bd82851052505c55e4829a8220da41bd82850ab6059c2a481692306012c99e848b105209bc72c8e8104325102414c26f06d20ddc1178908858309bca08836906f60a142ad81670a920ddc0b482c1045e20a45fd918300964cf424589098606300c3c684691d7920a611c8bfb05830b0411c8e30858306fc315941106d20dec142816702d240f41038e3123060b043638e39082e36c4740846922890b061b483770096183499e91f10e7e0c0a0dfc1bf105208bc6c185490ab650441bd8371058206fc41482251212122c1538369050a374c1378ade91ff23fc45583f29213013c38c4829837e5044414890907da44f474ac2231a9924264148d3504de0da41bd82850ab6152424594391aa120a6a088043037e20a4484913d04463a02484c37b28220104a0485490ab6010c24581bf004e0da41428909287235ea484c6eb044624242348d82921317f4332942d0d1120a648482231d2906fe1bd82c1051650441b48285105206fa484cd65008239220dfc02712121bac0df8d35008601046c394091af617f416191d323d745cc43c41bf8dd609bc161887911f645cc47381bf227b44f402780431a8944f66a880411c6924262ad85491b3235941378043091650e4758482986f60dc416082a7051650440138829281224242ff91d310ba21ec16186eb0dee50ba414c37b06e20b0415182a728220da4142855b02ce15240b491830916012c0b4816723060a2c013913d23d61bac414942904de0b0c43c88fb11ce5016a1b8de290531bac0b48167230601e44138829228221ec161826f1b0e35dc2fe802b248236346ce94050f2236428f5c28b1b323ac41378469180608e477a86f5084647aa89ec16902ce460ca12805502d2059c8c18165287a44f409a8055227a5114286814b02a237aa89ec6eb0cca35e489e8e0aa88b1bac3328d831d0244f61378469227950960039429284a3ac420e942f89323b32a14cd87083a12646c454258dd609bc1618879106202a46e9c49928312426a048d7b1c921bac161887911f6239c71a8719809a194e6eb814b1c610b0648482c10ca61c646a2836906f60a14a048abd049238c45fdc151028a38f49158dfe8e33351410694170466081c3188e408ca70b044848653041a505c1128227040e18c46ae46538ca60b041b4837b050a504448494290dd650240b48165037e217443d94430e32037469c47198ca60da41bd828528222424a14866528121bac2ff81bf10ba23f4344846710f6510c473816902ca0b1ca229411009a1c646f3814b1d091c660b4816501ba0f640b18165034217046e9465385820da41bd828528222424a1494090a9215442ad855711d6009c6bd8d350bfe08948e98859113e2fec3298d7f00ae490a329c6650dd635ec2ff8027044a474c8b988ef10b206a400b836906ee50946c8863122be360ca178d8707ce511c47087190bde18243298d9d06020ba463554478c4a367c8cd940ca85f360c6bd81a9002e0da41bb804d0c1635dc17f85ef05ce1c644f48c5711c2189435f8d9f0eee31baa12c61f0c8a108c2158d871b1a013494594039aee317609f8d7897f70da41bd828502d20594a128bfa85830da41bd828528222424a14940918ba35ec160820d044e083c6c894031afd0b062ff86eb004e058c0b291d310ba21eca098d75052a4a641604c5d8a92156ca08804309160da41bd8285121250a4375940902d20594a178c5d037e217447e887b11ce510ca22c0dd1b69510e14a82c298bb010c0b481651c6a11a462e829501ba36aaa17c043285e50e471a542f841a010c113820f15be11a475494031cb950a6a04855b0a923664724942f28863594021848b1d6211a46018227041e50a2a21d42f044a2af2a20c469180550be2ff8d99041a06fc43088ab285e010c0268d65287b50f46fb543f88ce2b7aa1ec14b1d2950be6cc80271d6211a41fb4909a8220da41bd82850ab6059c0b1854902d2460c020804b091624247588d991aca37dc234826f16ea50bc0e5943b81fe3192a17cc03043208cca14ce711dea500e3188206921315242ad816902ce460c245941100820da41bd82850cca1baca14942f1a6a24246bf82070c3a18c46c882332805242610c8908a85f09bca17943988d22b7aa17c26f1aa250bc72e82070c623aa41198abca85f0a4c10c8bfaa853012c020816902ce460c0139429285e35446f1816902ce460ca1bc14b1d0150d61b88377082e10a42158ea11d4a50ce27c903b0c7a3ebca18c50b067150be23485fd11ce50b647f942b91560fdaa14c20d0dd619940208d35121235fc11c8d910c3e500a484c2930c4e015c48481eea8235084a08836906f60a140b3837102d250a4a0782a2a8535024a05941302ce05a4a079422a84b0a5406e8d74a8135094a048d94a84b09ac1378e44a847508c14a82911ce1508e2ad85510a92155c6d6829322f1504e0b4816501b95046a10837106d20dec142941109460a84a09816702d25094a118024a84f39741488db4a84b35fc6ba8d7b052209b4a05542386d20dec142941304de2522a10c16702d25072a0fd1ef00f150760d88024a837)))) (q (q (ReplayFast.packedGroup 6 0x4aa475250df80a601546de8faf1b4d3b560148f0d00f236f402a91451b4d3b4624b871894bb1c6441480a11b3e297476a8e3c9b3f363452ec49728651c66414823301421c646c68d890df2367a38cc55b0a9205a40b387192306121c0038613036220a401486ff046602840128a5d0cce1abc35581c721be51344139141159e1be47508ed924821efc76850df8c7e3b0422791fa94bb156c2a4816902ce1c648c1848710521bfc050863f14ba1be486f8ea5089e119468d50df814220a438c8a5d0df2515a52ec16902ce460c7608ecd1d421bbca2847199052028438c944f1da91c6641486ff046602840b381691c7a002437c90df1c92187c8dd8e35085e297438c8024a1bf002437c80a11c7a20a437f8233289a209c8a091631c6a10bc59a46ff90520284a2481670a92155c0b486ff1daa38f40d89183004a012c2784ed58466437c80b80531dca128c6de46ff814220a4a24944f0dfe45146ffcdff028a38c237fc6ff000e20a405094491daa1b94a2bc16702d206c48c1802500965144a2acde328a7451409f8e0aa8a308cca2988ef228251448b1813f228a383aa29d2a925fa3b3276ac6e5289e00a4119816702d2199c37e8635289a209c415914111ea39540d88613230617bc75e916322ea49043108ed10e3e3b52a28c16702d206c48c180250096379c8b18de2a89b00a4786807900aa4514a26544f8466437c80b805300aa451470f944d8946369aa24c6e5046636346cfd44d1af617e40169449104e20ac8a088f5289e19146c3861f0c4210bc6cc8d9f0a1645c2a27cd7b005a17e4932544980f20154a24544d82ce05a40d880250096512e6bb813f289345146bc46ff800e1bfc3728829046602840b3816928923634772861f202e38f48c18ea522ea23d44158f0d093236f2a24c0070dfe50ce24c843506f60dc41bb82a715e250cca1148298142356446e8828a4af0a545784829a4ae359437788291aa234d497e8d54a4af001c6b886fd1052354469a855b0a92125c6aa84870df2119459f51c7844e4182414cd35000e0dec0b3836902d2460c13f8d4504d6089c80b8d650cce20a437e8d70905318440b381690d5e11ec6aa86f9190227e41fd80248143059c0b491c7014234d46a891831a8a089c830901722e63594477816902ce460c6a282272891028605088289e27125c750482982a23a02050c23302ce058c0b49183105235ec2fc802d014223bc8b981c105be051c0a68d791aee393e02686b08143192c8d086f901423662414c82902d2059c8c181511c6120a61199061202e21848b9882b11de20a43254d9f8466367c72790df202e014c78984a31b9d471ea26823324ae209c415914111ea192ca2591c6a4af51341199257228223bc32592a910531be4a278d891d9a3c34414544f892e12646cc8f0d1b9151366a685f70462513432388ef2282054469a803524c95136118861f289e23bca2681512893192c37c9448a89f188c118816702d245048b988a102a234d46a48d3d266a06cc6a2804b004951360a88d64a897187c2fb86f924b63594a24c4971aa9511e33391f0a88b1844a1f54418c42191a220c611088250fe23d8404a8531e44a14543b86262852a1cc78d09dd0fc603c83f1104d50de00b860706ee155ca16c6fb0cce441c330542b86d21524384847b0f221774a14c7930f8d505e1898c1ca8231d1c27954098dce190a6e9c1c3124f50ac43042c1924e0fca03ac46515bd001e003941100ea3584020836906f60a14a0b8ead1b2a502401f8df30a92155c1608ec911ba13c2160c5490ab6122c23285fe80eb001ca0894171d5a365401380751c8a012c6e98ef10466108ca1484a31e061bbc30f91bb058150a60039411282e3ab40138d9500ea39140258dd31de2108c1198dc51e1a209c415914111ea458c76492a9092e3c0a6e9cdd31be550960a58e909ba7053409f8dd31dc101d6112933510c222ac4158859252601d478693550582371203ac41d00ea3b2424b84991e063714a0cc08d052a032aa0bc043009a35846f9814d1dc204fc70d914582ce059428681349ba748ac70d42c189323b22003d4111ba6001c2ab8549037f010c01f84f0800f50440df80070582125c8a25405811a02a28a2c26f06d20dec142855b0a9245126e9c36906f60a14a0881bf000e0b04137855b0a92374ca029145891250fc6aa4dd38582156c2a480430916374c46ec16302ca23726e9c04304de506456f48dd8b7a06722ffc16316ea00fc020836906ee0bfca1d42c1804e34d40218041007e361ca048d7b058236448a287910a92155c27842c1844e237443088ab25ee028624b8d88800f06fc0039411004e059c0b484971b121bdc05091831b0e50642fe841d01f748b41f940a1800e362437b9411004e058c0b294091af617fc11280a110ba21ec94c82c6814350248e98d7a800f06fc24b800704de06fca08836906f60a142ad85490912374c23394191d8a013c11980090352418442c84a31b72014c0504007837e504416094050ab6152424482250bfe40e442e883310b206a4137802706d20dec14280070143009c0b18adf1516252c23394190142013440680fb1bcd001e00380530152119c4145405892e06fa6e9c26f06d20dec142855b0a92122456f4c65829a3b02414c4a31b710b06137941106d20dec142855b02ce) (q (ReplayFast.packedGroup 6 0x39f447291d693c720e4053862f0ab6059c2a4855702d22db44f181b123060094243804b1cfa10ec27849e3800e029c5b686fb0cce20e4303855b06f60da42a4827f13c6121c3574b6d920a06f46a488391aaa34d4053837b02ce0da41b881690546359414986f116da460c218827f1a8a09ac62d4b6d9aaa34d42ad8549090e35442328c11195e197465b4905837a352410b8d4c837b06f438cc219045e3962331c14d1cc906f641c80a70c5e001c303855b06f60da42a481bd1afe015c3318719090e37246c38079104e20948a0889f2486366433386fb0d5e1aac13f81b1248217bc39d8d9c8e33198c0de8d7f00ae059c0b4918311ca1c646cc807923de490a331c1bd10723624053841d084e361c6c684e52456500a0dec839014e18bc6408663037a39842138e6509ca48ac6ed813f1c0506f641c8c81082e029c317866311ca10540de8ecd084e1d02472c16902ce460c053862f11ca001a3a0cee509ca48aca1941bd80ae0da41bd816902ce460c13f80291072058c1b881650d6e0a4c31392430546219c434917310f606f421386f124f60b0c1ec826b033e149c71e41bd82d2059c8c18163001209ac0de8b6d281603fc0268de68cc7105c41c80070ab615242438e7d2292473402b82932486219c434917310f6198c360841d022e0022360cea11c6a1bc49b0466380ae490c434890510f6189c149860702ce0da40b185510a9205a40b281b1004a1d04372870724f61b0416183d90cc609840cf86b30b861e443e34741882e181c33081c70d5e177433187410d821bc476084211d414736730841d1cb94526766841d1d6139f6003860706f6059c1b481690cce1bec357866104fe071ca0e4c819072029c31780070c0e156c1bd83690a920ddc2ab8c81090e39f433386fb0d5e1aac13f81b10bde1cec39587870f8d39f6014816702d239f40d880250096473402b8079104e20948a0889f24863b3475891491bed473673e816902ce06c4012804b20c3376c09f814d1c0648ac7324e7d805239f47308e5d1c5a4cd477ad13926a939f6014805700f2209c4129173113e490c72493351d61320641c80a7000e0dec0b3836902d2460c218827f13c639f402b8c809cfb05a40b391831dea32067308e711c5a1bc41358c810e0e39f277ac02900f2209444f816902ce460c9218e4904d608fc60049e38c5e239637d823f24bd029e41c80a106f6059c1b481691b2235747628e690432029c754918304fe3904121826b1579029e4f18ef500ae08640148465083a01e441388252282227c1f985c511ca029a4f1c057043200a40b381690de20a4c921886910da21ec41582c300f209ac20e8e4123063aa241cc0a1092e278c6c88ef51aba41848fd8e690432015c9218869107247328fdcef502ce05a40d98025009a012c7548e41044a4cd442c9293239b473424c8dc0a39b014ca0c50f584d62b52830c0a113c63574746cdef02963a327c9c62721c93b56014822521e9278e317837b06d2278c13f80070e12181c0d8816702d210dc01281c70cc13726014802f1b0d278e6e489e29da3201c0ce4dc982c6059425a819c94bb29746de8adb05622ca26dec2af056e2b9252ecad515f20af457749e394ba001c4f187090bba15242ab874109dd367e112822f1c61315e1f2819e94bb001c38487470bb9278e38485490aae11ec221934b0bba50aca0849dfa39a02a2418c04b09ed204687b81ee8e830da42a494288e3300b40148d7a822f089499a40a789463702050c0a7092e001c05386670142105c1bd816706d20ddc2ab81690dfe18448c1827f022e34d46a28d5504d600cc1139061084a21746ac88330c6a128c8b88d390a1650144a4845f0bde1acc220c7410e55045e1b4837b02d2059c05086ff230609fc053841702ca10ac11984291d8236247c98009035209ac83084a322e221646dc850d12962a940468053022e383a053c0a102ce05a4053844123061bfe37f842308523a8237fcd5508363542220c0a70142058c0b284411a6a35946a28d550dde09ac1139061084a21746ac887b058e0f640cf85bf1ae111060b38169085608cc21184291d423b046c48ecd00121bbc135906110ba21ec16182931cc206cc94580251c1e013409f8de6814f028420b800706f60da437f827f0e3210ac21180a71b1a361c23d934b2895029e0538eb108f64d2ca1e40a7893208cc3778441014e38f44088dbc88831bbc71a88111b69029e377849904660da41bb844108f601342718307014e375c6d2881184d641848f59442814f0dec1b88499054e058c053826b1b560a5454680a501fe325a053c6ef005208cc52e883122e6471c6d5808d00a60a5405389df13c6315c07e881094bb21e409f94430586369c9459422905345cc47786428e331bfc69a8d651a8a1bbc135822720c2217443d9443093234e237fc0a106f60dc437f8d351aca1bbc24c8d39054e0a5438c820d04364d1c6a4471995f205a40b381b1004a058c25b8abf151a2bcc0e380a515a91bfe0b4816723060dec1b882330846361c758861f09320a9c6da808d00a64394a1a8e5c81433b4441480a10e3229746cf816902ce460c0d886ff004a012c119837b06e212648ab8ed5104a20ac44f88f523f610d4a248dc911d239c431e8faf2865512637792a919620a546da54339bee04fc70f51fb9dca) (ReplayFast.packedGroup 6 0x59c1b4816306ee05a436085ff047608dc13f8025007e01f417f8c6500ea106c08b8de3151603fc56b40759d5239041358074905344e41f945ff8bfe1be4003809f0ab6152405081b31b3a121c3248637037a081c360837b02ce0da40b48025008209fc41492fd0082058c08b8caf18ba3002414c6f908361b4c08b8caf180d17fe003809f0ab6152405081b31b3a121c32481bd0d820dec0b3836902d23aa42328025008200fc13f8e411bde09ac2ff46c1813e192400386c1105206f46c84829813e1b0405081b302ce05a4a0381b302ce05a40128d7b044e00fc6bb8d7b06d20ddc6c182ff05ce2b02360c0a1013e06cc6ce8d870c92001c1b4816306e20ddc0b2823b046e36446c18d7b0df2106c455803f00fa35dc17f82e719b2066c37e83e48c93028404f81b31b3a2184324820d046e20a43608d7b1b2236646c3803b0bf2106c8d292a88d83028404f81b31b3a2184324820d046e20a41b4837b04fe156c2a48487046e06cc6ce855b02ce058c2a8816902ca009403e8c65094a037414586c100ea106c62b48299b123a847668ec500124cd430f86ef0bee20a2324c8610142027c0d9816702d220e443b8d891d9a3b143779347004a0a2c0208009044e471c324885c90ef028404f81b302ce05a4a0380a1013e218441c855b0a9206cc6ce848706f60da413f88ab007e4d1c145887700ea1b067548e351d6232bc36091eb238d21de6c88d87083621da657cea9044e38d2455c16702d2009241cc839107606cc6ce81171156106c6c88c5784d63902455c1b31b3a045c0b38169004a009c01f887704d611947209049245a473a43bcd7b1b2236646bb82270df2187c8d848618142027c11d932c907736241358008822f315c6c3409f8e820da41bd887704fe045c050800706e20a84657809f284620ec4c5826b1902471c43088ab1a36458ca134d1b92923672640cdc1052239a24c5ce2d052236aa41dc66706d2152430386fb0c56346a04fccaf06e20dec150836910ee09fc003855b02c615442a48c810bc2179c2f589e1131609ac04f8e2d1b56016c25280cb107621b46bc8e2d282a46247204c81822e32bc1b8837b05420da443b827f0142001c2ad85491b3a121c6408d7515aa09ac71a841b1c8135d62ad85511ae936760b3816900860092640ccaf06f60da443b827f0142001c2ad816702c615442a48169090e009464094151aeb410c2524caf86f60da443b827f022e0284003855b02ce15442a481691afe35d46bd820f094a36740128043090e361c6579043236636426cec37106f60a846bf8d750522253a6bcc6fb1a371ab43718747196f1f8c3e34caf8ab615242438d872086106c6c84c8198ba31965978a95014a2b7262ec07d15122b240528abc98b71b4c1514c5784d638d243bc0a11073059c0b481b1280d045e08b874186f60dc40b4816501ba110625182a287f7059c0b489c70049056637e8ed8822f39846c480a106f6059c1b4837102d20a846dc8291129e0094020827f21ea0022053c23f0cc1028605080a702b2357408b816902ce06cc012804d1bde04fc70b928b029a3b7208bc0a1107205646ae80a71d5205a40b381b3004a009c6c88ec5022e39040258e8c822f107477a811682b305a40b380a70366009441c800706f60da41bb85570c0e056433386fb23e206f411c827f0d5e1ab48eb83fb20761d9c22041bd8c0e199c8f886fb0c7a156c2a483770aae44fc92f8769090e1cac39d86aa82b3056441c81bd0e821e4c1328d591aaa10646a8474182b206f441c8d711d7a107476c426584ca3a9420e8ec084cb10842138ea0837b20e40de843b06d20dc413283e50a9215442e1816302ca067a132c1bd087605642a48557287106f62ad88390a920564243800704ca34d46aa8d651aa21bc423281bd1a35099641c855102ca029c003836902c60dc42a48265047238e489f870711ca170c62b426582b20dec1b4827f04ca48ac3a088771daa2dce74081511d4921de71881511c791d06a068d8284cb2b7413286539af205146c1426584d637fa0acc00702d2059c05381b3004a20e42ad837b06d215441bb91830862013413f84a510ee1d040ac82ff04ca2dcc135865296e7058c5b98c6301fe37ac0a88dde84cb35dc0a58d8282b305a40b381b3004a013421891830aa20dc48cd87e102ca03140ac836902c60ddc17f88e5155e2a5456e8b0316722c4c1c782cb0f4a0f0c2c6818710a221cc13182651af51d0641c8007014e0da41bd816902ce460c13f88770366009402687411b1235dc2138d8d245631723a0c16902ce06cc012804d0e82379c6328b6da45604fc707474182d2059c0d98025009a109c3a089e389f223946f5890582963a22472c37106ee466c91583388e831d040b481670366009402691830de223941358e3d0f263952472cae50e0e23946cf8abc91cb0da41b8837703ea0bfc1f28ad915ae2b6c1a08e9c90ef05a40b381b3004a01348c183ed1a6a35546b2913d0de209ac69e836906ee353417f82e718d606f63838d70814f20e41bd816706e205a405381bd1a6a35546a4890513c623941518d650526189c3788b6d23063514019826b058621e443b9173120240fc8e94b6d9a92355469a855b06e215241bb84871aa210642328d59233648ac6b6833f1a820c6c64f48e593c6105c41c80a70c5e))) (q (ReplayFast.packedGroup 6 0x1be41fa84a31b3e17dc8d2864a9b3f38d46f185f91d62187c32288ef22e6408474043f58df201240238045018e001c1fa8e351bc636d42fc805300f2209c415917311ea070432282ed0c42187c75a8eb91b3e3ac21fac6f9018e0fd40b288ad228220b4477807922ea014c02a86211b4e373c19992289b3f199c38f860f23e1198e08f8d89008a00446c380c71b3e01e402b80551bb6380c8a286629b3f047c6c480470092005c6c380c7105623d46cf8da5105623d44139141018e001c72e8c810df2199c31a924122ea39d4310860f1cf21c7c2f74da5818e20ac47a90dc9b3f38d471685f70df2188c3224d899b0e047c063800702ce05a46578d9f08be120c6d28dab00f2209c4129141113e473c71a8e5d036223a4012806b1b1136ae0b3816900a2015c01281b11c59369608f8d871b3e32bc03980c70372090c6d58da500f136ae003848308be031c413882b228223d48e790dd1cb936960b3816900a2251c0124d9fa3fa047a6c3c11f00e6031c003816302d20004013802f005a32bc37c8d9d09060304130827d1c5a19246c39221094636226cece35048e20426cac2610181364623f84831d41361e0b181691d62361c7244d8982c605a46da8dab1b0f120c6c1c27d018135866c18d610111360e2a8837106ee155c39587bf0fb935ee22f8d798bee0fca6b0c6670fae1bf43714d35885a511208fc07500e201cc123811e990339a473892a91cb91c662168718905345343dd471988f645da08fc07500d601c4063811f19021c642058ac68e33508c21484971cc20a446dc411f86e201d4035837b00e20a8455f40c7800e083410280c710521c64408811e8e3308cc1128e40818f0814063820d088a357440882271a8908161068d611022031c22282050e321e2c1178d34840b081438cc20d1ac220440378074840b08346b08811018e111410286310e31081610686071ac2204403a801103ba031c22281b106f60dc41bb855706721c640348205054e199c2f7873f0e55204602388109ac3031c6cf8e951a8934d670381471d112046309827d03b511f623f91fc818f031c17ec03d002201d20bfc16702d217ac01240c780ca4b2a003c0c71d9211f400384391ac1001e4088ead05fa3914302803b08fa105c0638ec9086a10dc7708ef1045a50946f981471c3601bc98b800682fb05f40bf92c885fb0bf40088047000d0bf6408847d018e3b242a485571a6a358422584ef08fa031c7648d351ac2112c7708e9105fa053c6f942fd82ce058c17e81129a6b06c423e80c71d92059c0b48435004a3b8403781471c3520460638ec9085a11f623e88111ac201bc69a481180ca11f60038d791de2031c764847d1d5a17dc24b8f031022009c01e80471ac23914211822d1b060fcc22f8d7a9b07031c764847d1d5a450447792a8902335e477880c71d92125c781861f08fa3ab42fb816702c605a405c8caf004a12641308e6d03623714722805b053200ec10a881088fb012423e91fc9af70dec1b4816302d202ec05f8047050135e60038d7b1ac235e40414d7b800e35ec6c18e6d0432031c76493651d5a0dec0b3836906e20ddc0b48499092e371478182ab0532303c4e48421004a3b8402380450f2239146f98f07060e0bb46044d839af6031c764837b06e218c48ab82069af7001c6bd94251be535ee1bd816706d2058c0228d7b050207140894d7b82c605a405c4083807a020a6bcc37b06d2058c0b4823d00ea0a0401e80b8995f059c0b481b300e2009242dc6050076216c8e948119022474a063ccaf018e3654253837b06d235de1408d758ab6058c2a48169017e02e40248484995f031c6ca84a70ab6059c2a48169008e32bc03780651ac234d670d81451d21346e0239420995f460c24291fc818f031c6e2809d00d6001a063c0c71ac202740328006818f0274063811f80e201d2063ce6d023e39b4029808d013a3e4c78180c7094e156c2a48489082e10a420e84271de23ab4770860b269200442959170818f02340298e6d195e386c0148f0d104a0a440634caf9cda00a40298caf1a6a3c344138825228235d444f92b10616346a6bac5c50c4618a47788f0b106a10c48e28eac9a6b10a42138ef124563b8268dc16702ca01bc0994caf9cda047e10e8e90818f06ac949889f03de07ac06385cf023e2032632c29115e531762c6818698af17cc110864491573b349218e6090ef15ac1cb87ba90c343bc1ef485d884610ac752483b80e24d1a41cc16302ca066a414c219046639a2360c5bd033d192614991e3248517fe303801d06ee155c315942c888b01d4222806b1a71111603a807100de0dc4062837b0542352414884451a8235241b883771a9a0cd410b831118151116106807500e235240378d35011a01446a682911a820c4494a43fb82c605940ce41bd8c0e198203ac07506d2058c1b88165033606742e083e482b300ec30288292669045e24c8da48143016c872409f8c22010c222943e80eb0284003809f0c9201d408b8ec5047606f208bc0a1013e06cc0b38169280e01d404f8649022e02840d98d9d000e199c2ad8549090e0dec1b4855704fe20ec004822707f600fc0ac86af0c1e13da08bc0a1013e06cc03a837b02ce0da40b4823704fe20ec01280091d0a0da41bb803f1bce0bfc1738ad680eb156c2a480a1013e06cc6ce848706f6) (q (ReplayFast.packedGroup 6 0x15442ff8117094917fe69c88dd0ab60dec0b3855106e205a46578d4905420a4450480250bfe1292413c02b000e111446e8d5524d63544063863f0df2209c2fb801110b623bc95486451aca18848b8850b1ad9209e0158445018e001c657882690b745042fb802724c9209e08f8d9f04863112412d27900e91b0601d89048ca74904176920a87e300ec30291d284cb059c0b489c90049047e0b1816901721a8405d402b8056047c003855b06f615441b88caf04ca01d403582a118ca129408f83f10056099403a806f000e110c32986c108422dca360ce13028a3a22329c36906e21e4c1f2816302ca1b02132c02b195e0994035874084cb0fc420b800724d600ac657811f0c5e0dec2a883710542194c33386fb092e319437182650f26466c3ee46538ab615442528007005611f21f8c02b000e047c063837b02ce0dc40b483f11b0632bc21b84990542125ca118a09004a0144037847d06e20dec1509423140e282c1bb8079104e209444f92930ca6490c6bf8dad1c06364419a8c9c8ca7156c2a885490aae366473891792182387a1f8c02b195e0fc43a0802b195e194c02b80531b59194e1b8802b195e0dec150816902ce0fc401281b10ca6047c003926d018e22ac37d885b1b6a397414889091411216e0d8811f000e49b40158caf018e00bc03c8827104a450444f88e910b6117c9ad83f31316468a42dc0c7005632bc08f800703620dc41bd82a10c5e181c039816302d2030413080a710b6262c484c65f139123a60b181691c5a2424474885a87e3194c08f800724da00ac65780c706f6058c1b8816900a201bc03582a118ca22ac13e80c108be358401783f09ac3382c0a28e8098cb007431786071ac122ae6d28c651d4222ac017941e9b4b058c0b48e491d6200b442d807904c2209c060914126b931960b181690de2319413080c108be2424921932310d124267168e5d005a24249ad4c658c9238b442d8e5c8ca7031c01580751b5636940288007023e181c1bd8371195e01bc03593490542372403c88270ca60ddc1b8833502ca319472e8e031b5a0f9c232808d12ca2ac48428b1498cb36c40a28e0b18ca369a6d8ce811b6231962328c649b5701bc70781451d09369603a801d0056001c08f860706f60dc46d2862f195e01ac1508af12846358633386fb0dc635842f74da5a3ae10c408f4d9f82c605a413e80b89b0700b4017816302d2110c6e48e3508fe360a6cac2391021364604690a49ac315441b883770aae1d943ee878d0e5524161f9913923a5110e221944491d3117c6ca46638c5e004403a837b06e2198c1fac4a30541045e31594368057004403a811f00e6001c2ad85510c5e045c0f0885d005610eca1b8741094900ae02b862f008e011402480270022001c063826507ea00ac6eb807910b6209c41282612282227c9ad924308be410c6fb402b8092099402b8047004e031c0038079104e20948a0889f248623a401583f31c7a3b9422f885b04c2410a474c047018e001c2e2860503de39241458663802e181c1b485490cce1bec2f786e31ac205b635580b50d59045e08f801106f60dc433188e902da10dc24b915709f22394482801100ea011408b92571bed05b6003811f002201d404e8045008e198c0b68d90920b05344824d918aae15240088075190301245b6c04509e105b631780110ab60da42a8837106ee466c21d94370fc2129417f80c502d9278e1738315198905b60b2816316722a545578b030b1a0f0c1c7818710a2211407f816c91d3047c0088075008a418242ec62f002201d40238709086e23a2331c11f0c5e004403a8047009201cc00384170cc621748e6870911d308fc0de485d8842047c0088075008a01241bd837110ba455c4f1485d883a09945b68de68cc7004403a804500920fd66f1814d28a63a9208fc073000e047c1fa841724d6198c21186ff10ba3694008804528a9198e1fa811f000e105c9358ea9083a3b1423e84211dba00440228def027e451470b43f587ea32047348057023e198c754802f018e001c0b181691b22004403588e91b8201e47208827104a09f48a0889f01824aac22f923a9b230fd408f816702d236447208d9d8362011c0124d91823e32041fa8e69018e015c3318ea9005e01e4413914126cd32061fa811f195e011474648e98cc63aa4302802f018e058c0b4807910b6209c130914126260302331c0070092120c8fe43f5823e01cc003816302d20fd43318027005e00b46578d911b3a03046c3827d1e79198e1fa811f0cc623a46d58caf00923c4a474c11f0cc6031c4748caf009201140238eb10dde367a474c11f07ea198c47480c7000e059c0b48c812306361c0048ecd1cc217e46c44c819cba1d0402b8c8100f1361e30893689903508c64048e9800e364400891fc8cc70fd408f80c7000e361c331801100a201ac23e88e91cc1198e6c383f50cc636ae24b8e6100ae031c24b84a311d336e4a0f88e88cc7361c2fb83ed07ea031c3314da588fa001a331c7412846198c029807919032094415889f11ea4c6c64046639b5a198c6c4c0571245361e08f8caf008a17dc1fa80c7234a361c6f392a9092e37da6c3c0c70bee0fd47d285f7234a18f403c8053029a361c25192a90cc5361e02990df1b71198e2ad85510a92155ca17917887eb047c0638d871b12012402280470cc6) (ReplayFast.packedGroup 6 0xdec789503786ea0d9c1805017819e00927fbc2d50e553ef618083030096076a7d2c3d522a519c622c86709f270b4c0124e8d8aea0fe474684ee9d9315f40bc43078e5a0c1a3bdc77b1d913c362ba84849aeb0a8c78682a68ab715242ad8d7509113cf6024844e9e27447498483809e1b01a41044f0b8fd6262a783c2d5070139a673483069e0715e40bc4ef58702447412c85ee9de321848e047258e4a17ba772c05f09013b861fc84849dab16841eb87e09d9b043c0bc46dd8dba17ba764c7770bdd3ae63f5914a9cfb14d473e4eb58ede2192758c3b1221d3ab641083de9d5312cc8e14ea5874e02dc1424ea1816e495274ac3cf07013a46091858b03093a362a984849d130e8408780b702f13a1633d93b89d0314d40878e7d87f213d273cc5350f3d39d61d18da69ce3043c1824e6d8bde399410083369cd30dd41434e658ed21dcc2f74e618d8a1b2c2f74e5d85a24c4272cc597094939261d081d30d9b095414046c78d8e1b342f74e458f4a46a25b9c3c716e51546215855098af188c62b4e4182c6472a71ec38b27f538d61c693a89c63106c8dd411f883e047a6d3c74f1b4d38b61e0939c9adb15e46b64d6988a635a223ec61f08f90bf665782fc9c3f17d4a2040c78c06031a70dc38f26e9385e1d093869c2700dc7fb4e0f844e405a705c04524e1381e03392869c07015c9b54dff80764ce26fbc05b2555132e1f584ca859f06bc1674815835e2052407c1ad101d094e0d6825288a30fa42284db5872636d26d2c58d1b4936561de8d949b1b16446c64d418b2235024f1c3a513c523761cb88dc8fb316743ec48ab8ade22aa041c065010537ce2bf93ac9bdf18bc92f4deb884249426f3c061242d378e3068fbc9b07086c8c442f98b3e360a076c2f901d9377e027932e9bb70e7c9224dd78afe4f6a6e7c23d26393726038903a9b8b013c81b4dc1878643b4498858d1b4a06143ab81150a3536e62b084ad0b5536d62b493fe9b6345dc935827e9b5b17042634dab821a05e26d3c2d1242136961e187d09b3f0e5c2b5884521e205bc9c1891c9b3307d490c4d958b124db26c8c7690ee61a326c7c59307a21f726c6c453096a1292261c56f0986170a6c3c58d21da24c40c283150fa1360e1e980db032135fe2c285a89adb043c3a784f29ad347a42434d6585a624126b0c5830aca16a26a8c6d10fd6030a6a4cd8f1b1a15726a2c12f255d35062b784b50b8534f68d781849a7312942a285c29903162c08d818498cb14842d64b73a22a0f925b6c5a9234e1f42505c3cd268128262d083d70fb9278e3a487c493171b3c061490986ea0d940e28280920b0a8c153809326fd23a61d09373060123961d081c526e64e1a46ec56b02e11f6636d876b0fb122ae22984b5091121a60b8884d125e1eea42ec4bd0b85216e3f685930eda1f62413c5330b8520963f685c28e831aa4409471f8daa17ba37fc4b725851b063b592608cc70f5c2d080c30fba1b249304653838a0922320c2b7166912061eb91e4864b11d4240855c86470c941ac832281db03b4391455780ae4c6a2a8c5f70c824942041c439010511f62f992d6888b018c11d8446886f479c2cb843f254a15d4266929685fb182c218934900e24634132c57508a6499a08fc21f25b5045e0309184818f0bb40e040c187f2113a053d2bd03dd00ae003855b06f6059c2a8837102d200ac08b811f088a35643298d39014e3554060926d1aa2106417e8d4905420a4421b80c71412009463284a4818f194c17e80c1014e001c0b38169086e031c0d8847c818f00ac08f80c1000e194c17e8d391a920a440538437018e102c1b8837b054208fc132447d8816009221bc55b0aa2198c25240c1822e00ac08f8d59014e35546ae84250df2194c69c8445018e001c0b18169086e32bc6a48291236646246a88869090621ec0608261058510de22285490aae3202053c1170056047c0538437088a4d942a4855716da32ba21bc0a70056047c08b8d59088a031c0038d5d092e3594377861f195e361c0228d511a7a107c8d840a788fa00ac08f86531a72045c6ac80071a92016c6a484451b0e125c6a88d650d82357421b80a68d8317dc20f8922814f059c0b486070c5e1c2442e80250362029a23ec11f00561114003801108f9194e035874105fb047c0158117088a15242ab8c81195d047e17e816702d20194a0780650e82019403a82fd000e367c0b4837b02ce0dc4150811f1316253c012411f818e194c20b800705fa019403a847d23fa117c241816902c602e4130811f02ce04f421f8ea91d42009437c89748ca70bf4942413d8c0a1b0208bc11700ca10f441241178056031c0038163088a045c20b8435087610bc6aa8d5d1aa21be42fb813d195e009c02280471a7a35143298d690c1e1bfc47792a90c8a3594310866723e21c7c6b646ffa28245cc8e783f108be098405f413d885e354421d8d5d0bee10d46aa86f9082e352431191b322ea34e4476889f094601ac6a48623082e059c0b28d6512460a4c02e81ed080e3504185813c8bff0ce427c4117822e00ac222800724d617fc6ae88dd0dfd17fe22286070c5e17fc657811f1b3e029a2ffc445008a34f49158d410282353208bc02b088a001c1b48377104e35749158d41022e01ac8cd87411ada32bc6ca80451a9a23946a28d3d05fe278a08bc8dd0ab6))))) (q (q (q (ReplayFast.packedGroup 6 0x21448eb54a7a29e154c8e154a582564f0aa51c56b1c355286880903105da2472a4fc74b0f3d527644c949aa9331334a4c549b87620f7a891c3970ad621148789122a3af0f0c8eb54998eae146a748c3bb1d21448e46e91230f75516612a83d328b1525e422816ea667013c9995495908e220c1775493908a43c488082eb12394e46091858b06424e440c25491878e0f92a47c2cb0ad603fc70d9133a2660bcaa46c92d103e386a9b3c74b0bdd1ce62b5839726ce237239ac227044a3d5236ec047008a0bfa2e4c7390b921cd236bc6d70db9522e20384c6a9130c0c0258300a90f00fc11f54858032004405e4d87877a361c42154838b1a0f0c0c25481874a1d542bb87ca98bb0f0c62e547f8aea122c2a984f6a8fb50f402082fea8f70f7c8779286a8f341340d24f4d843e3d3241bd173106d51de2d080db05f2114c370886528eb12942598834a8e7096c05691c8a7031cb49c0546f81b651baa38c6b7018a0a92a37c6d30549453e1fc914e919304ac464546da3f61f4a14dc7d7053551ae12d93bca8d306d40d982a2a8af44f4a2b546788b2499a826c3a31d9a043c826543d85fe50f40ed5465896e1c42a31c6130d5951863b087d485370a6c19b545f8db21b7c2f7545d899a14a42ba83f909dd4e1e49893870f4a0eec0ae90ed1262317418b80c5111a092c153545b82560494012545981b60be4a28806d0541515e15293e703fe0092a2ac575283d0c5e1de858d1b4a0c5c0c24f078f563c1aa29c045008e0c12a28c2a7054218de31b8208996f0e943a48cb6a30315d48c0448187ae16843f085190901513e2bf93d9271e199c061544d8e921f8c6eb4ee59dca020288ac57d07464452a25d27f24fa05e2483c4d50ab9042e1d1810b120d42163aa9084a89321040aa5445836206dc1805385894a11649c25295879e4a52533ca670049510e3a79084a09b50f482682fea87f24943dd51e98b1a0f0c876893123d14ece1e893b2a87b0bfc30b8302a87301bc09c540788a612dc25286c5280d4b2e1e792caa86f19cc37f4e9585a23a52a1ac5670cf61ef2a19c85506c150be3a783a3285d3ef618086131f7950be1f2836d210950b6429884102a5457e120824900c6457aa15c57b0d3a1f2aa14c93910aa3202a13c7ff280150963399255896e49520f4c1e903ce205aa11c109060550863f792c8a83f14ac879541d833a50661e483e4a1fb43f448e474d8e9a1cfc73054158b3e4f7aa08c3cb2335503e1e587f307c9503632d8716a6cf21349b354038796500aa05cf451e7208ac7a45407896e129436585ef0d1a185424254058aaa151c27854038fe6466a9ffc87107bd34f62c58d3ca7f704ac09291f8a7d323f4478538f94124e3c06153db85a21d5470b536fa6de0f929dcc3a103a24a929dac3a103a24bf29d6c7e928014ea631b86e2a73b16743ef87dd0daa1dea3a9c3a10ea61a943e251ef8eae04548f753978156026a9cac22f0466086482953878d6e4efa9c1c39722014dfe3509375896e1c4a7fbc4d30ece1cfc7fb4671a74619c42f751eb878616348f593bea1d70f0c875536d85a20cd2772c0611dc90c1e1cb8306a62f027498b4869872e15ac434536b82863cb29b3c92f0f794d8682192fea6bb353c1188d5ea6b71d3c18053558f1a0c129a4c06102654d1e32f8080a68703e417f53418026037299cc59d0fb21c7c3ef532f8b160f0c6ca812323d54c8e17b8380a63b2214421531ba0aa3d341149026a62f207c46e53138742074408582fea62341f48099309828a3dca8e6c39723994bf601e827ea5b724e442a9286a1d709541509127018a1adc8758c5ca577018495d52d780c60822904c2490482018c90450eba1d64efa965c12b272d4b263b78a08a57b16247164e898afa3a22957c25522b14aae1e991029c931a6c724515987a64562952c0b104fd4a563ba812f06714a2e08c83209d9b15e476652878b1a470293dc56708ce1eea938c52b24db13346b6522b85a2471488287ab245549861d8834907bd0c1e880891d01f20c1a92fc5752729495e8fa8736853f16841eb829ea4a30e2c3dc524f8efa1f82922c7490fee375a8acc6d322b148ee34f87f713c548ae1689105079a1eb4736466381861b0c331522184ba19c2483c1cb05fd0a7e483829f1da948663df8304a3371b3c8cd52118fca452a905c69d102547f632f879ea3f73ab449d4d6586da0dd46b251ef9b4a47ae8758184a3d336949a18184a3cb167c36980db27bd478e0db8f928da31b4406151af876e46ba8ebd3bf276a31727d2c6e11f4947368788845074215ac6cf88dd0f76469e1ba809d234d472e3d68259070147161d081d30e9a0c028ddc59727bd46ce35b8710a35f24944978d871d5946a63b7903e9d9302dc76451a78ce60a128d2c8452201468e0e9874d0609466e2ce87dea3131fac8ce504381ae410a8c2c1c50ce61cb447451798ce61eda8b1c65b038a09028a6c24b050145262b587baa28b43c43dd513d81b2493a89cc16705a6440a87ac56b072e43d40b7501781aa405a88ac10b27c543d6892891ca1cb07448ff50df87f24fa2103c06d040d4376082810b004943061ba82a2a14b15d4770508587464842830c3a106ea0bdc13f5049821e0692821c0d10049241e903890700d2120214fc29f120e01b40c8503f8b3a1f7281dc37506ce) (ReplayFast.packedGroup 6 0xdd41bc94531f253b361d18ecca5a31344968474385aa1d0aac5c42321193a560b28e94a6bb4d7411782331d1d562614080470175561e1c48170a01b3d9c806813f1fd556160da8280ab074eac5e146b38c261acaac0c8cb0ec555fe2928adca98b0e8c86e91e3298955f6339802aaa9b5534552557b828a4032abcd553164555de1c38bb6aaeb072c0268304aae7367c55c557195d22bf41578b2ca72b0f141e384f896db16145b64f49a72a3d2410d82311e893d269ca8f49042e3d52ab7c57b090955b61d191e306060c040d890dcaad715f42425569836206cc1225567aace2a92aaec1b12ab9559e5438db51561559620280170bdd4b4616992d0aac7158c2b28561173d1d0e3a19032aac3158c2b08b40aabf182c27744e18026004406e44db89c2136aa11c74328453bd61d08ef49393272415789c6aabb06cc11f540b908a36d23bbc3d10eee53da9f0c58727c20612978c7a905a24bc207bc18901ed408e811955f2aba0854116940aaabf408c11a821f2815557679d8221203d408e811955d042208a4a05555da0a6084c7aa5023a056408c10e8f3eaab7187c32255598a221282aabc06700d24db2aaac5a30349554e57982af15bd55262b19250a34b3a445885197891e499a5ffd1a517fd3e4e88e8f9307012ffe57791972a922ffa750c6a1096e3a82aa5c3b32a9555465538aad05662a8aaa7c3491c7955369d58ab8aa970ec45dd5549855a2b12a62c179004a150c07b539186a60d2456151a5a34a2b5415c8abea6cf0e1c1c58ae6a34b0abc1598abca32f0ab456d4297877e057414b51498e7a4d9a88fc4a50aba133ca2f46d58aee5312195c165065606421c1c397108a43c446e9149013a5422044c3830b3a2c249d98b1901120d1455a93b316322c2416583cb0fba1d5c1e582a927222d12044c59d27662c64584834503262c2454d859d1f9e1b5436d93b3163225c41e587dd223e2d3c1cf8088a23f452c57b859d07961f743ab82a9168a0e3c1dc82cb01fe047419091a5110d4406716911f1d090a5e8768885111a060414b831c870755245a88b09169a2c641c194c1169d0e0e1c18ab50b1a0e449978b45232e0f941b88373078e2bdc716893521e23a141328b3c87070f240c983e515360e0c1cf839b01fe2d3c5719101224a2332aa4d30d073e0e741cd8b09169a2d3c54d8ae30ad65234466554787764a2aaa2c60722514d0602f93410101550e0fa808b14155506327879c86570cac1c052a5838e4a92a27c3d702c61ea41d5911d289d54f61eb92c9055204e2195c32b2a791c96392855caa7f1a943a287c4aa7b03c439382dcaa770b2c9c8c3bb27212dce0918b729d930e9c7644dab8af20e9c0588daaaa730ea4a5f5461877a5182a9bc59b247d52ae1e694aaaa6b43b4640542d877a163408c942d030954ce3ba8134aa630e7c1e294e0aa5f0e14179472381e21c8aa96c3d9034554ae16b8d98aa5304bc17c52a183564a840f6552787161eeaa92c7670ee24e8aa91c57924cd477e31c91dea517214c444928aaa4309341c68872aa3f1a84752528b85960d14945551d8bb6184c8af548ba9163962a8dc34505e544c62979130aa3302c40bc51ef879a07d41e1858d1b3247bc19b55178a561e623a0c3a90e8154561d4873b0f8d544e1d48380aa230724120550f84fe199ca81c6130d551f861e8859d2a061b543f0538f87ae1ea40b2911d271e450aa69c76d29a554361a28320a71f1a4c9c7550b873653faa84c67305050b8e1dc82e2aa0f0e3c07f9495a92a386aa82d4bb0ab9540e2ce85ef0ef61b6c3f05501808a044aa7fc3cb0fde0f92394c72909aa0b72a7ec341293553ee71d81f0a9530f1c1cd94a8a9f348a4358547b878651eaa7bc2d9066d4b760fa83cd21d515062a092dca9eb07d41e69126a8db0edca3654f388720202a78c78929e14b863ce92e10f3d53c63c7872aa68f4d1c11f42db8f560b6c1c054ef803e005405d51d7a1da24c48eb54ed87361a7c3ff94eb8aee450a060c65f0a6a0302a30c58928c1126e38b849b0e1d1f5e880891d01f21f5aa74c3911d093ab61cb8eaca9cf0d3c9ff8e1aa9cb12dc98c53e9a7d21a22756c9351276524c75654e3836206cc12054e18ff60f92a6fc1c7016a0a0aa6ec80507c9536e01e80baa9b3516c9b054d78bb61b8aa6ac11d16e5534e295923ea9a32494421838f22020b9448e54cf8dd61f4aa66c7c30d81532e19284ee8f8715ec3e153d784824f5c123524f8d6e0aaa134c26924051f0e35187450f8546f61e8924e902715ec40987c70d221a8c8de54c98c5e17baa63c57b0d3a1bfaa62c7470f85530e3f192c8811315dc04454c1873e52fe3a385770f8d0a6e0fa8a0b054a0dd414d53cb879a07d4a5f8855127236949df87570d6e4f2aa5fc3c30b1a31740c280c5022a52fc50550c18fde1f723ebc72d283d060e0c18115279e36643eb90c0a3530f448d454bf86ea366281fc3d10ede1fbc81f5449a892211aa5ec7eb2591524e1cb9492a84b0274a1254bb89a2133c16e54b983ea51ba9ebc04127ad48063f7914a96e70ef43b092011b29098e1318360863f0c7c3ea81e10d6e2dca3f9c7f3131552de3968796a96b07fc15054b3864e0a82a58c25522360a0402381dd8c1a0772a57c2d9295b1cf481954aba1da24c48f4837523ad52a612a9123126a)) (q (ReplayFast.packedGroup 6 0x1dd48334f59a0de0ba481a4c8386a2577483e8c8320da343421085751e1a3d64041848aa0eb1e1c3c587850caa182c32b8f99069a41f427a906f08423d6c032928e9f331e2c30587870caa183432886570f8a30f47cc907b186a0d0483a507b8cae1e1c3c586550c1a182c3ba906705d241d683e906f1a63108469850678c16183482290350842479c7a14f998cae19443e28c3d069e1e1c3c2908a9a633d6c81882ed00ca4a3c7ee4d2188d23d6c83b8d1781063e6a641d08320f641b420c842108d241d47ac80831f3131561b18365106a372419a4c058f8a195c30586510caa1e143c58d171a42315403b8353180a021c7a94c058a4a148c69891f51a5d1f1630386510f0a1e1c3e2906716a61e1c3c5936f20fa1e1c3c587850caa1834303860b180a419c64187c50a4a148c5a78b490a2215b4277536f8f0e1e1432a860d0c0e30148338c830f8a4dbc291834b16921dd458e536f8f0e1e2c32a860d0cae30148228229010e3dca641c7c526de0aec6415067a0ce301430586510c1a19543c2878b0f0e574caef55d7abae3d92aefd5df18955786af08f4304223d6aaf0cdc92635577eaef90e109ea03e468f8521169a06640cb8b9717d2162c08d925307860eec691876f19e5577e26684ef0ada15d45a684c72bb22cd429290b0abbb154c2a284eeabb32cd42548b3eaba7195cae5c655010d419e3c3860d0c0e301483395d2838700ec49381c2a0cf1e1c32a860d0c0e182c32b95d92b95070e0e1821105d2419aaedc57509dd5766043936f21c219f456e55d7a06a08a483750638012425c831803b1ba557562578b2ea0c7002486282e920ed413e843904f0422418aae9d0870446413aae6c775227d572e60286570c1a19543c58787010e312e83e904504523dca602c6570c16181c328860d0caa1e143c587872b96312c6a08c04a1c343849b8c151084241ba870cf5b2033052441a8f36980b1e1c3c587850caa183432886070c16195cae58c4b0be24384ae690190cfa2b34602936f87364dba602cc010a3e15d49b88c04ab9f051441a9012a1c31e1c3c587850caa183432886070c16195cae58c4b0be2311462990e12b9b427c22f95c9a08a434c83e803b124e4d62870c51f2b923142625d0e12b9e311462985252b9e31146258c5309525732ae7cc4b0cf6433c33d9019a10e20d40a49018989730fc6258525189a30fc62584af2b9b131c85850e1ab9a311461f867b214e421c827850921c1573656495cd213e574433d90a6ab9b573421095cf0cf65746291856d09de133462855cf810e3df2ae6cacf0cf6433aae5c7850c0e1e1c3e2865715a147d62b693708b9347d42e455c98aea4dc23e2c39f0f89571e08c83bb27c1571640087c6ab8715cc0bc50f38ada149c8794e698742071473452a7a7fa1aac3d692a6a4a74e0c9298184ab83386c9298c80a9ab0b2ca6a4d6585aa517c6b251f18e9247c2a66c7e30daa282434894ccab7f168c1fd8264ab7b0e7c3ff920aab1f563caddd55529831feca6055b987aa1f6aadbc69d2b6b1fdc36a47518d224d4a351c6a30ea21f2a901c7a5049a480c71655b38a5a0672ad8c3c116d956be0b984f69d031d3c740553f875254fa063c037018d4fc61c793f0ab5b034ca3552218db248829ccc37b005619cc1b4828482fb05740be4905a8d2241298ac38b273130c608a8c3080cf019c98a51078c9e441a414c56310514f0e03793c287ff0ffc9688024a7ff0e249ff42db82ce0b6aaa7c3b12a9d567e2c2959f0b5156ae2868da6ab53462c41a936cab4f0edc1d983b1194d56967af841b1edd568e1ca87b8ab430e4c0b85591a35e4eaa8a2c38b22894ffe9ff8170ab1b138c18154f18b0a161c55d54a58b0e4772a42d125275551e61da8c80a87b01b490b526d908a237404e83a1050a0dd46cf51db876a476a931d3ab15b5461e2a785590949412693182fe9b4f01bc20a4d6d8c7a17ba362c6c5230d1d36292852116611b16ac685a30e9a0e846b686d30d8a4124402878f1b4d412629a86c59ada1d341d086fd2b0a1b1438085a3100a1d3c8c888e903a6167c0b2849d23be15e40d24d6dab1a167c3a68d6d24da4abc1d0878f100a168c6d3c52b2b3241246d3830306da0b4ca3c526d87421e3ca2287930976102425287112746154c16a94f09adb168cac6874d1ada20142cf93df2b421d3c38590492b2119c62f782590ce135b6402859f097635b26d3c2d1079e52949b6474da4da1e4c29588052b1a1d342d18dc9048e06941d1904d1b4e50f41b69479a8724bfa936c74d2b1a168c402926d0e021b4c8c888352b324bfc123836d28f149b6402874d0b3e56342d193df2b4206943a7810f1d9a49b427a948526d2176c20a55a18b3e35b625285531ada06923a6c59f2b1a168c25d88050e9e196429a844f07fa4124aca84a50dfa0c140d88ddf0e9a091aacac5530a8a13ca8f8c3a50f951d3625d871125b21d3436291f12b2a13e2acfd38d11a956762c293a0ab370db41b18300ab3313e46a28dc89267015c4995597803e005405e4f47841e08947a3558583625612872c3a10502439414255958ed21e6aac9c3b71c89461e2d19186ab2323a48bb84f4ab1b2014ac692faab1f158c2b28a9e9aeb0dd41688d74a87b005416981092879563606b80d102ca168c0c788050e9e06941d194431d9a) (q (ReplayFast.packedGroup 6 0x4f40be905501d2015480488350cbe2292074c079041a03a20bec057043201e20bbc147201103a60a388a52011039e09e87850f0e422c8378601019a18b40bb907701ce3e6c23283ef114e22b445c881901d210fc5f3866081d3083411e90392061039e3c3813d0f0a422c8378601019a00f4073908702fa40c401d9241114622a4456889f122620640d4820d0cbe196c11d8dff20aa09840e190892486017441a80e88387227c89487af0e66128c2e68df71f6906a6845817d206200ec92088ad103218040e182c103520702160d08b02fa40c401d9241115a2064451889f0c5a06ec99f905505824224921805d23ce146407442c18df610fc0de41c39bfe06a6107933f20a905f611e881081cf1e1c0bb9077027a1e14845906f0c021bdc23183ef114e22a447e891302fa1a242e8873705be039c818823d03b9039e3c3906f027a05f43168dff041a083c073905482fb09841368dcf206105de09e87850f0e422c8378601019a18b422681770cc21c2438190872112345c234803511fe239a0bbc13d0f0e1e14837820d047a196c8188dff04c209b413590871f3611fc2ee8dd7017d04f63c28787211641bc300878b20fa3a7474f80cd0c5a105c21084191eb641dc24c883523ce3ed480484970eea144428a8059091e42242ae813d041a08f411d903120aa00ec9218867228245cc1fb903907e2031c22f8f9b04c23f740bb80be827b125c84484991f6a0a54330808325ae1c2425b8f9b054a421c2348af281df41bc0a4900a81d3406c80480e91ff5033632b95cb019903a601d9358819b1e1c3c580cd1ee61e1c3c58655019a573c83e40cd819a03bc28f860b0c0e18342f887850f0e03a49b8813d1efe3d0c7ad803b05d217249ac413d8f0e182c07793711ec903a60748f7d0842429a074d3710cfa19ec7a18f6507e200ec49340cd81de195c305860d0caa18b43c58787019a03a4aeb8c4b084257847a1877504224c6c038820881d31e1c3c587850c0e182c09e80e9213e033428f860d0be2411486990cf00760ba433d867d1ba503a6066860b0c1a1e1c0748223206903a609e851f01d219f433d80cd01de195c305860d0caa17c43c2862d0f0e106483191e70eea4b5c0e19027106a020c24c84971f2a3ec47fd805d20a200d418882990c4e0fdc88c81f281d3195c303860d0c5a1e1c82780e780c608243ba91e6819b04f4077860b0f161e1c83e906f08423d6c07787870f161e14303907d0c1641bc20c83e70f46147c32b860d0caa17c483b9031210e422c24c883523ce020c0d4803b0cf619d433e87b30f623ed480484970eea3e6c1fb8059011a422489f88a3101a4154949845101d2039c14c80cd101e05f209ec2c10f8a04f459542c18c0e1e1c36a40ef8f8a181c32a878701de0b0436a8d06858303bc32b86070caa1e1c09e86d5188d04f615f851e81df147c3e286570c16181c30686550be21e143c5878711d203bc5ee813d18420b041a38cc4827b2f743c3878b0f0a195430686070c16195c3e2851f11d203bc6028c2f068241bc84390310cf619f409e4c058a3e1e1c3c587850caa1834303860b0cae1f1447482bf01dd2f7628f87870f161e1432a860d0c0e182c32b87c511d203bc3b78c050f0e1e1432a860d0c0e182c32b851f0f161f1447480ef0eea2f7415f8c4097bb1e1c3c587850caa1834303860b0cae1f1428f88e901de1d5c5ee82bf1841301615f8c4897bb2f7415b82bd057e303c60083a729612f761db858927420afc7568b6881df1d5c6678c050eea1dbc6818d0901de2f741e194291b4903be61d85e106a20f3c8459087206219ec33e82ed1a0231dc7ee95dd0aea13bc24580ef015e0114a6c4c059876333c67483432116421c818867b0cfa0bb46808c771fba57742ba84ef091603bc05b950091d317c44748c0719d230ec16f834b05812e5e8788876858341bc84390310cf619f401d82c091d30af415f88e91801147e3e286570ca219545cb851f188a0d4c682451f972e320c3c3878b0f0a195430686510c16195c3e28c05213e147c1a98cec8a3f30f428f8c510eea0d2461a451f8a3e57446294c55ab9e3dca602c6570c1619443c2878b180a33643c3878b0f0a195430686510c16195c3e28c83172e33b41a38cf30f0a19543068c83180f1dd462a4c058f0e1e2c3c286550c1a1944303860b0cae1f1436a8c0519062e5c67685f1069233cc16891c506a6301c86786852b9133ce1a98c3499db566c61e93ef00ee0d2c67687751a26148c7b9808500c2018c9b64b9799e6195432887c5172e3412679cc830f0a183418287870caa182c32b878b20fa41bc870803f1a413366ae8852518a52e5e3c5860b19064fbc3c2860d060a043c3c386070caa194432b86d5180a41f4316906f07160c1407c8d21172e3364a4d88712705336666c8cf30eea347a690c42124663d6a66cccd91a421dbc2918cf29a43148c6914cd989f6177c3e6878118ab0b4462a83009907194432b87c51906334c61383530f161e1430595dd0ca219546418cd90f0e181c32b907d20de1064210908720ee34847ad808319c215d42454c838caa194432b87c5190631148898d049a6347ec9d04c838f0e1e2c3c286510c0e182c32b87c51f3241d464187870c1a182c3c586550cae3d648338d3120f9419e3c3878b0ca21f141a182e919da) (ReplayFast.packedGroup 6 0xdcc1bc82c5066e110431a8e730dde229c6ee91b11cbe10cc8e848a780c2045c206808088830de41b98237058a0cdc3d687ab0a8e15540d888e70bde397c30b8e770072377408b850d09dd0b163d6855906fe153c2a381b10c7220d48ef88e70872184c30b8e5f1cc639bc45c8e768003083411b88a30e4e23bc8a0889f0f5a15643d5837f0a9e151c3d481b100020b1431c851923be239c3c086170616110472f92411ced11066c181ed0516242c6db92411b990b161bc8373046e0cdc1be8441114e083411b88a30e4e23c443d889f008223a41628d831ba20c4c6d942c59cb60b14731843923a10b1610686f906920b12474c1e711d1229e1bc8373046e0cdc10688a3113e1eb41be87ab0362229c1508aed11d2360c1498dcb0c6a239c2f78db70c26125c8978dc708c636ea474c7ad0f5606c46d782951ce618d447385ef1cbe184c24b912f1cde118c73148a786f20dcc11b833706fa11062208918914723b44518237041a1c9c45348e78f5a1eac0d886190bdd22e62fd83ef88c60fba453c23d046e1eb42ac837f0a9e151c2aa81b11032229c77d91df259e22a630b84ee914f08f411b88191d560f9c7358e8f041a1eb43d5837306f206c43ab862906260cdc41685ef0be2184c30b8ef31df200e438d8df1114e3bdc45488ad8522128c6e148a99cd60c4c3148065041a07b443588cb0ec613ec8b88117087a38640a48ede914f0a4c33292a0905b39ac189837d06e618d41518ef705263274206843d19423b7c27e814f1c32045c6f848199cd63a3c3d6837d0ab21eac1bf854f06e6151c1bc81b10c3210cc8ef85ef1df60cdc31a831305463bdc1498c9c8e4f01043d685590f560dfc2a7854703621e1430c91df0bde187431a87271242203e32591a10df23c1469a8ece8f0b1eb41be83730f521e1472d8e830c464aa48ba8e970dca1be431a86e322ae3a1a3c2c7ad0f5606c43c285ef0c3a18d496f91a11d651f1678292a91d5d1e1630986170e66188c7378e770dea4482399c921258a3c22393ce9b288217cc32586f91d26027c74347098bee17d475b4703873e5712053c05b04360a4405347018c2a43ca32ac805292118ae256867b105117462e88b530d0a2cfa2e8c67f0cfa2d022e6c6230c8d172631587010cc115265728acf05722ca2053c623014d147e8cb8dc88a2b0dd4a5944959afe46e4a4d447f8d763912221c3950cfa20a20e1c3a50ae24e920bbc3cb218104f6229917e81df039c3c58787082e05dc077813d0476416c41a81491ff904f609e841701ce1e2c3c390e118a903be3c3878b0f0a039c0bb813d01de070c221841708fe3d9441a8145201511fe0a4814f20163fa423cc03f23a1110e20b88350f0e1e2c3c280e702ee04f407781c3082e11e4221823d21c111e63c3878b0f0a039c0bb813d01de070c0a4901a88871e1c3c5878501ce05dc09e80ef03861804106844300760ba49ac814910b2217c808889f1226126439b8fad0b9a37da221c7870f161e140738177027a03bc28f81c3882e427c86990b118aa083411e9045007620d49ac8859113e404c188805d03d61264148847e81df083420b84a7038608f411d8835088603bc84f90d3208a404c01d831100ba4d6442c889f248607ac868829109463ee2077c41901dd110e82b841920b504f60bb841701ce1e2c3c3813d092a110c28a905b04763dcc41a814508f1145620b8835029211e2221c495027a05dc3c2878b0f0e145422185491db23bb472a8427047a35c22a4c7870f1604f424a8417106a11e4073843726121e1c3c5813d092a105c41a84790292039a28ad0d3218a3c6c21384371efd110e07387870f1604f424a8417106a11e42218369086e05249844479a022404c7148427086e3cda221c7870c5a1e14066841702ee12540f081b901ce110c28a831108f11456aba83052b360c04ad4840509be0ddc39385750bde11542ae851526721e0223cc1b902ee11e48f3823e8a2312bc585447981ce0ba424a813d02ee196c20b80cd0f0a18b43c587870ece1dd428885150bde332c2a4843708f2101494e845509d515262a48ed90b8612bc6644443837220d40db801d002e1054202877504ca0da478d8e2906020ba42214495827a105c07380cd0f0a18b43c5878706d61eac3d68eef1e3a3b6c2f78427036206cca228d731cae39fc8f3883505d21dd471584438622285209ec417019a18b43c393650932110c09e837306d61eac1be87ad1baa125c2f795651e2e06c40d9847b050e395c73f82ab1e1e09c414c89e0827b105c41a80e70f161e1c09e8e2902923bb209ec417092a0bf409e4495886e039c3c5878708f301341fb4443882e20d49b280e70f161e1c7d181491f1904f624a8835019a1e14316878b0f0e1014221847908e213aca0f918f003a125c09e451f82923fea23fcfb902923eb21fbc3f71ee6053c79643f782a2052c7f942c1a63608741088f428387070c7b28f7308323db20e1c1c3084e108484b41c3a13e107485841778f0e1e2c0738177082e315420b80e702ee05440738787203106a60a48f3682ef105c043413d8aea4a74a0f854b0aaa133c392935306ea0dbc19a87df0f01039e3c38e9f01ce3a7409e84371eb504f63c5878720fa05dc0738431106903a60a68fdc81cf1e1c837878b20fa1e1484580e71eb637ac456882d005e)))) (q (q (ReplayFast.packedGroup 6 0x105c06f8d571a96359c24c8d3b0dde086c47b8d8281f7359c6a5837d06e60a8c10d851681bf000491a4051839e106c20f8423082e000402892351aad014630b86130bee0f9c1b983790932037c028806f00e201946a18d4b1ab6358c6b58d3b0c46125c6b38665053207cc6b7833501f507ce0d5871b0636176443781f281bf185c1f685470aaa20c42ed8415092e126430b86130bee0fb4000837d0ab20dac2a783730a8e06c42e28d5b1ac635ac69d8d672b56142c373861f0cca350c0c88d6f00b21c6c2ff809b0916037c25e819d298a0a140eb45ff8bb6126420a95ab06e6153c0c88617036217fc25e85470aaa56bc0ce45ff8b7a131cad983790aaa05cc056930481bf34ec1f3837d0ab234dc04d803508d202340128a6901be205a2e2c0010109073e0008927039e357c20b9234839f108420e8ec7039e3b7a28bc29318150fbe8ab883a839f105c000837d06e60de47478a1517ce01bc7d7850d1df645c431e93c309323bdc73582ab1b8608741898299181503ee3d587a90c72145a02ad13f28623722000c37d06e60de40008c050472015420b863d1b92239c0e783ef1abe10742108ec701f63b7a1f7c4171b9218f41be837306f2108c20f841b1ab603ec6ab41cf882e372431e837d06e60de46a98eab085210ac7518ea701f7455cad5850b0bfd01560d88c050c7607340e786170c2601c431e85c501f601541f78239041a1ccc45d8bfb0c8a242a5fdc20d180a08e41f78055036218ec309861701f6171431e8071039e07343998a15905a3a3a490c4971e21242e485864a91773a1c0a28e108e671ccc7638ed31d96332c37a8de90c9644b401c47338a8e15547d784ee8c8b1bd437784971e09171607d805507de30147518e830c7a05140a88e0d1f5e3a9a258c4991b6d03ee60281b10e6501560d88c0500aa185c31d405587de301411c820d036203ec2e2863d0c76239c2f881cf039a12c402a86f30c8a23bc8a08cc91d06051470640559d563864017846300aa2fea258c071041a332c2588e8f1d06378437991b089631bdc25888bb11ea248450a44b18962118c0a58de49997151c2aa80eb004a13bc1be85590a1a485c35880d125c5332601792f68b8b30140d885c50e67186431d45c58b8a03ec1f7820d1992184c7498eaf12161cca664cc05036218ee3d687ab1ad9171660282390f5a1eac0d88ef30c7a332207dc3ef180a08e43d687ab0362187447380fb0b8a332477945c5841a301411c83ef0c3a239c0d880fb0c7617143d687ab0c42320c664c6130bdd320e749807f1e12192c47791411bd60514771850f1c3918ee37c8c0504721eac77986f10c26511c77b40fb8dee03ec2e2ce831d56188475d81451c1a146431d40fb8b8a00bc23180fa87df301411c8001041a1eb43d581b11abe18f447385ef1aa617c43098d630dea192c47788ed228224046418d67092e0fba641cd5f1ac61bd46a9861f0cca320c1f7c3ef1aad320e24c93031a7531de3d687a728c61aac13e845f1a6e00d46bc450f8a1e18ea62ac4e52b1918ee3d587a90c760ccc3c0490b91de45044854c539aae10946ad4c4b9b06490c6254c51892e3aca625cecf094636ea61ec5f30bea3c2438c8ed290db17dc932912d0b990286322921302f9000e02b849709323bdc6e18627248621b4050882b0005301e13088e700ae18d477b8c071b2609f477986eb0c91301e47386351dee098402b837d06d6027414286490e321bc47634c058002249c1234be7882e20d25eec1511dbd28560a58df0924f06c430689198f5a1eaca64490b8bee108c92d48ff82a23ba2474c8f724b9206647386190f5a15641bf854f0a8e06c48ef863510323c54373807e9033239c31a83ed11d23c1473985f300ae246c215881909ca052c6fc48e98dce054477184e5029637d245cc46907e522b624c8dc69153398c72f87191cdd229e0a28e1c9147015c48d48199d4e3b9c31a88e68e4f125c6b3464780ae1eb43d587a90362239c2f785f10c2e1c9c41688190f02142c3234819a56e3892323c62300ae4adc3238e0d1c46385440c88ee905b051470c4819a28237aa393c7ab0f521c9c77d8eab0f0210842858ede8e4f1eac3d4842b08463aec75385178a161e02220c5f328110b16189831b1c1107be0f78ea708363b0a0f7c41f084a3a8a0f5c09f1e1100060328001082e4cea000c237047a08341b983791146227c0008e8f1cd607bc70c81eb259e10f477d8337105a56aa0f5c001047a0834451889f1d1e08dc73581ef1c321eac3d482c51b860a4402d8df703d647dc30e830b11d23bea162c23d046e000440c820d1146227c7478e6b0f5a15641bf854f0a8e06c42518ef70c4e0a4c0f682c50626477c77d42c58a8e155445441ef80ba0c4492181eb115a3bda000c8a3113e08dc106872711de450400081ef0c46360c162805d0a2e490c6d984a31d2d0b167048da9058a38943d6855906fe153c2a381b10c72477c47386130c2e383470e8e231172126470842c5862607b414984a31c4107be00082371c0a396c02081ef00ca10f404041ef8292399a000c20d046e1c9c477914100021874311844080030834451889f0f561ea400082c51b0607bc958828b0616229c31c88e98a321e02453c30b114e24646d948a7841a228c44f91f712323742162c237041a1c9c47791410082) (q (ReplayFast.packedGroup 6 0x4e8c31d861d0c6a39ac77b81f3852607ca20bc035005e01cc4938003094e105c22780df00a217dc8e7914111de076c21c8709087a1b94aad44398bee076c02884390b9a39ba21cc1db006a01440d8863b0c2e3c2470f807f0a1e229c74944178006129c06f8051000230fc0edc927006a000c25380df0f5606c411982191de639ac38486b30c7a4e8a0b0c6e924e500d64938003094e037c00081b1006a05840ed8d631aa620443098709087a34dc31d86e50c3e10e46a541db83b6105a21ec003094e037c00087ad0f5606c440886130e1218ec2f786e50c3a18d46cd8e730873086c71844358f5a1eac0d88eaf1d66184c1f7c6350bdd076e032804100024ca20b0c0350006129c06f80010f5a0df43d5837303623bcc75588110c26364c31d85ef08ca39ac31a8ef705460a4c60882171d1d00d6000803502c105f694784f682c319cc00184a701be01440008d5f1aa617cc379846302c24b0497441619abe18846b7935d187e3134322844e8073000401ac04125f1000e01c80350006249c0be8d5e8007249c01a803900a200041be837302c20fbc0018e6a82c3249c10c81db1cd500d60b08039006a05f4393403582c200e401a85f3087a125c21a863f00a200041b983791d2e08d421c8faf00aa0cd47108e73185e0c54323443d82c200e424b8ee702a23a5a21cc63d0c7239cc4518f1482c300e40b0817d8082019421c85c482c318fc9ae800100a200e401a86e7159e12ec5634083a3da05f201ac05100021eb43d581b1124e020c7558ef31022184c6c9863b0bde00d4735861d0c6a3bdc14981f302c2357a0f9c21900ae4d3a041c49700020df41b9808307de000410d82331a96058621c9234810707cc0b0805100021eb43d380831e0a518c35984c1158d020e0288001255223bc8a0843d08fa00bc01a8d630106365a23ec5f700a2499221ec05100024eec35980271af507ce028800106fa0dcc0d88eaf1d66184c31d8e5f05460a4c48f8c0f00ae10e46a9416180a200040d881610f8a4aa440886131b3618ec01a886d1ce50586476889f0362058478286130c7639cc6c184991b95058647791410bee0144000861f0dde05846228435087207cc309870918ee117c01783f283e700047718d63114215440f9416191da227c0b081db800207561be837307dd0586000837d06d60dcc15181610e160a1473780830526155c6b1416180a2000473f82930aae303c21c8d728073014400087ad06fa15643d5837f0a9e0dcc2a387a70f5206c406f8ea3124e3b1c0b080391d96184c35593a30c76477c30e86351cc60a8c76b8ecf04360a4c9548c1b181e23b4206889f18261d840f6403982c2098475189271d8e17dc1f3805100021eb42ac837f0a9e151c0d8867303b63b4c74380391d9e1994373861f08fa23bc47688fb0d0e1c4411889d711c21c6c3978ed7184e074c8ef4039924e3b1c37a816103621eac3d686350bde07540e989271d8e3a1c11881db1da63a8c02880010c9623bc4769141007237a421e86230c42398c76b8071114a38440a2927f1aad10f67698ea3228200e46f485470aaa10f440684ee887b3a1c7638ed31d4617dc1f387a71dae1c6c21e913f1cc606ac48d831311c244bc33b8c36887b0dcc1bc8337067201c466541db924e3b1c751805100021eb42ac87ab06fe153c2a381b10c2e171c31d91df0bde37a430e86351d9e1b9c76b8e630bee0dcc1bc8e87066e087c18988e9185e4b9c6ab843d1d85058675189271d8e17dc06f805100020dac3d383790362076c6c586b31d9611a40b0914111de176476986170b8e1c64459863b189e300ca3e8e630cfa315c6ab45d99d4617dc23483e70e5a3a1c39982310cf21762399c7a7189e34743998235087a355a359c7ad0f4e1aca399c72d0bb1076e4938ec70002011c0ed86171da620447658ea30bee0f9c06f80510f4e1ccc2ec86790a6a311a33ccedb0cf21e2476b46799c3e1c6c31088ed0cf2300c4e2867711c119e633c868513a62382406c7891db51cce1188e868e33185c00081db00823a1c11a8d568e131eb43d395028c8b1e2438b4161806a22e20afc15f02c2203220bc4170bb315542a384ee8a2f087492e44178002171ca0241f39bea171c78440df800215642a3848710221212028c41700a2037c0f9431b8526305a028c051124e0c6c75584b1924e06c430c863b1cd600046ef8219180d002e486891111c220cc00580a88637014420b842908560c6c119800106d60de40d884b11bbe186499988e722ee098431d861d0c6a117c28b85d918aa3b9a2ecc8e70c3a3fe402b917708be00046ef826111de23b447d889f1c0617642ffc6650dce1a222eccc4b0e3222b228bc8a91ce6199437393e9088112c60008ea31d4e145c75b84b11cbe44fc6e4830b092e13ec2858eb31d76187c7fc871b11e512c631184971d663fe4476889f1c0612c218dc05106363a9c38485178f1e3afa18dc00126661d3c61e41f380a2249c0008d5f1aa64ccc0f985f50e9e35aa0f9c1b100a2354c30c863b1a96239c31a8d670a9e151c3d6855906fe477c6b78417124e357c18d81f31aad0c6e473861d00024ccc16f84250dda356c2718d6b0e361cdc48788ef0436190a0f9c001039f377c30c837d06d61c64064828480a306c43d587ad00a217bc31a861d0c76073c20d84230bee) (ReplayFast.packedGroup 6 0x1eb41bc85550476441ca1d8e7e80bb00a49678eff00523a7c1b983791e3e1e5c02e811f067218f4ad5411f8c42047c2738dfc823f000472b85f904460df41b9902122e623bc27c864322ae1be476d405d9e3e000472b8e9f04460dac1b983791cfe090419b8313251e37f417f82e7183900a602e8e7f00521e740d984fd0c7500a602e8e7f023e03bc02e8e7f023e06cc77787ad1dfe107c75f80290f3d047e7778e9f023e06cc31d85f1106a076c27ec6090f31076e74f8f1f0002395c1118eff288223bc8b991c71b4600f48e8411f829238aa02ec1db1c56017474f831106e60de40f083350f5a1eac27e8639023e03bc0668a2f0bdd047e0f08eef0002395c74f82230f5a3bfc120879f023e273c91e8ebe89fb38ac0f08eef0002395c74f82230a9e155478f851b09fa46341208c3083b7078474f837306f2076c43588cb106a3c7c19b862906261e743d687ab231a18bc27d87630e363c7430489590bdd076e0008e57044620d478f862903b637dc78b84a31ba933663c58f1e999f0dcc1bc8757066e4752665c34f10f53326266852709dd11de0bc84f109e6012430a84770809320e275922e98ef0a14140809322c9315e1e6825505a2441489c816927321b740129557296931561ba836705fd313630994469897346c03a4c3d802a489a609cc13187a3e7c2318f9c987b119c234908c982742ac7d084652135304616891e8980f15946bf91b91805301697588d68e670e143994c03871210e2427c3c3190214844274bfb878a4d425f3c5851c5929a61e0847e942b0f1c89349d78fd23f3a4e9c3c3190127462b195a2938b41041118227041e414a499c805124f19643ce49238782480a48fc39f29c1246e32c8714921f2014389481b90361eea485c00104da0022459c37d116523de7a3800891eb407c10c8f3a91e70eac3fb94be91e30e6498648e784da3e5230ec61d27e122ee3f48740917353040cf48b380020a02456c39304de05c2454c00106fa0dac14048a782963f12451c38b1d0922862b285a690f751e4877941a90e3158cae3486f87320f92436d5d9095a575241bc52102364f82419d1b907bd20c6a0588d690570ea434f94ea90330f64aaa481787ae0aa22d3c5a7101f44ec9f8480d8e921fec6eb47c58d3e37ca3c2c69d1be51cce1a783de8e4f1a7c3664719875605e2384c3990e071d3c9cd46f387324e6a359c3a506051a1e438816e8cf30e2c9304655878a0cd2323c6590e2d19160e283048c3b44ec2d645f78782567a2ecc3b716d917361e391e0819720dc065429b87a20a6a2e3c59d02ed16ce2d9855c87e70fcc9c145c5a90a36d22d8c1ad035e21ca2abc3990ca915462b5889510ed13a61cc84b185a2367a23ec72d21e910f6165950c88730edc1ef4435872e105e42290f124f623721f9d12510ed0c6e39680f921e90b1e04e8868843700f479e41f38cce19ac15341ed8bb6178c35741db86260a4c0f641cfaaba27420acc3950cfa158c3dd40fb88ca056206fd22509e1029e23d84e909ba1c2c3df92a70b62131a050c66729ae1aaa041c5710e050146136822323a500a631c923c8007013c0008caf1ef5000605080290002249c7634001814200a474380831d86000400185c7029e37a2001c0a100523a1c00188e70c3a014476980a704624b12053c0290142000c473800126660b7c76985f511de243c39b871b0c723b5a050c003085a00040e7800281070004001933306d60de462a4053872e443c43b4039843608c472d40298072000c473861900021eb42ac837f0a9e0dcc2a38379036200a46a789270c76477c31a8d5f1a960cdc01acd6f062603ea014c00311ce18f400184b1006a000431f935d00a6204431f80350006239c30e80011bbe098430c804f00a21eb42ac837f0a9e0dcc2a383790362477c31a83370df200a40418e9703e6396a041c80f11e221ec9c882c680a700040018ddf04c2239c7498e6f0c6a206402b86491e0900a60288029010500d6253800311ce186400081b10ce600d449380391abe1bcc6af837d06e618ec31a8d4b0e22359c151821b063500d633980530069020e6c98d811b4224cc6c24053894e000c47389270c6a1c4201ac003096201cc00188e70c7e1bcc204805100024d7462240038362020c31d85f100a6249c01a800300a20284755802f08c60fcc37b922c8143014c01a800300a20284664914111de1bcc119864a8143020c31e80351d0605140a88e0d1d4e14d4ad5408380a6249c01a800300a2020c37985f30142397c05380571b6e248c2518eb28143000c0298051006a249c0418cc9228223bc119878481073aac735802f0bfa118c04183f280a7249c01a800300a2037c7578ef3005e17dc0298e6f00f3088431186f90141014e06f81b10f561eb420b8f050c6a17bc30b8f09006a3abc01789271de6000c0288001207a076c6e386f900a601e441588f51c3e320a20bc0df124e3bcc00184a700021adc37681db0e222b3a06fc417124e00d400184a701be014400087ab0362204430987090d664e8c31d8635086a11946c98d9b1b0217dc6c444358362184c31d8927006a014475584351cbe015c48f44178006129c06f800106fa0dcc0d884171d5e10d430986b70c76076c1518e5f0526304220bc927006a000c25380df00a21eac0d8802f082e3bcc30987090d66))) (q (ReplayFast.packedGroup 6 0x6cc31f805d0c7a027c3cd88350292388a04fc7ad2291017639685090f3620d40a48e0c80a301e40d980570c7e00a4000837d06d60dcc1bc80510e5a0c04053805d03de125c31d84990c361c2c064842b083e354c71b81d51b6e0ba48ab809f052a326a064c1ef092e029c02885f5000238fc7538ee70456108c01d861f1ab64d648b988ef013e190a02ec02900ae01e405380510e5a00041bc836b060206cc31f83730f4e1ea402e8e3f0c4218ec3088ee303b609b437a8c6d18de31ac3cd87b129ba200c3ab8c6118d20f6c5b6405d884a10ac028872d00020de41b58301036618fc31d8dc90c22017406481cf04520024767828903b61bd43cd8c6b0eea1b4c27c41cf80e2125c9238d6681933c1424b862880bb06cc31d861100e210ac02e92471ac5017630f84250856029c00086e70cca01742238d47093208ac69d844111da2404981405d8dce1adc0d9863b0c220144396800106f20dac180863f00ba076c11480090e220a2463540a79d1611ec20f8065248e3a0a028c1b300a23a2c74c841f0c76185474140518192029c0d98051084a107c13881cf03d618ec30a860f1d5d07ae76981eb1d6d09c620f8425036618ec0ea861512423b4a0eacc5103dd073e02884250192029c0d9863b00ba3b4c30a81ee80bb0df430f806306e612640ea9157041a566422088ef11f601742f986731b5a117c2ff9279023d01761b58373097a53740d140518366000471f8ee90bf201740f78ea70c76125c01d84990c1e3b9c6df8ee30c3e1b9c3329303120645cc028405d83660172064c1b30856108c774805d1d4d029e0d98d5b1ad6107c02e8d5280f3015c31f802900020df41bf836b06f200e43c8824500f2111c188847b039e0b9c6a38d5b1ad6107c6a9861509da029c06482ff1a7e358c69b828704e10b9e000837d0ab20dfc1b5854f0a8e0de42aa842b084638fc7748ea70c2a13b405380c905fe37b477182871a9209c6173827117f911ee745842b1a9d0c466a5842b1ccd073e000837906d61cb4180863f048a00e41b981cf1a8e0ba42e48835066a350c1888c1c839f00041bc836b0e5a0c0401c842b1c7e00b4310935909fa216441a889f24ee385203cc0570c7e00043c8824500720dac2a383790aaa1bb418084e71842143c41684ef03b6300403c82e9039e351a03cc0011c66353c72d802d04da01e47498e8708f64d2a416ce9911fe35aa376c057007218fc0008791048a1e9c623802906e60de43968783066e30bc3768803100a310c61d85630716219c92846ed80ae18fc0008791048a1ea401c8c4906f20dcc0148783066e30bc1de872d0f4e3114376880b187620b40ed82bd180120b63d38c47071600a42ac85c1105a219e497885f90424982416c91d286a1edc5b48c3f0ce655aa376c7a918921e9c623805700520dac4038c430ac61bb40ac91d9180219cc45946ed8b0a24944968931116a1f4c37685aa8f23000402b863f253d1e2e0a48e008513188421282888c533b8c2128eca8c433a2c1748ee8862b0c5470244fd86f20dcc19b8e8b1cce13f477545c99ade00046a38d4f06e60de46a5833709fb0844a0b41cf82a238fa02bc057005213f43c981ce85133a1c1748ed2839f00a43c685470aaa557c3d587ad051200041be836b06e6172448c81b30bce51a43308707100a0a040e785170c42351a0e7c9c9039d18860008225045e38ca144d55d051117f61a4947a8a1f00042878e331c9a0bac6ec450f9bf60ba41768de089fb015c28791d1002e13f2287c0290f2600a43c3850e8a2f088c1078e5a8a1f153c2aa851b23cd13f63d687ab010e0a26327928280af00a4000836b06f23a3c02b84fd0482018c28b85fd05fe49e46f880011c86088c1be855906d6153c2a387a70f5215546c9827f22da09ac7098c6d18de2dbc42f814f028215ac4898edf1c3216fc2878c691df616142d488d721e2247430182888bfb015c00084fd0482018c946451780ae000427e824100c6390c74782e7251a37c227ec08700af00047218e8f04460dac1bc8d5f049200b42fe83011df20ba49ac8c2110b2227c02b84fd1d5610740ea8ec689fb000472181db17fa09b413584fc80af357c0008e431d1e088c735805723ee145c77d45fd9abe3a3c3c78bdc8a2f3a3c41a882c89fb364c9358ef2813f1bbc37a8ee71e0a107c04f8eb289ef00b48e944e7800217e42fa8e4c888f314c214842b1d851116113820f1cd508a64858eca823f0004114811f1c8d08a6136826b1b2d076e000837d06d609fc93588b282fb1bd42fe803b04da4c7a08fc26f1af9017630a863a80533a7c0148d73023e20d402e411f82fa047c78f87971dfe3a7c0008e57005235cc1148e7f048a145c6678867084645cc75f902109da37f20bec11f0f3a05f41b5863d1b9213e4ad5852d29220be40d1411f9d3e00a46b9811f02a23bba08fccd902fa047c74f80011cae00a46b98229005a1eb41bc85550f223c749ac8859113e145c73f81b30c62441c104417d82fa18f40148d731d3e05140a88e2b2b563bba0bec37306f20cdc41a8334823f01bc74f80291ae601760a28e2a8053019474f83730a8e0de42aa802900ba076c08f878b0f220cdc222823b02f9076e0008e5705d21e4478e411f80ba00a40008e9f06d6151c1bc85550f220c0408f928f088e13da08fc78b1e3e) (q (ReplayFast.packedGroup 6 0x17fc88e913907ca1ffc4048e490d8e481448280b1016a514c8728b4f15361cb4339873883a317fc88283c7220609541cc910d04fe074430f91e301a6514230fc39904aa09fc1e385ff2642184c783911d28be48140348a1485ef09542ff8399078e0bdc830939907010bde2ff83c704aa0e641f281730c3e43a417b838102ca3b42310c06b00e20a8230fc5ff0ce600ac88283c702e6095430f85db0d4e48e41508621078e0e641f288070c3e181c1e3865304aa1a9c91c82a103ee011404085ff0ce600ac882913902e6067486682f88c4317c410442318c42188c118822f1e7d188e310902b04663cea310c2230e69187e1e385ff0ce600ac8818399223a01146b2461b930243ac4cf45ff86f20e64000935a8bf300043d687ab0482538c0fc85ee8beb0a9ca3490168be709044e289c68be3006400880ba8b9321840c245a78ada0fe48a385310aa613c22a7c5870aca14942d3450b8d523a92284c25d0ea113f644b873289cf1f8ca2744858a4216a20eac0b725a5007e0ea87dc8037007c00d956c88f714846b044478af61a8c3d381650b3e04f42678453094a111c0be84dd0f95118e1d5857f021a4f8a223c453094a05f47864441876e1cca1f8c2550542446c626827e87df095405580d327790f6e22994748633164c3fa83cb0fb90c561c4868718050c4642290f10fad0c362798e4f09dd0ba687685ae85cf0edc162c3850ad6539a144c4b9250109ee2b8858f0b861b543a390f31992013469a4277908a43c49c191090f7109c62c985710fba07543ef42698db61c7a114c27704f60e020f7c7ed259107ae1d495152a7e450c34985ee83ab18cc8db9142839f1dbc6c7417d8cce0fba07dd4bf2b6a0d941b191ab0fb61b249f240c99006196c38a40a78b1a014203cc843124a017a02bc56b27fe015c029405f91ba21dc02bc09d0ce622aa028c3c321da24c462e87d3018a1adc6c6400b80161cda01dc04300ca10cc20a8265080900d616283151cb500be0008e9b1ca20ba478c4029805e00a43c4805100be015c01d863f0002090403c80a7010e188c01c8001094600d42148e8700123b3c76b85f90dde23a201ac0010c7e09041bc8373066e00d46a740a79cc610a40438d4a80f31264028c05f00ae00ec01c802f0a3a18fc014800106fa0dac1b987a70f520de43c4878f066e0c0412082a100a201e40538db30b7e0a4460d8c19182a30246058c0d0ac60e4424a40a780020de41b58301014e30741a78c2c80f30df41b982a100020de41b583010a3a1e9c3d48e5b1c5e39dc6d782e90b7e307c6148c2b181230941db82950ac6567a028c37d06e60a84000863f04820de41b58301066e00e4403880500f2032472d8e2f1cee0ba46138c25095e0142064c00106f20dac18087a70f52029c74d8db306320a4460d8c19182a305c2b186ef2b3d029e00083131ca23c646e882e90522302203cc00106f20dac18087a70f52307461b8c39186a30cc1c886f5013d017e01d80570c7e00041208057007600e40178029014e1ea402b803b007231243d38c47005e14741b983790ac616142d488d51262017c3ab8337185e36542958c4080bf1ea402b803b007231242c2802f0a3a1e9c62385630b522354498805f06fa0dccad887cf249e303a02fc7a900ae00ec01c863f0002017c1228c490f4e311c017851d00520df41b5807904fe300408f83950ce6027c053c5bf1885027e2b18585103501e603c8057007600e431f800100be09143d48c490f4e311c017851d005216fc0b9809f18862da41c185630b0a477204fc04526bd01e602b863f0076000402f8245007200bc014836b06f201e202fc057007600e4017863f005200041b5837900be0904947807985fe30843c7850e80ab06249a040518f4e1ea46048c27185230ac61283c10ac611fa01dc02f00ae0de46e4850b06e618f4ad5833909f2015403895ab05f218fc00085590a9e151c2aa852d04924a34040803d22da0672017c02f00f206cc31d861500ae18fc3cd802f00f206cc31d861500020de41b583010c22372401d80510a9e1e9c3d48555106a027c66d8cdd0eea13e417c86cd1792318c6e089252756100466b409f906a06cc31d861500e2143c026809f014e388c1748e08814f05240a380811a9d027e000878b1c65017607592ac8077015c0008e3f1d1634cc017805100f206cc31f836b0f421e9c3d483790c76372430886151dc60c04774862119ba336c3d9879b0eea1d5c41a84f9198a385417c86cd077a0c345e48c6304d23692017c05100f206cc02b8001005e38fc7458ea7045618ec01d88ef25523b9c24b8cf11d8500ee0008e3f00763a2c11585f922e60fc40e086210c1e09b4771402f80a201e402b800100ba00bc37786f91c96125c004402f800238cc1188e3700e206cc31d864b11de450404f8027005e02046a3409f800238dc2f8926480bb01e4028805700521eb43d4805d1d06089c04f80c9014e1b9437793a91d2d029e74180fb02fa3a5c0538e0f1b0905f6741800106fa15641b585470e0a1bf47438e9305021214136846318fd029e1138e97014e187c385817d1d2503ee11387ad0f524ea46588e97052a187c7078db3246e3612064c22706fa0dcc8ab8e870df203ec6c280a70da62cd2053ce97230e187c91b409f8c7e00041248ac680bb015c115805100f2) (ReplayFast.packedGroup 6 0x28e401c8a0e810b021401783c7078a0f2c1d787a3017205742c3811f144e27fc51e8a1307220934165887310a2470208fc0b9023e00bc1e381a714020f141e38a0307920074011813302320a4e1a29008834f021405c8587023e158c01783c507920ebc0d3801d00460d0c3e893bf0e36189435e89550e6204cc149893d117a20dcac0429383660a4c08c8ffc888b0a541498fb287c71494ae34343817200bc1e292db12b102e608f80850ac61e8ca60802f078e0f141e583c9075e06cc0d889a51356270c4d689a7072a1614165824d01720d0c49293ab0f7626d433983e30fa624d4a90826d1ca50f8e35b9374868724c444687d3052639ea05cc9a7138626942f585e70bc21ab437189bd01721aec33e8f00823f0f8401740b985960e543d183af06e60dc412695211246223449a89251b2a1cd41328a74810b04d401783c7078a0f2c1e483af13ee29f44dd8a37141a287c01cc2cb02ba1e94a908851250d00d62608ee0805f02e409a808506d61e9c3d485eb0bc20f9440286ad005e00e4a7185f313b627744ea89d90b0a19f422186f91de500be2f585e10f4e1ab401481b3002e06dc3c687870cbe0cdc1a1811f07c6272c4e7850f005e017401a43e3857625d21a1c1b30362279c4e389eb0686145c71940b98bfe021201cc1b3036200e42228e42810b02140da81b7073e205a042c63b103619cc416885d13f602144fc867b13e627ec1ce89870ad60e644f3836903620f8c05c813513ee131446b85752586099425389f50b0616aa042c5f30cb6196404245f3836606c42f9485d90ba20b2042c017003a021242ec3e3073a206c05c81b104de239a05cc017004202e231dc81b105a55741cc885d138e18ec4f3485daaba0e7400b8021128e09bc05c81b3036209b447a82171f1d20b60da81b7102f205c1c0481b8056206c88e4827a05a09ac7cb463b873a0e640d981b10c7623d410b822f1e7118ee0118017022606cc0dd820f044a18ec791481b873a0e6449f897912aa15aca468876902f005c00e802102c602e403a47df836a06dc1cd95852afa0e023edc6a90752561239ac9f9275629aa30fc5910e690cfe0d9801d004606dc1e2861f067d1ece1c1949c8ea32114878805e8cab05ac0cd44c5a1e221141c8949329410bce0bd819a83df06cc00b801d03624d1ca7141358046005c0f781990226065c40384c5036600740db82f3026a25543a88981136e1ecc32a89ac8f6703fc1a2811d1f811d4640382f3033225e44b5893f0ad657041e183bb12fa073c4ac46ed8ad65702343c80709e314cc2b68288867f06cc0db865485e714cc2b6858f099a170c3d984f083df25540f784c5002e008c3438385069e1bb40b28195067e044c3a8856d283e1cb4179899f1506523c51e42f38ada507c396834f070a14b42c787db133628e407f82cb05e6220444c8c028fb70edc266834f070a0b9c1ef889921e249442b38993229e1ec6014813c8ea31fb440b46ed8336058c8b78687069e0e140f7852d0b1e17ac2f385e10366005c00e85ed036213343d885c30fda1d441ef889721da101c0408029027a1574ab295dd0f061e34ab490230a36277437689a28f63058c2e08289091e00a4933468783de14b42c784c5003a29441c8856d099a1ec42e18687135e1ecc2788cc90e5a1f6c28d811522b6073c52a948310a243c425e8a4d286a350452147db8eae1db43ba8a5514560ef494592868f67178400b8d35085a4da445584048d0f07bc266856d098a29441c8852d002e008c0ca833f0226263451584f301fe1a1c165872d22664e0a3d8c1ef099a15b42628a51072214b42c7801700461fb440185c114aa29343d8819502262634279847d81fe11f23d8c4cd033626bc0b18dc1124a3a14521826508a600a48a78173238507be4aa81ef12b91e863b0843c8f2314cc6a041ef898a07bc0ca8979072225ac66589428f1714cc2c8885c8ea30ed41db89c283df13144bc893f12aa066c4ae82e703de25f239ac80310b907be00e802303de1fb4a9e856b1c36211444c839129ce19e41d982f914050cfe0d981b7079e04bc3ba833e8e3f197c3cd47058ada209a2a5c58f0a5a492a262c53327ba008c00b81130e3e1fe42b885e1002e1d1c279870509ea152c20284c50b851c7e3fc8d408e0b17ac2f094bf0daa0ea435746ed822a520a373c38f29cd1b6e49788210e6516662cc94d28d0f0d141a48a168ca706dc0d8935a8c97058c3d383ab2239190e8e8833a8c77279c07f89868c431df4432461faa660cda2e8c76b0eca4f94ada42f783ea462a0e8c5d115be2b9433d8ae6808f011c9cc83c704aa0e641bb82f705fe188468d40478bfe0f1c12a8399223a440c0e8861f008d18a63148f312002052c7e146298c523c9c0a28fd68c53050409f8f508c3f0f1c1cc83e505ee074413e830504aa3c1c30785ff0c3e168c31186292272241405880db25dd18a613e83050c1e1efc88e91390cce1bf40b686ab202e02dc0ce4623854e511c150461f83a20bdc1e3839907ca187c311827d2431188ea40861f83a20f1c2ff91030732447412a861f008f43a40e980471ac9187e0e883c704aa0e642ff861f015e02d43108f928c3f0bdc0e8827d060a183c30f83c70bfe440c12a839922720f9435585e30cce35d448293b50f1a194a30fc1d1013a0f1c12a83991e0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14acae6923e802f034c369840f0b2e005c00e82a5227e14ac3ba83cd247e0a9c1b6836706f60df412e94ad1e264524328879a803b101c014852b004600720d0c38b0bf9008e2b6861e803b007441a819c803b13340b185790941005e41a86d30a56165c011801d002e06cca3485eb054a0dc41b983c7026648fc24f916f24d1034e369865b106a034c96c870f097612f440280290342058c2a040d38cb60eb429586d30ece538c069849b0e1623d42fc879f097a19cc0158771106a124c2a0c579232d126e266854127fa179a249c60f0686188c1e381a081a7196c1d688350da61334295859701a6126c47a87150ce617e425e8493005615742bc819c81a70364069865b29c60eb43c1868f0e4715e48aa941e8d1f200c402883503410eb632d88350da613342958597247e104449f87c7127a1eb4910868f08b20974339802b0aba15e43ce879b2322201438593d7075a12940fa829d0e460e0249ec8350b2e14ac91f8411127a24fe3698023002e17ac099493d8a56103c32d91490f3520d6369852b07a60be406d8407127a196c0f7946f054e07e412e9149106a1e6a49ed529227e51ba491c7150cce1c5a490cea50ce620a2485c0d5019e0094a2d952a920b091c020824080b30cb41938380801f0164046800e92070b5c9e2467180e219c2480c5db080923fe1328dc88f8f15dc3a387f72b6a1a5c34587c70f2a0d9432690330bdd23ee267813c91eb0334a4f48efa2de187a474c4cd27f109e613c82750651239e00a80110271218643093f08ba3516c17c40fb8fc617443a380fa91970e2444b889921da21142d7814302dd219e7ec813f1ea520ce0bd92fa8fb705ec3ebc5a32a5917ae1e685ea806b15d401a4229800208a2393c385199514560b292aa86db0db428a46a3868a5352338c001266d198e37d95448cbb00fc97646538736524200dc0150035192e1e2918a80bb15b46644045808a017230dc57b0d450d0e1b78342839f1fb40e741e9872e1f5a0d5c1ab03d117b61e68e6c8bd751a4a2b45e78b2e4e122f0ce610ce1128e303951c85ab0b54a11444587524e3a1eec3d127390d0e1be903a867f1fac33142a987f248ba138c39f0796007a0dbc2d90e55007e3f4801f13ad06d63f194be8363219437085090ef5069e2d194c10345063e1e587ef055102ee41985a880731f9c1384021929217ac2f381b3036a06dc01c80bb07365614339802b0686008434f81350dc60f844a7818f088a3efc148906480430e6cac281a7004206c40c9833e836306640c9894f12b225e44a1867302320ee44b885630b0e0614428895521e20e443dd4021873606d40d8827f034e02dc0db81b1004241221a1c1b5036e1ea41e58380834f25e40da81b1073609fc04e95850ce621a449f40bb807225740d3894f0366005c00e81b10566251c05d8081047d069e4a782b712e904d63d3951281770acc4a3865d29c500e60d38949002e06d401181b100420d0c0b5803907ba29441c188d7094621344978877123a19cc396828321d202ec0898575026a507c4338a4a894715ac0da81b111ba386c04e910b142d0f760d98a150946173201cc7a70fb600e21a1c94906861e9c3ed864a868725240d981b503620d0c1e38a150fb60e6c2e687a9115209fc2f585e103661b4c06d86ab016e186a1a1c95d034f25240da81b107b2069c1ee85ed0c9624fc1d3958504fe19cc05b8979119624942f585e10d560d0c1a9834903de27744e794ab11ce268a2f6c1a707b205ac01c85ed0ca625e22f6c34f12a900e60d88038834f0f640d881a702d617b401cc3a90e4e00e22f6c1a702d60f642f681a4834f0f642f585e1036a06c4325893f074e561413f80b70d56069c2f585e107b2192c49f83a72b0a06d40d8827f016e1aac1a18673079a0f4c47788e9071625e2477c9bf136a26b433c8567228a2262325c64b127d23b61ea838091d306cca0d8735113229c454190f10ace549a473c1b522b1232e00b801d004606dc0d880210f6e549c39685630ace0c0409a8a668e6b1cd4a0d429598ba0a549df40338066277c8e948b38ad24ffa112c8f5041e08947a247df86820b2ca9747db878e1f7a0c7c01d0042063c06e464b91964b1c3254039802e008445980390fb602ea465c1c3026922ce0da81b1116600e41d4827e916706d40d8839f04fe00ba455c3890ad205ba435c6bb23d5219e23d8a4690c3211446b847a8a1f1cb4287485d8fda0aa2329c3a110b917b694c86531e16194c1eb85ed07b204d43d485e10bce06dc0b28ef50071194e32981ef06a6251a42ec1b7036220b6180831b05fd194e09a8653074220b40d8893f026a25e41db83890ad618ec9c08314905b27fc15c81ef13b9206e2c993c6902f14cc30f4735912e43b449885fe8987200c261471987163ac43dc46ad8b0e470231dd0fd07bd17fe62e9471277d17ce7b99013027e3fca28bc5630b51143e07c90f2898b00a4132434387aa069e0d981b518b5047e2bf8718807325744a482bd12e900be01c802f06c6194a042c3950cfa12bc4144039805e0f244a18039005e0f2c4be4039807200bc1e3808503de25241568946810b27841e283c7140628043d2815d0232021405cc851290502161e283c714060d14165838d075e220471a8872807300bc1e383c507960f241d794c1010a27ec5418a23137e) (ReplayFast.packedGroup 6 0x8b611689a9032a25024d4c00d07ce0fa44d984ab1352040c4e049a9845a4f744c1422d801a11b4116855112f615a40e1897f12ae22de1db86e6845b08b441ec00d08db12ac4b1422d845a0f5c1ea82b7135108b62a8856907ce0fa44bd8039045a0ea41d2883d116e11b4052894a907b0e24410884d1b6a27b4a7e89e88aa30f9c1f48550845b08b415e894a904b0f5401c41038716159c41e400d897214c4412800d138627042b88102938714c4412859512f626de2b887f90b852636339870c912b0b4494a483d8cf6225474242c787f226343968e8d2bba19cc16391c2904b00344a285310ada16542e18195128215ac0ad883d104a25fc1db880312ee26dc2c4896d138613341a493f912b5209600689450b2a14c42b68824907b257c0cb883c922b266c46084fe907b00344a245a78e5a1eec218c6731d190aa60cb8199130509764af822312fd05fe1d58038801b00342b8853102071fe4144405182ba0fac1f4853f10ae0612006c4f102f60fac00687ed150a16342038a790236201c4018a5314fe51e4393932f23d6214c5128a3b0d7620741688a110a0a0af41e6875713fa462c19c87c9238a01b461e94ad02fe17b2006c7ed001a16344bf400d900e1fb400682f302ba1e8c02885a71336159c1da838b04ba27242e4885506920d4c1a7810284bb05cc2e0815d0f46169c4cd8567022a046c21889cb112e24c4298857305520972218c5310861040e49c81028b4f0ed42988851113206144e58431829205142e083e7086242347af843f0b4e4262218c43308623d9c7b785a78df2200c4bb4051938e263c52b83c30f46057402890f11336159c083810d021e291450c83910b4e292408d8c8123d6215435b89391006293c7168a05127a36322d3c3f900ba1cb40b987b70ce6488a028c3c30b4d00363f689c70f4605741f583e9001a295c1e1805110fa169e4288c81080e2922028c98f0ae614c42b38a450b4e437c4929535149100363f6800d0a6205ec41e8051033520f61da87a302ba0fac1f4888f10fa225c42889cb122a0612028c5670ae60ed43f6800d0a6220f442a81851902045448a89cb112e24c412e90df00a229ea48ac3e7029205147f084331e5120f61da87ed1272227433c873313960d4c081c103277e0f9c401883d139a288450e865f0de21bbc25f83f9211d20f673a8e811469040e5148e75147d00364e387a30a6205742ea800d000a173c07c89c5100e2724428885321da2154878899b103a225c49c85670b4e0e2c1da86790b921ccc0a78103135a20f448a876327422684514927114f5169e4c785a7148a12fc1fc914f016e13d42a989ef0e5a42941ca9178938b14c44e249cf80ca009212eca7314ca09749d045a78b4e29124e5c38b2835271e3d1853102ba0fac1f4856b072e223c43e8843112e249442893831c361ee48e080f90e5a271c4e4811b0282506c8798a489393520c0c283b514ad271e07c89c5290628a43798a3e938b050c09f814107ce41ac2198f5293870e5c31d83df00a61cb444c8673108a3a349c180f921e629dc33d8a64937f159c33d9314937b15ac2b38994937719ec43b45518cf615424dbc7a307d60fa443f93151272533a4dac593104926be0cc8996935b0fac08d84fe93571cb4878954885ff20d40c84095812a3b3416883a3209a1b740558958812b3b3408782d10746042c17f80011d2a02544d5895925a126ae168810b2596009210ed0811eee087482f49a784aa0d9416b82811b3a446a284d0ed12620a52209c4530756186c23181630aee1e9c2ae88fb129e14242688217127a51cc2098024934b058c13284530b3e036c17c855d28e613442e894388d670b4435949a3873653724cfce1b263a10f2010c40f0af2058c20384110052499c22c845b0041266e1f483eb10f9264e1e693cc90530e5c414498d8aea43d448e80f9125a4c5c91849878aea1d1caee84ef1e1a133c348821693031964260844e8f9701ac8c642ed8ae21f2a00fc3cb073e15ec00f41dd809607720e0c2ed24ae0702069c60f0cd2085a010c02101a5242e010890a8f8f00843e340fb804203ea00fc021003d09c60108270836300840d845d180421742223c021088d05f6010817c84d3008413441eb804207aa01cc021007125f60108c5692f3008463b49758042533248cc02112310ffe01083fe8bc300842f0472580421c924b8c02121b925ae010911e92bb00848a449598042516a4aac0212a491f8601087e090270084409494f8042517a36bc0210dad252601094068bcf00842f34947804239824a1c021267124fe010936087bb00841ee493d804244f247ac021208520d60109016867f008419f47c9804248aa3bdc0210ef51b0601086c08e4700846c8470b80424e8a2f6c0210bd91b1e01086c68d1f0084732468d80424fb2311c02127ed17e601093e48bdf008434645eb80424552116c021273d019e0108066844700843e44217804217ba012c021004900be33991b2804300bc01041ef842e088c79c402183de008415c895c83df07bc4a3402f805e09840104215a04a085482e82131ee9085611682151e9500ce04680328a8319ec02942c18582415481882131eb50846108905e8937420482a82152061124e2938d40875b1adc9c6437d899a149c28d425d8b1e52620d9c1c90d99034e8a48722803b)) (q (ReplayFast.packedGroup 6 0x15943d2815b2616149432683d911ae16ac253887f125a1b9440289750e5a247448d846a93070fac1f4802303624fac49a85850fa21d5c2b287a502b64c2c292864d10fe24b44c189750e5a24744c394c114c1261e32683eb07d2008c0d893eb126a16143e887570aca1e940ad930b0a3a24ca4c1c0230b0a06c42b283eb07d24fac46b8db90f4a056c985852508f629dc2038a5e92eb008c0d8856507d60fa43d2815b0b0a4c2c326851d100a1e62326c0230b0a06c42b283eb07d24fac46b87a502b64c2c326847b0a4a29242038a408c9b008c2c281b10aca0fac1f493eb0f4a056c9858973109a22644ba400b85d622b400545f98fee1e643ce87130e7619342fc497587120edc1ef814f21cd25ce0d880230aca056c1f583e90f4a161429f496392ba1e5c32894af042d1f1e3e386970d16257e3b88767042d256e0d8815b07d60fa44ed49578712048c2c585c89297114c75443db8802100c1348809127e0f6c76a41b1801a06c44b944878b1251b2205c57908a6453c1fc84b309a2121c20580ac86630034198494588ee1572346c59b0d1a064236dc6db2a4d250625990a4926f153472c40ad815a02cc012491587f2186c2598409130d0d6ea60817b06b5231e29089b891830d3c4e541b1836214842928963080e25b2458d5bd034522461328966907b15fc41e481d876202ea0d8c9410362207243eca79031e294a40ec02112d9145e1f583e902ba161c98544ff89aa049c082924c8553166c3d384cd0e8e46d429594ca84bb00340d241b19282008c0d8825d09fe257c08e85170552158c4bd8163023a04543d3895b12ce0f3c231859f25fe2026448813c8abf167c72042a98b060aa228bc5830ac2257c154c95b1cea255c1c2834f055113fe0d8825d06b700340d142a987d60fa405d835b06ba4c2a12ec11b055106c6011851703620fac2c184ff103a23642d48563101209741f5858309fe207446c85a90ac621f44a287a70b060fac27f881d11b216a42b0855f126e064c5228a5708c622c44798a4e91632f9c4d28a0490fb09744a285a104e2257a404c02307d6160c27f881d11b216a42b18517101221f44bd489189a223d243ec3ab03692026011858307d613fc40e88d90b52158c28b8937118e20844048a85076e36543998a3b1cea2892404c0230b060fac27f881d11b216b428b8937118e208443e88f3101121f64bf83b70de21f4a404ca81076e36543998b1b1cea288228bc1b107d6160c27f881d11b220244c78517133a21f44d08d7f0ac21d1c4ca81f12b6e262415e899890fb160c1f584ff103a236428b899d130616a42b08975132920261f5858309fe207446c88090b5109c62bb82709013158c40441b187d6160c27f88c710ae05744e181851d22520c1ae89150ac2158c0d889a1131e26544ce85058b3a007a0d8c185077e520c0d889c929822a120d8c505036120f62ce82708363294c5168a05148a0eac30d81b08a0b0e744b3895b12f6186c3f483dc88db03e4086810702aa045449f446b9482297c52c95bd14c10aa60c9894484bb27040c98a52804725cc006c023001a257a081c7e722950036081819912fe065c4a283190eae1fd4111825d001a0fac1548a79138e046c69e83bf22962842154c25d12da0c643ab858b0f4605741f583e902361414460887d0ad62502081c46b04ba008c00683eb05522904524898f0b1206544d883c30236148c0818c80855311ac15483c3107a11ac236825d001a046c0c28853103a26b40cc8990907b11ac12e89ae88db09742c4858d132e064c4dc446b88da201ca60853302d6065c2358d41137911ae0ad87a507d60fa4235858910fa21444e9894488db008c4af446b92da0976293825c87cf1044040425d8046257c0cc89dd08da097440389df07ce266425e854a87cf201c0cb83eb07d2056c2b483e70f4625dc4a2897f0b1a0f0c4478051097a210c4ec90b087cf15a40ad819707d60fa44bf897b12ee25143d28ddb0ffa1634339883d129509760cb846d13ba11ac0ad85690aa2117c1f383eb07d225ec12e89451bb61e942c68673112111ae23689dd0552275c2358809a9822672235c15d07ce0fac1f487a30ace11ac458888f0b1a063c4d0446d93ba003423684a712ee20242a549dfa82225da4eec8071a82259a4edd3830ad64b924ecc1432705275e339867b1bb6267212ec023001a259c4a0825d08da15444bd49bd937a26742b48a6e922b0fac48a450fa1e221149c1850f12390df62c7837c93ab0b448f74079814e01e24e6c75503e1271e53c852314c126464cb85231321040e8d684fe804714cc01181028a27114c2b781650b220be406d8d8d0dbe369c289895180521572081c59112ee040c00689670ade114c4e3897f005227344a281650aba0adc4a882f913aa03cc289943893ab0be406d9529025645c46c649cd801a00a41db810312ce029c44b82bd0e66252c4ab81c3074225ec33c82b712b625f44a849c78206259c25a856f0a6626d24e2c7f90e8126fe202805c93531fc42c986cf205212f469c863927a120f60529362902f15a43734103845a040c4bb422d8ada205a081c22d02ba040c2c6883d12f605ec9ee9298907b0fac1f489be820720f408189a9150a1fb48a582b7142126a69ee89a882070f9c1f481029387162c4d691ad28f126a6116817b2531) (q (ReplayFast.packedGroup 6 0x2d1c15e880d1649099e922812081231e9c0908163220a011c58b8b2524762d1c1a4809084a72d2c0908b4904ce2b841ca8253168e0af415d8b2515960e741e393cb162e4e1c492949102b2172a129cae102420d3459282b915960e549e58252869b0f1c1ce94dc84cf2d245a5812104ce2c1c1c8853f168e1544592834d01220d0458b455184aa0f1c8eb89251d0a2cec2a881990ac62d1229fcb491696099c5838391024214fc5928253069b09541e183cd25ba475c5658897069a0f7a29fc53f04b9099e0238b25071604840b187c904a717f458b41219532175c59282671692094c57082bd02422d1c2ead5b71675094e1338b490baa094c3fb8b4684a7094c58385d70bff2c9404882bf06822b2c96e8b168bab099ca9c8b4884a7099c5a48a990bae2c941298ae1057a2d1c0908b3b062f1a74a4041219b6a029409085d51085094e1338b490bae2c9454c825315960afc91d8b4684cf2a642eb8b25071216341e1826715c209543748b071d5a1f4c35b83172246524c1b18c0323ae225a18bc3c310a2226462e83df018a0d0415383cd162d099e54c85d7164a0e241e187a502ba0ae42e98acb21da24c42ff81f5162e46bc18b887704ce2232374c3890b1a0f0c1d0825322462b2c49a885111321f44a4183df0eae04541a39327162d1ae61e3891e8baf2a642eb8b49073e0f1c1f288010c9b0fac5a245d7878e0e5ca548ae10ba64e1c2ead4ab162d174e2b58843124a173e45688768b97201c5a2450b84aa142a2d7c3c70b1a095428591d7167623546dc4599820e453a2a8c3c704aa3a948eb8673287d14fe2b18391078e163412a91d711aa24942d587bb094e19cc369890e8a5353045a44517a3862cc2235c8311b710fae0bd92ee84a70e8412a92dd038a443458b86cd013a19cc4348b490d522cec0908047164904862b483c31166361cac3409185160ed415f82bd15962b8496e8255162e024458381c5221a027409083a10d9a2a6433988b300a62cec3548b4882430af45708255057e2b2c14592dd162e0244583910d0b1a02dc59d85fd23820e2c8768b4911aa094c6dc8b44812316343d283b502ba0e14165946d2836172435c8897024243b4446809118b9094e3fe8b47056e2bd415f8acb25ba2c5c2fe838503862c1a048c09104a50fa64128b4706bb0adc57a435b82f6073c3f68b17026e04641a490088663065454c425d83322d120d8c851126a3694a418757022a2fea011c19716890036402930c80170e249304005836200140b5825c800b0014235897e800b003400280230016063c463400b801a14740d894c112f60e5c3d180230aca056c1f583e900160cc429f887f1336256c426892d11ae03e446e891d0f7616ac04e872d0ce6129c92f89668663003428e94c112f6008c0d885830a4a063c532805114b50036235800d12fd05c6294805189660b1a006d4c112f601440d8816b001a0672028c023036215941f583e90f46056c985800b0f52160c0b2889112d9002e01181b10fe625dc2568550800b06c401185650b0e0d6c32680050a2e16a43d1835d11aa235c9f090ed108a04541988a530236386c8e08a79144a28ec3be8bfa800b00143d1800a800b19341ad80230b0e06c42b2815b07d60fa429f887f10ae24b402880050e5a24740b88e9114761dbc3a5873d0fc105c60d8815b07d20fac01185650b0e21fc4968051000a1cb448e853f10ae19341ad8a7902e216bc08a859882e30d6c0d8815b07d20fac01185650b0e21fc4968051000a1cb448e887d0c9901460d8815b0046161c2b2899b11ae0fa41f5853f109a19341ad80f912b6439c23d887c800b06c401185650b0e0fa41f5815b0a7e215c1ad800507120e3c1cb8a53144a1bcc8e08a3a800b00140d8815b07d20fac01185650b0e21fc496867310ee002e1ad897a800b06c401185650b0e0fa41f5815b0a7e21340b8809d0a3a56544cd88d70b56129c43f892d06b6464c002887712f500160d880230aca161c1f483eb02b614fc42681711336235c2d5835b08ce29bc0028a4500160eec51a86f327e22872005c1b1004615942c383e907d6056c29f884d02de050c02840058362056c1f483eb004615942c3887f125a24744cd88d70b5614fc426817108ce05bc41085d70baa00142e785cb0ba60ed400583de8c9b0d6c011858708d606c42b2815b07d60fa454287a3072e256c29f887f1336145c07c884d125a235c28e8171123a1eec2d5809d24f61cb433984a724be29ca129c253257111ae01181b10aca0fac1f487a502b61614985852512e6213470d93eb11ae11ec28e846b07860ef432686e891d31dd45fd464d8362008c2b28973109a0d540b8809d02de03e4326858507d60fa49f588d70b56129c3d2815b2616147443f892d2982529c4748709144a49ec50e48e98362008c2b28973109a0d540b883bd0b0a0fac1f493eb11ae16ac0ad87a510fe24b451d927b14691ba652d89b311d228c2235c023036215941f583e90f4a056c2c2930b0a4a19349f588d70b5621fc49689350fa611ac4ba8a5f29821ba443b8a6092eb11ac4c183eb07d2008c0d893eb126a16143e985650f4a056c4b9884d1c36235c23d864d0b5621fc49689750dd221dc20394c114f125d653b8a2114da246e3a7945c88d7260c1f583e9004606c49f589350b0a1f4c35b87d10eae) (ReplayFast.packedGroup 6 0x396035809103262aca035c0e500d607543f48b250fca2d1c0488ab3051e2b8412ecfa506b907565a581d5168e0394ac78a9901222acc0b2825d167611ac6dc84ad15c223544988e2d15ea09541e982f901b604d41ad82cf81e217341b6813980da04e212ec1d501ca01ac2d1828f15c207c412e8e3a851f07545a3825d057a2c9212ec0e50ff601aa0eac0e50fee01aa090c69f0b3e1e9c0b281f108a612dc8cc956e81cb04845a380e504ba2b840488ab31f4a2bd40ea82b71649075607287ef00d5048617280e584ba2b8454c8b49072e01ac2d18b4b01ca2d1c405862b16760fa457a81d5008e2c1a072cb4b04ba2b8454c8b49072e1e8c0ad958f01222acc9578af50782048459d82f3164a0e0c25384a9086a2cc449a889911ae19643e987d107be16a435b8757051e1474388879b0ce61cb4434887721ea1184492888f111a1c74072830f05c2132c16742f3900a01aa090cb4b01222acc12e8ae1255e2bd41e0859f15322d2409084b712621f4c35b927501ae0a3498c42e58fd601aa12ecb491532171459d834d16922a642e28b3b00d6024455991e515ea2014179406b81222acc035825d16920b945a5857708890b96035825d16921d0459d958f01222acc1728b471b7212b446a89311c5a2bd412a83d301b6194c1adcb2522d2564a172c25d169220ac035425d85ca2d2c218835b164a09741d6c2b7168d09760488ab305ca09721c1c3b315320e5cac785ab11ae237c159838310422b2c1ef81c529262c1a172ca9900d6563c1ad8b25075a16ac17288d711be2bd442290f11042448c9c1891d18060e841758b06875b0d6c5928a99072e0eb459d862b168e563c2548b31086a24d446b93a10b521d5c28e892685cb0edc54c83970f46056cac795930b560acc14788d511ae2b2c446884521e20e0c0e29383123a0b9458343eb873650721d6c5a3075a2d1c1f48af5034a194c03543e995322f9c49a893121e2114c43b867309150eb61ad8b25076e01ac54c812112621f4c35b937e86b701ac0488ab307365062035ca9901222acc570835b164a01ac5a583ad16760abc2358af50da22d1a035c35b164a2b840358b492b1e2a641db83ad167636d42358843108a2d1c49888d727421f4c2d585a90eae1adc253851d0bf10eb61ad8b2515c20e7c570806b2b6e2d221adcae10a5201ae54c85c5167601ac1a6cb470cfa110c43484a7095e02749698b3080d70244559806b04bb262c5a5406b9532171459d845300d62d1c33e844310d2129c257809d0a2d01ae0488ab30b3e2a642e28b3b024212dc8f2893115ea0f043e986b724ea01ac12e42f3855e2c9212ec3c104ba0a3632c918c84bb174c1d6871483ab2a64ac793f1108a235c2d585a9094e1474163874c812302440ea87e3051a075412e80910afe0bca12ec25d164a0a340ea83a9012219343fe83e885e71f640f5425d82f602440ea8223033907560ea8587168a024412e8b2505e62d1c15b834c85e707542c38b45051a02443f884bd20521b3c3b287d90e161784328870c84bb0a34a85809080bf0e5c02f41d5969202440ea8b4504ba0d6c0cc8b2484bb09745a38a99072e0bcc428805f908a43c4742805f16750bce04881cf23822c5a12ec25d05e507565a4817b0b46068c0ea87ef012107562848b4707d6158c146853f11aa16ac2d48db9094e1d340ea8b3a8a7f02442ce90ed23824ecc58b450984ba20ca245c5631086235446e85ab013a129c8c94431a2962bd21cfc2bd168d0d3657a83358fda452a146cae1051a2c9404882bd168e1fac19a8af52296024219ac28d164a0abc570428d851a2bd49008090851b09745a3826785622b8212ed4030121094e2bf86a903e2114c05b8ec909da122a090c843124a2374a12887681730e641688d9f036102465a5809115ea16341e187a502ba14240908b0704ba2b8415882af168e2c941338b49073e1ffc9868b170596548412980b884cf0e3449288d52756099a12ec25d164a024457a8b4b0a12225c0908b0707861cca12ec09115ea2d2c1468b4929da2d1c35d825c851b0484583809115ea2d2c284892511aa210c2c683c30f4a05741c8834d168e0ad49e086bb1d0a2b2c49a893923d62cec42a811518ba0314146887305920b2ca688b1715320f146d580b71d920cd408381fb004a47e49de434d8722528c54c8ea103322cec5a285670b5216ac3dd874d094e19cc40286468243024457a8b4b0a1216340908ae105620abc5a38b25069a509c5a4434d924a23549d5839504cf174c59d8a99096e06645a2856313a216a43dd872d0a3a10c43a6412181222bd45a5812124762d1c15b86bb164a09768f58253aa620972090c09115ea2d2c5a48121168e0ad415b86bb15962c948f5811504a6097608c8b1684a70b444788bfb0f06385a090c09115ea2d2c284892502422a647508b3b0ace094c59282b32a4e49448c28aca84a72d2c0488af51d422cec28488d50b1a06645a285a90b56147425384a91662201449986590e2e458438a86330e1504861d0809115ea2d2c2848925108623749c18877123a027407c86730e5a0a141ba830281232d2c129825d15c202445a382bd0d722c92048c091160e0974570838d02421ae459282b915964f2c58b83410e6a07e4311425d81222c1c09087c5168e17fc2d7825c812304840488ae104ce)))) (q (q (ReplayFast.packedGroup 6 0x10448ae480b859603fca8d48018856107c7ae47ff895a29a23f9c4cd0a564fe23a2c6572a21123629595370a561dc43a24403880602d424642998532416a3f8c49d0a0d1f961c58389153d1f865788b3914d22cd23a0c8f50e811f760b389068fb30084aaa47418e8202bc01247c58f52095447647918f223b223dec14120f91ece1428283009647e23c8c1630afa02dc2298c828c0342e485b8fed211e180438d81c08d4f1ccc58645438a864c9234ac6a70d2a085a3a0c7410049115e22b85ea846b08d410e478f9fe240440a0907686071e3c181478380024c8a3bdc14720e11dae47a84d509410bfe1e982fe8ecb41f480481471eb51d8e1a4834f19991d16266895d12be1004aed4741a3f2472239ac2550e691cee10b872b89a61caa39ac3a725491c8e1c294fc8e434ef4012469381561a4a38ec06529e5078e0f1831c8e1b47e41c046e984fe0a0c303934c873f47e41cf46db95d60acc56046d798aa4e2418246cf838a443414187bf206d1ae609f8fdc81db15fc07646a9a7ba066a352c4530e4225222f0c1fd0bc11a763e281a48d2702c4012411f87ae0242076c69d07aa0eac0b187a7289a1f8c3498dd727b21cec3a281ed0dae3c4c8ce80ed05ba565c08f469387561f8c6eb87c310261cec349469d8fc654fc0f595150d271b5c3b595b88c9b1d9436b459989a21662325d47312b1017e1d581630f4e017a209c59f0825191e2b285611735188e3528693042d04160e282d11d2a3154965931304ae041401245ff8cb65392007c71b0d7e1af4007927287b71ea42d0813d09a223ec1eb83da8bf3158c2d588c5275508d611a8f4c848b07149aa82448baf200ca0645d58da612f406445cb8cb61e5a10dc21b094116be63985fd1765169e2fd85818e6e244c28445778f5646522a8c7ab11f514fe65e82bd18bd14a6344800f91fa14a2002c005001d057e002815e835700140d54529800a22ba28bc00511c5142600288bc89970014470448b876a0ecc5df40e58e2e19cc39180e488ff0e6c0064461900e1e42225c3d30321111e2b784bf0a6e26d2218c7f12335086e98384d1127902f610d80bd241a467a1fcc3f90a6a26021d6c3cf075a4bfa1f4c3b9087903de12a83a707a605947248f0727721b1c15385f5020a44e4169855501ed0eb64ac93fb073f116c9cb438387661b9a1b6c44b1dc90d761c8862a86b7235446b893121e21f4c3dd86b713190d3642290f11b3e23748d3887686631fbc1e4886e864f0f24187c80510dd0bce1a48ef085cb169c3dc42e1a246235a14dc0b7226d060e0fa829b018a060a155c6591a310a3e1ce800c84bb2feca1e864a83ab1c2c4d34039875200e2072d4b70f7902462ce8090812b551c8e040918fba1d944a1405f9012111a011c02303aa017c04a8af480bf2d1c011805f164a02445598fa504b9025602f8b25004607541d64023812a2d245a580230b0a2d143fc80e484cf1d541d288d111ea111a072c0911566008c5a58585168a02545a481951532017c59283b70a721b9ca008b06812b2d2c0728a9904ce2cec0118585168a017c59283b7012a014c33d822d168d099e0118585168a017c59283b700ae025602f8b25012a2b84173835306922c1c5658b1704a70e840e282d1105903960118b4b0b0a2d1404881951565017e01180911566017c0cb8b450b0a2d2c2c0827080bf0244559819701222acc02f81931531017e0118b450b0a2d2c5a480911566017c7d2947715c2171459d405f95ea008c5a285851696500c5a3826700be2d12035c39b25e21dec0e9903680bf008c2c2950b1695008e0488ab300d62d140118571032e2c9402f8b4b0fce111457080e5073d017e0488ab300d62d141988091156601ac5a28197164a017c5a3825304bb0af4570425380d62d149c9802280bf008c0358b4501222acc0cb8b25076e070c58386e70ad21752011c091156601ac5a28331169201ac5a28023164a0254570805f1696094c5a3809104ba2aca129c56b01222acc40d8af507661b9c5838397039e0cfc58b81d306921eca02fc0e5168e0edc04a8ae100d62d140488ab300be24d471687d315ea1adc078c3d322a50396035822d1689025615e8b470b8a2cec0488ab323ca4cc2011c0911566008c035c091156601ac04a828f01ca0b8457082e5164a03c45a34139a9f61d02078c3b702ca094c59d8561095a564c23f86b715ea0f4c12a82f901b604d4155832701e204e2172c4e716950b860728b25073e0a3e04a88f300d5025604a8b4b1692024455980e5164a0e2c0ea8b470c562ceca3b835c83ab02447858ab2805f158c04f802f2b3d02565a4806b01222acc04a80e5164a0e2c0ea8b470c562cec15b8af507a60be406d8ec901d609541f7857d016e0e9c49082a104fe129c0369183245d07560728b2500d602445598ea1255e2cec57a81d5094e12a45988659076e0acc565828f0ce61c4435b87d3126a24ec87888212a921cb44728733160d0a3e32c83b70716158ca93809f124a147449893a10eae1e6c3a786db160d075600283b70716158c4b485ab2b26235446b88df0d7e1af4159893121e2208456593a12a92549c1ef871b0e5a17ec33988e311ca245c58383410ec502565a4856300d602445598ae101ca2c941db82bd168e0abc57a91e505f22cec34286db1c7a2c1c1a48095162d) (q (ReplayFast.packedGroup 6 0x36d446d8a9e8c3b2a2c30e8ad68e072d5c9d58ae88def2fd49d58bb48deb14945de46e9878a4c341b291e88dc7367c5b1467f8cf619fc5db46dfab062eaa36cd4c10fb119c654e8db515c9076e0ed8a8c8ca72a840528ae88c872ba431dc2b116a918c60a08c048c5347e439d4105874e0412311c535122918361dd895684f3000413c45e58aca232a0eac5e503a917de37b86f48beb058ca9145e7871e202a17dc2fb0f050f6e0b283da81db4844076452f877a14ba13dc7f904f5173600e8022886710cc94845c984aa282a2a3ccaf0ce10bde1e682f686230e5c1884543871218ea29ec3b50b9114be08e87a08a1b0f4c2fa427b8a6609ea277c3a112f913861d983b7076a2f12263c3b3076e2bf224dc01d15bd12462b1838b017511de1c58389173d00be1c5802e88df03fc9294417872e105c46b44598cf6549a1fbc3a1108a300c873834901f20d343818bd8847f007411f43f181c2001211fc23f16450fae5ae8e1b178d0b6e56a8af305b62bf21f0c2af15cd0bf62fc93ab0d0a14f423742dd814a2b6a16dc5850bf109661c39260848319e458d423f965617e456d42358e361602110c52b0f8e56d2103c65b048107fe47981a483f72cfc5a186bb15e506460c88ae683b736d456a41d5a42a05f20c8c67915b105ce01081a4808b0e6c986401d808a007432987d8826309540ea4049963a448c54840458fb220143ec801d008e1f6400e85a3008a00840ce40458b2e036c17c952901e208d436f86d90b9a064c26683c704aa0e6c3fd852b12ba1dac18680450a8e13d4195804905fa1e6a077d2710339007600e80ef0b4605cc098819c82e7101c20785970a5613340b185791b563a84050895d09de13cc0ed91112536182c275822109221c3a098c7d9073603bca0c41298a4a2ce2093cabb2b8e2c7a077c7d9100a007206ec6bb2b3d025e5678abf15922b4c02ac5610ffd007602a8597081e00743ec818f0b460fec010958f080e01542d180870052025c7a482650cc221b4263860c81a71aec2fb401d840e007204bcac7159e2afc56984af14d1015604b87d90736015498685a30a5e0f943d6837108b2548c1f540a18f5a519a04bc3f10fb201541cd83e506de168c23b83ea80d31a4c0b993c480cf2adc5538a69157501562d1879500a901665a98ab927822d5a02ac40701de01643ec839b0052015403480dd012e312c04c85a32a46067202ac059024e019c02a928880cf00a4077805909c21f6409383c50b46091c3c3833706760ddc033888f0132548a02cc40700b21f641cd8127078a168c09481fd03f608dc11d813101a649e4050887c81a70e6c1e285df242a522c93c827f05060dd40698775067214343cd413180b204a4093877d03f61f641cd83c502620ce41ba88bd010104c63ec839b0b4618c2094c5a3098e01643ec8127078a04a40e480410322179c098877f0c8506463bc94f68263049c3ec85a302520724098805907361b8c3338259050a104493c41318b2e46f43bb826882530e6c120878701160cec094827e80b3101c02c40a184fe0a0c1ba849b0f7e188c199872a80b3168c263812702621f641cd83c500b238e40c787870ff61e4c374812907ee028449b40598052168c093813103f607f43ec839b078a03bc12481c9038e312c02c849b03fe0e0410b82d710560672098c127047e091c0e387d9078a168c3c3833701160cec16b812902621c82093c407024d04b68bb8db10501049e3ec812708220b6c040412781de1f6427c83e10b2e0e6c11f8247039207143c3841118961ca2077c7d90b46049c077929506ea0b5c3ec839b079206242d18407127e131c43681c7117a18a2077c5a30fb2049c0c481930ff655840c780d705b6101c43680810fc214ac2a180ef2a6d049e0c987fb031e351416d887f0792166c0c8812d024e47e46a281650736116ca4580a10bca22a414081c505b90b6e3fd839b09f2071c11f8891007a195c43e4097812e483c13f41ff878a15da0eac1ff03aa312c1c04235878e09541cd9205046a064409682db28a1075616c820103a9231e0ff85cc917b071c97e479587f6131620384c4837f13340df92848c63351409484791e060672094c1310251126e1ba825906721de410b4235816a08d21fbc33b067208e49b94235815e02dc43f41299a8a067434981730252240a115c6310cc1088638a86350e2e248c4aa895d0f29087e3d586951151084624d8211043e08ac813421d843a08d47ad822120a903a61fb8f5b01d241f2108c21120951ae635c9008915f54a4a2c4891838e0902386c5db26010b761cd83c925fe049c16e870c911f06240ce460d8c1a23da1f8c0292b7d0b6e12a917d07e247240e382db00491dae1e38255073644dc30981f30d551bbe37a90b30dde42f237ac6eb0dea42d22a1c247033a06243b584f90eea150a431c16710c521fe0ce83e10d1921f69ab828290af19a472c4833a43a1572418c1c5206e4432416c19d031254da314c27f247218a23b5c165005209240e3876a88ef0dcc0b184cd0a5615e4207926708b211dc4ae817309de45dc13f452f8a5e44c48fe865f2412185c4af482b84b2009422e873a904b2ea45d28a69174d184e142861304fd204e20380288e770094349809a87cf101c1f34059825247e402c47298f261e34327872923961cea394c7290a36) (ReplayFast.packedGroup 6 0x15842d18adb155a2ca40b284ad0562169457788d512623654588877705f2096c0d2812b12e2019a14cc39f024a005c02480230a42345414c41ed873e049400b8049004634542f587a70ac21f842908adb155a2ca458084ad05621a8c45085a515de2c4454988d507a615fc1d588bf05762b142cf80db05f20454aa187570ed20cac28084c9236a52fc0f6878927fa0d0a2f5c52105332b6c59482991655042e168810b12b236621cfc6b3024a005c02480231a2a158429085a911ae43c4479877882632b6c6da8a92824b158400b804900461f842908d150d6604942b08aad165212b42d288d5126236540984125802e008c2b087e10a422ab42f58b0101ee2bbc1e08b6d0eae1d8458882d1079e4d44989812b024a256447a839e8bd715843f08aad075b1a8c098c0d11621035612a83cf074e058c88d8281115202ac0988381054203544d340d19b560eb40c480d701a223d42f5937a8d670124aaa40678e921aca024c04900ce005c01185210b0615842d488d721e2530438140678ac2005c03380230a4220b45aa88490e41078e1a581e29093160c1ae872a905b11fc0c981268e432c3c0c9872080cf158400b8aa1004611ec46b90f100ce2d544dd872ba9822d5a390cabb0f8e011c57e4067954211ec46b88451c362c3c19392ee80930124a60806689d3235446b893121e2365456c93ab163912a63b0892a886b2c6c5f38aec80cf005c01185610b0a14842d488d721e21f84033872b095a008c2b085210fc210d425440678ac2161400b80230a4216a446b90f10fc21cac00b80230a4215843f084350b0a064c2b08ab9156e019c1ae8047155110d601185610b0a16a446a89311b2a11fc20bc19315550126a608049105614842c285610b52235c8788417086a2a2c9d58a9e886b211421a8db515cd105e41585610b0a14842d488d51262365402485610b52235c42287210e1e1f6454584e915cd0b3e06d82cf05f10126a608849105601242568b53082e2a72024c82b0b0a14842b085a511aa24c46ca88d710920e6c41680490ac22c6c5348aec905b20ac424882c90eb14d438f482d8b0a14842b085a511ae0e6c43a8047105a2a7454f835d151d21d62c285210ac2169446b8875114221f45a9887f94d22bea43ed0f1137612c45854875953a29a45464849a9da212441585210b0a15842d488d511ae24c46ca847f163a10d4548484990564bbc1e4847f0b0a14842b085a511aa24c46ca85210b0a2a44450830f15fd20b64509123161920ae00b8022905332848e08bbe90171d248e294890d1e25649a847ffa7562eba3f0c3c3106d105e20b847a8f8f0efc41b437f8f920dfc27740178042005a346c2bd16351a1625785ac8ca70d4c1a78c2288870d3c2214631876a0bca00bc0172aa90ba61c485650b0e0ed417485a9017618c49f046439c3633422fcc8d711be211441090e718060d240a78cf918e222b404f44438692331a094d0f102b1005e0c781291686005c09485f90b0a190c221449b8ff6234a221c49b088653045a045f9802e04a459f4481918a0562235ca971c362c1221cccc727e22e320c8cb5f1c362f2a094c77d0252064437080db090108fe4dd8ae48443334c5c389bb19a906460c880170c85064611f8191044210e415e8b54887300745744221832208fc2b085850b56237c41087c704420e1c15e843906eb0d2458d4221847e15840c8877d025216142d588df10421104ac986b707b200742d18ae515ae036c0d282bf06ea2af20c8c23f0efa04a4110801d2a5206445748b57163e1a14aa74191a6ce15842c285ab11ae237c8788821032210e49d58349163908fe00b8643004256ec11f42dba982069211fc77d05b6064c11f42db802e00740e8868d08d6161432982db16ad11ae2fc8b5308d62a7a346ca8b15ce1a34574423f965a161411f468d8b0a20a21bac3d3054e4f9c1ba810b0d191f665458e1b15ad1f1e3be952902511e861c5862a8f2b103c4ae4793a442085a3c1cbb50d0a2fd23bfc18f03451df601092ee8ef3498c5954777879a47ca3b5ca87014a2a9239dcbcd057a2eb239cc739069219e4abb949a8e732ebc2fc8bd88bcb000409842e987121ce42f2941b108605241744739a1ce0e242f2814f28351b6608c83bb08dd005e00b8128853312b446d4273872a1a143d18db5014a210c4248739111a21d4139412982522bcc14c87d900425304ab14299853204a424d82b1167d0a6601087d9280604a45a183c10fb204a440285a3080e14ac59785252b62567c3ab819d105a3ee4acc82988c87101c43644a983262ada17ec193157504a617e812909521b643218729880e2cda321c5c5080e008454a42fd825212a400e840715b90b6e2b082fc825304a400e86d90fb2063c16d412982521b643ec8729003a063c321472b83265532394c01d0ac2161453485ab11ae43c430ecb5327562b92094c01d0db21f64094940305b70b6c57d41298db21f640c781290c391ba62928d2482531ba420381288dd300742b085850b56235c4228407004255fc6da85f9153d18763ec86d90dd216b446b90f1100a063c00e85610e0656c43ab8193003a063c2d688d721e21c0c2c2870f0c3a1d3ca8b470f8b5a235c422870e8dd31b6400e87d9031e16b446b90f111aa43b440294f10e0655348e086e90e432b6446d8b1c8e1f))) (q (ReplayFast.packedGroup 6 0x571c2d48aad11aa235c46c888521e2210414c8b2909ce2cac33d8e850f6a0d541ab872d021e1914562834b02ae086418e42998ac2148458895c71e162ab20f1c3b903c5095e09a9554848b01ac00d8561002e04d411080230b0614842d488d511ae22148788b111602571c556824507723e945774245823a10f43ab84e714122cac3f594e9165108860118a9310c22c020edc7e32a71067e29085830ac220dcae383550c562c7209ad50b003503b697785a104e101ae00d87a90b4603b4168806b008e441428a8163033d01ae0768e7500d65552093d0f1108a0c1a035c0ed0742006c415940f024e01ac3968193107a158429085830b52235c87880f7156e4df455c406b87a21ea41d082d102c60e0412b91cb262601acab68bfb00da462a093c01b01da20ac09387e90ea60f72093c01b0742503c2b085210b0616a446b82d101ee5084ab98a8681ef160c2b088370f8e0d5457d862b15f103b600d80f7024e04d4415858316024bec6a88b2906ba03b45954135874e0352093c561002e0a6401185830a4216a446b8845024d03de00d801701ee008c2c1813503b6530c96487eb1602091459541db80460e9c0da856104421dbc0ed91890fd61b24361896281ef006c2b0882b0b0614842d488d7108a43c414c832b298603dc964432b8b0614842d488d7108a0fac11087c727e22dea14cc01b04b35084977424586ba2ca2110cbc70f8e32520edc5610b0614842d488d721e2076c3e38cad06ba32aa0edcbe129d22f8a09ad03f0035049e5498e1b160103de3f5822127e22e4ca748b9481ab1fbc986404989c21cca00dc6b3003601242b0801701aa03dc01185830a4216a446f882115d2096458f410b8a4202ea07bc56103b6042c1228023163e160c2908349023a16a409380bb11aa236407b8357071622144208b55063a2d5c0ab8155057e04d2122c1db00462bf458f85830a420d2408e85a90176235446c835707162214420831d16ae055c0aa82b3026b07842bf807301f22b4c12288d28217076c3b185610046160c29080bb070a2c3a06ac6b3003601242b0801701aa04d41d182990046160c29085a911aa235c87690f128f22aec57487030f4e3a5412d810b05722b4a14cc0d515d20abc57e4135802e012400d86b301aa158401185830a4216a446a88df21da2084a3c813515fa2aec57482b915a60af40fa946f16a904d61d982af0e6631ba06ace75004615842c185210b522354876947911ae43c40b1832b079a095455d8b0f070a0a645ab813505ae03545aa82bf15a61cd441a85c881ab1a7c06a4299a9d21eec14c8b548657008c2b085830a4216a446f8821161e131c39941db87622c7a092c2d1079e059409a82570742472c405401b824a01242b0801b105614842ec8d7f0ec2076c73a84e915b2491434641db8ac214846bf88d7108a17643b087e12ace076c56c8db51521076e2b085211afe235c42285d90eae0f3c19582af1b6a076c15c82f715110cae2b085211afe237c41088d7108a17643ab83d91516300c873918b06a603e43a78abd060a0bdc11c823714ba1b143cb42c38e920cac8f840f1902a1422045c7f72801006e0928049076e158400b801b0116008c29087e10bb235fcacf876111aa1adc498923b086a03c45554105838a45f204bd30709e5022e00d87a7024a01242b0801700461f8491d808b02c644141618105012e0acc15f8af8858715841618343095a4f6c4124343a7b62e9a161c2b3057e2f02045c561004614846bf88d7108a1e9c04593db00ce03e44558a8881170acc15f8353180e13bc5c0401b8b0a01242b080170116006c01185210bb21d8458e87a116350a2e1c5862b0481006e024808b024a158400b80231032058c00d8b530f9212b443f401b8a4235fc46b90f10bb21d5c3f0828b00350a169fd8e5c8117049402483b70b0a158400b80230a4217646bf876111ae43c40458b1d071655243dd80bb0e5a19cc472939084eb43c41c595490f761cb433988e524da2d9a045c0230ac214842ec875d0eb21f8437282850586006c55c80f715f5006e16885211afe235c87883b72b3e1adc2ec87570fc20e842c2838b2a9202ec39683530116385c00d9489060209d455f850d15450b0e16885611afe235c87885d90eae0acc1458ab915a204148e291630f561782145c28b05a20e841ec838b2a921eec39686730116385c18088a904ea3a54aa8428585a215846bf88d7050a0b0c55c8afb02ca1f22161c5611afe235c1db8585071602ec1a982c2850b0b4442283a105660a1454f8ad121ce07149a14285a1e20e2caa487bb0e5a19cc70b926d1511022e1d0838b2a921eec39686732736006c14287b306de022c0369350858743c41d082610ac20e2caa487bb069a0b0c39686770d0221e470b89850a2d0a6633980d4824b01241db83d90ac2005c2d181250532008c29085d92b3e1d8435b8aff06861a7458584ad14d20afc57594f515810d0e1db959f0d6e17643ab8ad7055e2bac15c899315810a661db85850ac20d3c1c280bb03db148401141258092158400b80230a4235fc46f88210882235c87885d90eba1d641db86a712a60e2c04f87b90cee1a042c0404980920494596412b838a39c2092c0170092008c29085610fc204941cf81ed02560a62195ce950cd6459c81b412b874a1e9c00b8d150046) (q (ReplayFast.packedGroup 6 0xa2e09881270f4e022c00d80171a16191c5cd83b705d21b9c5f68cdf02ca0f3c0cfc3a505a23a54a4087550cd60c04114916682635304093d561033e006c04580170046148411088d511ae24c48788d95024e04c41458b1b19f20d0c675428b8036088446f882111ae43c446a89310a420a2c5f382ff1a1e32e42ec82bf08821d5c62782f719c50bfe00d82210a42235c87888df10420a2c0ac834301a231e2145cd0d1a561764aa484410eae1cb41838ce08263049c0c9819e824f005c00d808b033e008c11088d51262365446b90f1108a148417f8131024e33ac1a18cf682632e7c6958d0f1c36439c15e82bf19c603e46448131189d049e878884502ca0cac5f3815906862e441458ca918f20b4488283a10002049a195cd0d173a11dc173832b2a923384643835d8e5a03ea17fc0170036022c011822111aa24c46ca88d721e2211417f8b8d19f233dc46e88cd10ee2f9c04e8c710ce644dc64f42ff8036022c00b819f00462d0400d822111ae43c446a893102ca2cfc5f3815905fe0e642588b750f922dfa1aac84508d5067eab0819f10550d0e1db95270dd6567a0cfc7e100362ac2045c19f11e6022a179cd95023a12a20cfd561011623cc0cf82ab80362d0a0cfc19f0116006c00b82ab05e6008c29082210bb2235c3ac875d0ec243c41a18e7519f10d0e2ec8757076e567c16f801b2a92549c39685fb0cca0c1c5198580860f0e8c1ec8163079e0b4472e80fb27365224180895905f6096cabc42f38556006c00b82f30a421f842ec87611cea2f4a179c3b70b0a349c5f6838b05e639d467a42ab876e1b9400d8017055620ac29082210bb2567c46b88df0eb21d743b090f1104211046718a1b198e0e2caa4952707be17ec3328653099652e447c8c97055e1a22155c0230fc208845e588df04eb2084220419f8036067c688808b03262014045839d002e006c6948bf30f8e524465d419f8116006c00b80230fc22ac40c98b228117006c04580bb8aca2a5a045c3070036005c05d808b17362e842908221076e176446f876110422e3439987f7171248ec0cf408b802e006c18380bb071209d4290822111ae237c422882121ce386c93080f9011633940338cfa8117301c2ec87570116194c3a387f70b9509d669483b70dce022c66f40bb88ee09d45cd8ba1050a2e7c2c1852104420edc2ec809f11ae02ec3b0867321e20d4c1a78b8d0f722dac5c4872d297223945bf82af16e909d623b82e90556088446b88df108a43c441095871c36498413a8d2d17e6339467d952706ae09bc645427588ee088446f882124c2235c4228e1b21e214841db8c070bb2567c1a987590eba0d0c1aa835d19f209d42fc435da1e20edcacf834306ae0d746448c4f055e52e465c435d876e567c04f832b0f7219944f885a686af1d3c07d435585d22fc41fb832b17610d0e50d8ce3013e1ee433285a68557298c6948d270b0a0edc17382ab19ea0d2433c871928da014c44b85fb0cca24c4ace875b0ebe1602155c2e719be1d3c1748bed01f632142e989312b3a1d5c195851d0a4a0aac8c8432b9afe027c46b884511590c1e00d83070aca558ca608b90860f4bbc00d8307064e2c8a078c7a5078256c444987590eba03c2183c82b0442235c17fc845003611aa14cc2fb04b60092145c64317210a165d087e116bd095e07f9448848b047408d8bce8433161c36c419f874a1d244f182d10d2e1a2c7de868f0b9503ee1d08165079e0b449cd94890602472c8e282fb0d1e0a12058c11d133d01ae3a78e788037158400b8219002e006c2b0819f0046160c290822111aa22fc03582f910ca04543ab850280d7006c03580b1002e03ec11fc3d914b9067e00b801b00d6067c05880fb0ac208fc2c1822111aa235c87690f128f20914a2687e30532452c8d4954a848b158437b84ad08b21ce475a8256847f08fc3d787e32296091211fc23f0cf20bfc29f8eb50516161c5ea42ff855e0adc64642998e661cea11fcd2f057a323a07dcf0b0fd615848cd80fb1d7246a41d782190ac208fc110883711ae43c412b86790ffd08fe11f867918e60abc6504257976e0abc36f424589161ccc11f944d18ce0abc64c423f991e0abc65f40b18ac2005c0588219913a22d411080228163005c00d806b033e086478584e71f4a008c2c180b115f63c2c01184e70b0608fc058c0d1051502ae05880ab12b20bfa11fc2b716a508862c1848484331f5c035419f903201aa098c74f0c8903de1d9873281db04741f4406b80d6006c00b80ed01ee008c2908131289a15840118583043104c62b085830a4216a446b88450261060e168908481ef03b4035801b01ee4eb40c9801b105614842c194030ac216a446b90f1108a19c4256870f151608fc57340f7803603b4035882b275a03da09ac11d02362aaa07bc5610a42160c2d488d721e2553400d83992806158429085830b52235c87888d521da20dc1aa81d10c3a03dc3dd819f15ce04d40abc2bb15a104d61e58183292103b6035801b002e03b409a81570046139c2b085830a4208662d488d721e21de20abc06b01da4bec09ac1930036005c011883d0ac2160c29085a911ae43c4aa69403240203da076c06b0036158400b80230442160c29085a911ae211487887d9275636d40768a9e80d7006c2b0801700d6091409a825700462c442c18521023a) (ReplayFast.packedGroup 6 0x1e9412683930aca056c6b0959f2b62027c46a88d711be1af43b08683111a21142d880f101c605ba06bc3c102ca05ac2cf8261007a12dc1ed93df01ae0fac2cf8165096e0f6c9ef80d700460e4c14683f6880300a440443f78b0612dc22985650a4211ec04f835b0ce61b1492a803524f10fae011828d0e9e159429095b116561d5c402879687d3059426243dda1e216c43dc85fb0a510f6e36584530aa2251c2f784011e190c0e292868482131d3c268810906064a72172c53505c90e961ed947e807b15ec1d2920b298e50ac36286a5007a486a1c3ce89003509665bb8d9516e104ae28e879882171d3c095400f801e006c085825915d6273415e8ad484b30adc007410b801e09642b182b715d60af456a85cd0216088457688d7135603ea12cc00f056e2bea017c74f28a9003e00783d904b200bc5a98b0b024a2972017c01b07b2168c01794bd098e006c57d8b0d16ae225401185211cea2a7cac78c072b3e0d4c15786b715a217fc5734259801e059412c8b5316161e9c58d801b0af632dc5aa808b06bb0994011425984b22c7400d835d1e162d5a1aec1650116008c2cd845310264602154c9cd14b90a562bd81650551096600d83d90b4600ba0b0c8f5052a4f7c34c817c805f1e140d2400f801e00bc57c856316162254011822111ae43c46de835d2a9100be007838b0ac652f40178afd098e2bac4a688950046088429088d7013e2db4acf90f10eba1d6433285a72a9100be00794bd0036158c1d9802f161e0abc56b85cd0d421484acf86db0d6e196ca32402f876652f400d856307b2225401182210a42235c87882af2a921cb407d8bff15d2196c017400f801e2c6c00783d90216173452e400f9e160e1c007816106a60964576402f896e00ba12cc56307ba088446b90f1055e0964aa48ac3230a2b621eec5cd055e2b620b0c01b08be569c1c3800f0716158c71e83df112e226444e893121e222d4aa4822100462c7c0b08d7f0a4a0f4648d8c9c870f3c2c1c3410b8b060ec41c585630692042a1c3c38707620e2c2b183490cf238f438c8897113a19cc2fd8931116a2bf42c2849528da56742d585250d6e1894332871b094e1c4439b8659121a281c2654387801e0ec42b1801b069219e422f8e3d0e32225c44e8931116a05842b18679113a22d411080231132006c1c38aa10aea0c421c3c5630cf2227445a8221068349c401142958afa1bfc20880ac82c317ec2b185850fa656742d5871b0e6e244447e82af02c1003e57f829506922bac2b1838b2936225c498889d116a0884011801708be17341d88e3d0e3217ec1578c6f13ca16143e9800f2b390a567858b0a84c72114a5141c98392094612888010585094620c8425084e3d820e4d5a51ecd06be026840482ab24d4428829481631d5c058409781fe055405d8097107d038608d91ea8147056c1c380ff035d00160ae8389076e1e9460188990b6216341c48569076e300c9ff853d062a225c05180e121da00140c341af8ad20294ad088471106207c1a082cb04c60bba0d5c6570392092207ec3970f460b2c07e872f05d61cc4439831d04a206aa0d6c1ad035e22321cfc7eb27650d563e584a486870934139432b879a07d434794f684ef0e5c13b431b838a4434418831b18a90c1e1c3959085ff123c93442e9893a25aa161d08f215210847b442aba0de3e6c232907685271fb49ea428ba9060a1608a837c820b0e8408242578ca2085a10cc351017507ee1a280bb84ae386a00dc0670176006ca2681fa812f14ec411401b80362d0400d8097002e008c0e08b150ac6088446f88210cf22c8a0fdd5550383019c05d819f8796060e3f7886e8177019c2d180ab0176139c41e81a28177005c01185210b06025c00d80bb0306331c6718cd10ac60e2c10c418380462c545918723113a22d40cf40bb8156064c00b80230a42025c033801b026e04c405d87ef05262c52055c09700ce006c00b80ab0382060c01181fb0eae1f8c50441838382019c05585a10305070600d80170046558c14240ab838202aa0fdc5210b0607ec6638b8919a215941c48219888620720fdc861171a2e4408e872327ea233a0e0c5a31171064630181c08263047408d8bd28177331c5e5887119c502ae04b801b002e558c05585210442235c42281912b8e10e2055cd2719ea2e6c5f6821919bd025e04b8e75012e019c0fd84e7026207ec04b80670036005c011819f11ae237c8788821017602ac5a082598ac6549a055d4bd04b219cc0e885a102c60e9c3e2911b05ae02aa12cc25919c20adc64b42598e660ecc57940bba97a067c46b90f11a1e034405d41fb82624bea0cfd5610441060e1388066826340fc0334127a806019a05dcd0d02b231e204bd55504b2019e15580670036005c0118b15011714842c283bd0ec20bcc29d8b6c80cf022c09881270f4e019c2bf83ab105602ec04b81250585025e04581270262006c033882b01760f3c0c18b050a4215fc2c28441070a0d3c44d889d28da210445a81fb0d6e31943a384a710da11b406d8535012d060e00d8b228177006c591818300362c143938ab080cf0a2c09881270f4e022c00d806702ca0f3c0cf801b01760a16110835511ad019e174806701f20a142b28b5f0fb62e42142c2850fc208846028bde85d30ba42b28b5f17221c9c5c442e9850a1f845ef88b71795))))) (q (q (q (ReplayFast.packedGroup 6 0x480463a42d384ba0aa401185210532048473a8e81058e16b446a90ed0d5a2c72163c4af166d0aa6938825c8533042455b825d0242042414c856324e2008c11088d721e20564552429982122ae2090c01b0242099e08492fa84bb04249774161a92e235a084c01b05be00742ba85a302123a0488a8029134904260b284c505f21d3c1e981a507320f94084816128710426169810882c30e641e9816505a22324379830129120a6206ec0dd02c1096e22a84da8363072ca438c54833f096c8e440e38bbe176c3c04059914e3cca00ec2a90a42007401e800f01c601641e282c70e110166290811b077e1f1c29d8d3d0eae320442a89390aca158c00d81210b8e01641a68b8f01162e8a071c01d001e00f4154839901c6003481f82d100360484290839909f61c2473a825d03621d5c11082672b621b8c46b40e380360074007803d05520484290839909f6168c09b819f06620c444028341069a0d5c5ad8baf01c62f6a1abc563044222d446b87a30772022c08e8bb916c6389c12683951b3e0b241b0434d900a50ba1a0c30f06de547c0ce43118662158c11088d721e214841cc831101a605645dc8e89069a2d8a198cbd901162fe218bc7a90b3a4a5a188cbd701162fda124c65f04910b1e1df84fb0f8e046c29d8d3d0eae4d44a1e918a85530aa401142c18bde1bfa154c00f0ef90a36262801684cf2fd40698bf8842302744a541b18ac615945b0413da9822bea093c56302b212bc9bc40efab7a049a01ecaeb001e007407781b1038200f409e80230ac620dc1d7830e81df168c07741f1829e052492941b1838200f418b83991786158c0d88bc50b0a08449388bbf011639d45dd41b18732503a01ec1c1024207c4553828d007a149429081c102420a34133839900462bf415483d1036212c454642a98a4a1ab4428874f0aea0c44a2e8b7c807b099c2b185870b52571c1548ca7007a1f842e642a991ae23541cc83c505a212c48f48b8484cf161c6608cc317060f0c1338565106e235465f85ab095e101c659428d838204f4146852106810a362b195c70b0e158c2d488d521da2bf41e18b6d29061d5c08a8bfb15d9099e87686ad194a0f14608421196b215d410882210b522efc20386f48423161446a88d721da12c4188882901162eea0f8c5a303e2067201ec5630b0e571c2d4803d18b2328c87c88d683e307c42b181c1154e063c01185210442571c46b90f1207e328c0ac8e8918b107c60e0813d82422bea01ecb59170621c45bc401f82c6131200ed2fb001f007c575800f007a007c09e806702420e6457e8af915f6158c0f88ad5003a064c0118a8d0442022c46b84b115d907c60908afb0ac605641ca892d103e22d40c98a8d02de088407c802f805e008a09ec331001d035e28084c9027900f600f800f064e2baa007c01f001e2bba01ac1fd2315007e01e800f006a007c078958f16022a3c00d88bb161a173411088d7108a43c406b40ab88a6250200fc0350b4200f400780f115ae563c5808a8f0156063c00f8023161a11ec46b884521e2173a078c193160100d601e800f160200d407881930b9a1484587958f01a62c2a078c00f007a2c04a60803d001e2c0401a819301e214d40f882b115ad07c603384b317160b1c67340f1807a00d458185250a2216b446a8931161e2f9c58540dd8d72052c0a28fc8806b037400e8165006a019a06ec00f007a2c0406e95bd00cd037601e800f1602201403384b70b3e059406e865b07b61c5206ec03d001e2c04402819302ca20ec06e806716ca2ff46158c2901e202a20b0cf371eb6050479640dd81ba4cac043865904210376160933d0439035e46e9383123a21dc04e80f90e5a19cc1d2403d807a0cc401e85a3034a0e1c7858a5c807b00f400780dd01ae006c090c57b0935037600d80d7062e0aa206bc0d700360584aaa911501ba0484011808b03e2148400d83c10ac6567c35b911502ca3a04014859f1012505206ec0d702c255541a083c10a422cac594856301b907c673a8cee82c3035c59641219fee13fc2cd816081af064c09080230a42035c1e4830f2b1e07b61e080dd153904861f4801a81af064c55040a9898a008a047ca9d153e056454540358d42167c01a403d80ce003c01e83e901ae023c31d875503e2530463e408f8aca0fa40f680231ac2235c42290f102422d542c1859f08be056c0b28b570f460e5c46e93830f7602740188675129600a409e84c92616023c228882f015104865ab815916a9035e06b83c10aca04843aa81f100461484acf86bb298231ea090c3c10b0a1e942b2815b004607b4acf95b10b521af435f86bb0eb21d8446b90f102420e5c04f87b90b62169a090cc9106ae33f206bc3c10aca035ca0081212b3e1aec3fd8b288243167c0b287a7027a134428e826709661d3206bc3c10aca008c0f6959f01c61aec5a9403d82d600f42b2800f07d2035c011828d02420e5c2908d6111ae211487888dd284a1eea090c59f02ca324c3508035896e114c1ed803527be1f2c388403d8b3e0594090803c851b0f043d286e508be15940ad8023051a0e5c2908d612b3e56c404f88d70d7a1afc3ac83dc851b12dc229859f02ca0f6c9ef8ae70d4200d4201840081af167c0b5816504c200f401180d716ae0e4c2b285750a42358446b884521e256843dd809d286d03c629080e38782) (q (ReplayFast.packedGroup 6 0x34e06c80d700ce003c2e6850b00961a8c58e401f803e003c06b80d300cd007e0908521003d0486090839101b2027c2d18b290cfa2b6c2e683ad0345048606b80670242003c069d1e525f502ce1e6857d03ea034c19b80b3021a05e2090c12125f6035c0338b2b00460eac14a412181b21a8c58880d700ce003c0908b2b0a162ca456d83ab08c6186c8da86910d1e034c15d8ac48243036406b8067155a2cac594884f075612bc3118b2081b304a4090839d01b2158c06b806703262aec180800d16720f8c58f41298252048406c856301ae019c0b18b1f0152035c29095c705f904a606c80d700ce058c5aa80a90ac6035c033800f0442012c46b812915d1048606b8b2c81b3035c3958b2c80970f341d3816304aa15dc76480b704fe184c000804b10c60482069c90b0c964f3a02fc255079a15dc3638255079a15dc89382010bca1c2c1404055a65e2c42024c00f0da6058c0118017003b165c8dd80d901a5003e00e805f01ae019c024800f02ca0154546405f803a035c033819302721614024800f02ca2bbc263834f0882227445a828d004614846328491094e017c57d41398092035c57e40d38afa114c40987dd081e157405684d30581012606b8067003a0594054801d01ae019c09c81932b1e034c07784b70b3e01241e08585001e13ec430852104422a7cacf88d7100a0e4435b90f106b64f7c17287ca8273555406b8067003a059405480d700ce0074069855f1d4204e42b183e1165504e600e859f01a6035c0338165001e01242af8521069a4f7c750857d096e114c11088df1042110456d8b2b06020e3404f80290ce60644059848881a7035c0338049003a003c0b280d3032602a4ac788610a4207b2069c0d700ce01241e0801d001e0594069856510c24fc4373884312622f9c2628d1281a7034c54982b71539034e06b8067003a05940548a5d003a003c02480d700ce034c2b180d102720b4a069c5210442034c46f8275165104e606b85a30271012600e800f0092035c0d38066809300740c9804901ae019c75095708093012406b8067003a003c0b284c5165a2d5401181c18382099e15e8ae88093012406b8067003a003c0d3c1651542015643080a8809301240c9801c8093007400780552b1e012202ac0d700ce00740b28b57165a02a400e800f01ee227445a80d700ce3194253805e8093035c5508383165900760248aa7003a4bba01ec0d7157500760b180d700ce02a402480d71576007455494f1007a022c2908aab00aa2ae41ab828f1559015606b80670f0a00f2024d2ef009201540b180d7034e02a403341a781ae2bec1b78afc80ab058c02a8109009200f41c381a7265e1f1c393856316560a3c58e41a781ae0db45ab4055851a008a024c01b04ce00f601e804902122aa2024c0d729e200f455b8aa7157638b449a90f100aa2ac40248ab90ac60e4453484a7095e0b945574049807a035ca788ab7154e2aec716893b10420124a608aac807b042401e401f803e006a09ec407173100f600d81a715f204f4011803d098a101c0b18af1151a12bc2a7413d807a0ac42b18727027a2bba158c0d70fc22bf20d3c587034e0ac45858e2d0d7624e48f588b50236008c203830316050ac600d85a305620fec05442b1834e0ac4163836f8ac61f82163c0e116a50ac6070872729822ca2070c6bb01c1069e06b8b55034e2d5c1b685cd05622ba20bbd1a51559035e06b81768533006c2908c65058e11b414c41c18ac6160c1c2801b069e14841108ec9016e124446b80f906b2220487882ef0f7606e4a8440d783823c2c06b801b28ee095c52e42998a6a102a12bc29907ae36ac3a0806f127d070606b92fa82ef555406bd20101ae141400d40d784ae003c2d0816503821ea43f7818f03264b240bb802306de1d5c2c1852110c22a441dc811d087a035c4454257803a095c01e818f070e008a12bd50b2806063c01182570ac60e541d28aa505622a9a1d2c5630f8e08842408ad4872b2adc3e38af881db1d5c07642578fde095a07ec3b901f90e1e5548b0d06db158c3e3430da3ca0672180c4c107f214d42cc8065015a470c22b94a6853f05942ba80a1081e1334295848d12ba0c3206bc8c301ad095e0c7802315722bec1df811b1902214c2ce91a9111205dc58e8757087905760ae830081871b44a5e829f067e19442d091bf01861b0c50486330946457c123890504ae0db41c3436f95da0dbc54643878f3a1e7c30b86c085eb0e340dd835105e90dbe2b2852106dd095e38987170d86095a1b7c11d03f50d5e1a783b309210d3625b83da85e71624179405f8b3e017a0c8c59f0321094628e82508657177c19542998aea0a6200ec2df00390d061d38f0286630ea436b405f88c6017a0c8c165101100de01b8190810b2c3458580851605049e55b812715710c5e07c925282c3161c0b085a8862302b44a5417986ca05e2180c2cb28663a42169cb2b163a0aa66ca884b0e450a660b384d1062d05668788159163a233458d4159971e056458d4121929e24f415341098212168c0d1812105be011c00e42678b4622c2090c12104cd0976290801f803e008a090c12105be155c00e41218036168c08481a30532097409082a9004614841698b530ac6571c73a8b1a85a7097415480230a420a6416f801d05a6158c3f082212b8e235c87881591cea) (ReplayFast.packedGroup 6 0x2a72128c24316aa0f0c2c6817103862d4c0cc8a9d24a603e43a790f2842309445aa817103862d4c1088e75153909460e78170848705c43fa83cb10dd08860cb817084271e643048268842305c4067802313a62144876820fa39a174c572403585a20f3c0b283a101f6472c8e2873f0d1e00d477a403182b619ec01841f18a6e12fc4db41cb83e214cc8094093812604f40e18ae68127024c54581cb032a04f20e5caa515ca008c99783d914ba072c4ea8ad881272b941ec8093041e2a9452e89d50395083e1c585af041e2ebc08d947923d621443758b96841f0e2c10740938716024c0118ad9041f365442f893a81272b9404983d9004616249d0875714ba0bdc0e5c2bf1579024e1688935108a43c42589383123a0d9c15b80f90e5a0afc1828ad5157a072c6cc80931415081eaac837c801f1fec00741d588a612d42c881d50949052e1038fc7200e052c79a4207840e3f6c09f8f56840f05140a08f2a83f7055c1a8812880b307ec02c8151029e3c820fdcf2f200605347e041ed8cfe2ec433e8bf080eb1e0c5f7402b80ea312c1bd8369005619cc6bb407380e607aea60801680e707aca0181eb032605640d381570af20d1408c839105960eec093948316e6214442980231102222418e81e100e603e4a0f872d05e206e4103820f025101ce165811907760d14a41885311120c744288881285a0bbc039821303724e9c09441eb834e055c0e481270d46008401141c98fde003a0d8c1a702ae1a8c09341ad82e2005c33d8160830f06c412f8024830b19ec1f94031872e26ec1f98869124a00c487681ad030a0fc40c341c78bee1bbc37886f921a90226005850f1131003e00780888383003c4b741a7801e2c620bcc00f15ed05c60078b4c82cf003c5934161801e2cf20acc00f1569055e0078b08827b003c5714139801e2a6a094c00f1599049e0078b50823f023ca0f40cf87861634287893510a236940c287570509024e067895880bf017ca7a8093023e17241d3812680bf017c1e683a704aa058c2bb94f503ea1d144a7405f8b92017c093c39b0243036c0cd40938da653d202fc5c90126095409095890ce61a6c015805e824353d42e481f504aa024c2f894ef23fe536c4bc81c7259a181c121411f84aa543c88d41098c0e4b32078c7ab0f5a085a077d39106962c4206cc7ed023d034e3f680d301ad00762b8801c81af0f5486c40d38c9a4f2205ac82704da09bc7c840af91fe45da050c49f0a0d027e11e8660811f02843ca408b8392094404582c3083a4262045c4292b1502160078b2715c60abc57b4067801e2cca024c3a723f21a4c13f403d8ed206da00fc5910ab900763fc81ea802f2d3c007c109001e035c00b806723ca007a00dc8a9015d005e00d808b0b0a012400e87af002e035c5858067007a2b5c33e8085042221a2045c01701b100f62e68521024d007600b80ef1619006e00e8a8f002f022c00b80ef007a006c04785850a421734011856527e2211442688d7125e16ac43b84a70ce6156c146408f8a42149439480228117005c00e85210a4a008c2038a94807b005c077801b007a022c06b85210a4a008c0b88b388117035c3748521080e008a01ec01d01ae1484292813d0045005e00b858501a6005c2c280ef003a03c42b183910b52235c87887b90e5a00f4011801b099a15d4295941f2bb601340898167098900f6077808b002e03c42b183910b0a16a446b88d51262027c0078049003a035c6ca80670fc22d6c01e825923ca056201ec16509f619cc00783c704aa0e6c45482cf0701005e077808b003a04842b2808f10c2008c00b84cd0a5615d413b88d70b52161c14f803c811f159400780d719fe07ecae3811505f22fe2045c08f0aca022c077808f0aca003c05a88610046005c266852b0aea4fe413b94a50079049e00785cd07360b846b0408b8b0a022a05ac38f0aca035c43080ff00460584a948bf8811f0124093839101de048404f80b50ac616142d488d721e2007400780d70b46023c1868066816b19cc00e800f0b4602d400d412781de03c2090c01d01ae2a8205ac8a9016903c600e8a9e81df530402440b5833a02be0b283cd04aa0e6c89b8381016a02bc16b8835118e0092069c5650117203c2d44049803a555200fd2ef003b035c033800f003e4794077801d0212012456b85cd01a6022a024c01d02122c2c15e804881df007408480d981ae2c3a069c0d1003d022e0458afe8093007c00e810901e1007e00f8563003a042406b806702c62c3c55487e10151007e2d1952d003a042458094c11619007600780d700ce034c8f280d700ce058c262801f003a0d3c00780230b06148402483b708821a8c248889b113a210445a80d9163a0f3455c8b53003a0d3c14c40d981ae019c007841301a71f5c00e404981ae01245aa801d01ae07045ab4049803e00f406b80670826003a00fc7db003b003c06b806701a60074077804901b2007c351841681df007c14780d28093012406c8563001e034c06b80670fc2007601181630da60072024c0d9003e0e7406980ef00921a8c0068b1c81a7035c033825d003e036406b8067001e034c1c8809f0ce60a6c0c985630ce61ebc2c280d700ce058c26280ab00461f845528127155d034e00f8193003e53045a98ab901a62b9c06c80d700ce058c00784c500461a8c58e93cb02ad))) (q (ReplayFast.packedGroup 6 0x268a00dc71b0cca1d7c2d3400f834a00bc0ce8139284211fc0938095041e003c00b80b5126a38b40bc804702ae03fc1f98673003606b205ac845239a528c0ab400f833a00bc23f8125001d00be01780b5002e54c40d240b5805e02d404a813d033a04e406d817901ca5084093820f21f638b206dc02f016a025409e819d01b6063435b82a503ea0aec094418d833a04f405a8095005e036c09c81a52842049c10788cd124a24c43e7875703070aecaa18128805f02d40ce802f030600840e481b10045060e05a80e5027904ae1d783b1077a059c0c1812681cb0254061c2bd02cd00be0d380b5012a04f40ce802f024e0f5c15e818302cd00be05a8095027a067409c802f002e06941e487fb10dd00be33e88cd0b8a0fcc492816101f224c46ca802e816b069409e80c3024e06740b2813902b60f2440280b50eae03941938157025652e432d94dd123e05e43cb879d06ca0dac00b83c106864f5c19c816103fa063412d89628257055c402813d025207ec0959531002d04ae2b581bb01fe528ca8388470592220c19c82f5022a1cb4095821881cb02d40ce813d0186049c0d38761026102d6402819d027a030c093820f027203940bc855702ae02d40f581a7077a0b2c1a28263042102d62ab815701fe04f40ad94b92a6204a40fd80170376075c2b595071f9640bc1af835912521dcc3b48273016a17bc0b040e5900a06741e4813d0186049c3d281390726056c12683c10442196c48f886f002e055c1a1856b29460584421884d05c624bc0d384b701c90886110813c818706746a881a50fd605e40618221855a04a2109c00f002d084649a8887063d083e2c4813083ff005c0f581ff0129081e17784f702a504c60108022817702ec0988cf483b303c478941d7841a09840ec933d268a1ad40eb820704de3e0200fc56f08a6007a103d07f044e08cc81680411ead07a60f489be83e3189c95a41e980ba013487941d38ada499a0dcd0130f7a3fca0d0c3a72a3100860b98021032604e40d0815701fe1fcc0d382cb068a0a7c0c78127077a058400b856b02b60e443d1938307e652542e288430ce606e409e888d07364532010c02105b5071615b80948343059426281d3034205941e48193038a22bc0bc8129056a0c3c04a41c582720e640e2941d03d20274a7785f103e219cc43480170f4e0cc43e08e0b24cd07c60e2828112121b748fc41e986361b3c00b41d382c206840c98139027a36d4426892f07924eac48f8016834349c40d24031872e03640184005856e0012018c58d0f4a00c20b8c13717a20162097d0010ef63d42048c7ed012103662c69100817704c408c8bec8147185417640978b1618c204ac171013e2d4c9c980d916aa05c404a8ab7013e2d4c05d819716520edc04b80a3004616243fc87470daa52fc1b2812f03421f543ab8798834305c404a8ab7032e2ca457286b703420abc57c41a182e2025455b809f16a6025c0cb87f9297e0d9c04a8ab7079e4ebc2a4412f82e2025455b809f16a606543fc8ae5126a211433882b9055e2cfc5678af90f861a4419585ec82070edc69840a382e2025455b809f16a615c43d381651a8a04bc1034097812a2adc04f8b530f4e0594051835d163605c404a8ab7013e2d4c0cb8b290692028c06c8b550b2a04743b081c3032a07c45858a9d166a148c04b40a396362b940b88095156e065c5948b3f032a2a7404f8b5302e21fe406c8b55077a1e9404f8b532802028c58540d982e2027c5a98571012a2adc2ca82710fce11140818a5c817714cc0b84097812e14e405d409f812a2adc0b880d90342226404f82631615027e0d0889921e21ebc0b8809f0c3a2cfc10787511539027e0d08899012a2adc0b883a1013e2c6c0ca84b11539027e04a8ab702e2027c06cc1951539027e04f8b29076208440d0889921e2211444b893102e2025455b805311ba19cc04e828303a615b40f480231b2a03645aa42118742068444c90f1108a027c594820f153a4e0c48e84b101f21cb458d8645068e2b3a107c095156e06540b841a1813e2ca40b881a116aa073c12041a1813e2ca41c583b707be0dd404f8b2907160edc1ef8095156e05c4399835316162b3c0ca8895153a008c2c481a10eae1f4449a8931041d068616883cf23160bdc0fe8a5d006a4714078409f812a088455b4095813e084401180950e4e2ca204ac2110046162c04f817103422d5418c8757012a073c58d41a18422008c0d08b53013e0f0c10986ed1539084e0cc8170842305c41088b2904ba084c58d81190776084459481a116a6027c0b8856b01fe267c92987570b1a0c645aa421384222ca40b8880704222ca40b881a116a6027c296877503321e6423e8a9c842305c42c7809f076a084458d8733112e13342938dc1039e2d52108c09f03422d4c1a7811905960e443d181710bfa49845aa889705260a5c57c41a1a98205ec3548170813f2c2c1088b1b048605c404f8b550fda14b47fb885b0eda084c3ce409f82e2070c5a9809f03422ca2121c17103862d4c04f8b290716008c2c582110c622c6a04fc25104862d541e1858d02e2201c12c809f04bb066454e409f82e2070c5a9925301f21d3c299830509ea1e643cf80590c321124316809e84b3046408d8b1b11d2008a128c11502f6090c5aa83c30b1a05c40e18b5304a204dc0cc8709062e) (q (ReplayFast.packedGroup 6 0x340128591064a135c0be8d8c814700340008619009e151c65780af0076028c21680a98ada164417440a3885a026638881c7012901ce8029079028e3d5201dc001009e32bc04f80730002013c65780af085e186431e803b00b200040278caf013e028c6578071004a381c04c84cd24b1027e2b6800c80b3016404f407389be128202cc07300b1028e07984a0814316dc050403d808600f204fc05910ce050c0a38f248097012c0a8957a811740340458143029a3cc2045cfeb1f86051c79340858116113c03340838956019a03bc4d1139d01ce0a08149028a3ca2025cf6702923cc201ed11101461012017c065091e074c20a402d8e7a00f200bc07700cd003e38d8036801b003c0068e75005a005c011402d80421dfc0174017834e0034095802f005a005c007804b0eae01cc0b3838b069221ec0ac83df14123b5444c87eb21e2025445181611d1204f415786e102f101ce2e3802e8097003c017800d074653fc007800d034e0474095802d002e059c1c5834907be225c44283210592510a017c127005e003c00681a703260564938932f004500be093802d002e059c1c5802f034e18c40ac804b112e24c46ca8130809700b400b81670cf2069a016c7af03fe00b4061813d02ce0034007810b057e04a2017c58d005d00b6007880d001b00340d1804b001e00b4010802301a206c2016c00f00960e9c006816702ae06d42d0801700e605e407b889711322214878802d1d920584a74809527a61fac1cf8023141203b40d3402d801a059c0ab800f00960e9c1eb85a100e605e407b889b108222648788881112e06d400b87a901060584a74809527a60e7c19f80230bbe00b2041c257001d00b607c8885001a059c1d987a3001e0e9c1308157069e0e140b181c1034e438c16587df023a0e040f182ef0e620c740a9824b040e079c01682e302be2162039cfa5009700340b38157069e0e140398127076e0f7c44c90f10106008c2c481030eae21ec0ac81b1009604f4042809f02c24eac00b819d012a06240c1409f801e04f4006816701660ae40944085801a059c0ab834f070a020c011887b02b20be40254083801a05ca039c00d034601cc04a813d001a030a039cd5100970034042402f841e0562006c00f073a00bca608017001a02540ab80d5024e064c0ac839100e605e4a55892529d205849e5812900960aec09e4073801e058c35d80d923d6058408d80a880cf01cc5908067032e530404180c51605020e041809f152a528c0338e1b0ad2118468e40c580ce201c04f8a950106031407c938328022cda062c0670ada201c3a787090a66507c3cf830502e208f4043408380ce210c8768083018a0322041c0e5108643b4011818f01062c4c9438b388107019c40388f10eea063c0338083108643b41458cdc8107210c87680670106039401180c59d22274c06240e580ce03260cb8aae818b2c4c0e78b388107019c40380e51626019c064809f152a0e3c426892f108e220c0c781250bce1cb404180c5032e2fa45f28e8517d5031603388471106027c54a85e70e5a020c9d8838f068a0b2c421888521da207c0ad811907764a1c14b831d06c2060465a81e1049603141e382a0824b124c03340e580ce032429687750f3a1e6430483c501ca08ac29687750f3a1e64304954101e24c341b4856d0a3e152a072c52d0eea1e6419b83770ada023a064c22d00cd027e033807303322c82039c09f2256019c299806700e62cd49e989a8813f019c04f807380e62ce204fc81b024901ce064807300ce2b740728aaf035a2cbc03c809f152903960398add0192019c0f58a950b8a2cbc28982af15e1027e0338aaf0f9a0394581809f09f605ea064c0c9166d03961c2808900cd01ce0648067166e0e2c03982e7152a07f4044c3b70e66225c498834f0b1a1c9c6d280e50a7901ce58181c9012a019c1ec8073027207ac44a8a9501922cdc0338089162501ce5818067004616240eb8aaf00e605940648b370052258400d8b13220a00d457882b3158d075e3e6809f00cd072615f8ac703ae07ec54a81c900ce44ac2898aae8393080c1088843112e249415e91db166e2b7446e9383123a027417581c88423029c033420380ce0af44e28adc83f707ec0eb41fd832a2aba0fdc02900ce164425a879121fd075e06481d683d7065403341d78dca0edc59b8b2f07163a14497912b222e208402f83df06922c4a0e4c31b16050326064806680370d241db838b058a014c2a18103003651b20bdc0670ae60e8c0b180290046163c0878527099a2512072c1150eae0df401140c9a726067488b409f82f62ce41e180231902046c42a893903ae0d241a98b13039203948f58da50d6e1d5c04f8ac71006196c06485bd0f39075e1e18c8121da225c4e581c9966e070c58141bb8a6613d20d6d3ab055e0c1c4928b1329562bc20d2c76b156103be0778ac4833b1ebc37281ff0fee15c43c5418d88d2119c7ef41398a5a23ba092c641066a2bc2072caaf004600a43728727222e44ac2778b0281b719a43ee40b58e021012039c1951529011e0368637114a56e4101402f80e6003e0d280b5001e00bc0ce813901b6055ca858127012a069c098804702f21aeca3089352982473400b40db805e067405a800f034e04e416f82132946210c4428021004614bca858126816b00bc0ce81a50792) (ReplayFast.packedGroup 6 0x33e12a938b223502ee112822f03dd02e699981dd010902be8c68011254501ee25980c10a6a01ec09c40838106025204bd0b721260394856405380a6025c76280c51aa9025e06880bd1ab9014e0ac8d588073014c5a180391562025c2c580210045025e00680971646014c5a1822316820c643fa8113152e00e455881cf00420c2458a80bb20120eec0e5405380a62c1404c8b41015e2c5404b8b23001a00e45588113152e4cbc0678022815f014c58280971646044c54b803901722ac204bc053160a025c04c8b40812f00e455880af0b1a025c54b896501ae006c58a40d7815e025c54b80391562014c58280d7239a0dfc0aa8af281af025c54b8039156202bc56f95532956174a057c00d1686073c5a18b15012e2a5c0c1809500a62c1401c8ab1001a02640108b4100460af42c5812315be0adc0578af301f2468c069409780722ac400680d71686073c04b8b1481af014c5828099168200e4558838b0bfa39d458a405380a62d04a6080531682067404a803915622c8c1c2810301ae2d0c2c682b70a7a05d457940d780722ac459180531682040c00681cf00422c5401181872a762bcc3ab80d680a700e4558800d00a62d0c0e78021162a008c2c586d9152e05fc0cc8b2280a70e4401c8ab1001a014c0448b2280a700e4558800d00a6008c0cc80cf152d014e01c8ab10b1a0f0c006811b08de066454b403980722c54029817d1685014e006819700a62c8c0ce87f92a72025415e8ade82072c8c1a7818080a700340cb8b2300722c540ca8a9716820b9c582805306a62b241298adf057a0254a5c955280a72d042b582e7076e0e244b2800d00a60c542a185fb01f21cb487980230b12121c08186650c4a08d201cc00d032a2a5c0cb8b2312ca00e45a18179168219e400d88990b12143c011417982f2060604c8b0482f300340cb8b2300722d0c0bc8b41001a1a8c13d802282f300e45a1800d05ce05e201cc3d7001a05fc0c48adf00722d0400588990a1e05ec0c0802283133c2c15e809482ff003454b817f032a2ac20bfca97012f05fc5a0838b0042025c011417f801a05fc1ea8af3030f00341578adf0ffa07120c1d4031e1619520c0c17d162a0ec41a4811d0ad61ebc4b282c50c1a002c38c805327fe2c14558889711321cb433985fb013a0f5c5048885108a1d5c190832327060b3407c8181012a074433a8e690b0207945644181886200320bec1cf001905ee3f6800c82f3065454b417582322c543938023001a18840448b42814b2d0454f80a515cd05a603081688137026c02f40efa72203ba0b9c195001905c623884ea82d315b404088e70a4e06fa0b3cf8b1f4205247cb4161a0d241c40338f5082bf30f48e8415d805a03647be85bf1ee1056676080c31db9035e3f380d681d703ac84d80c5214103ae0758067218d055e06c80d12135054e21784e5016a10520a2d0ab2b56403a09ed0cb018642c209dc13b213e42c406c8f72827704ec84b80d11ec904ee01680671ed904e62cc83108137172404d81f51216537c482864f0d2904ce130838d027504c63cf941f00d60172097c4830e0e0212095c7ed01ad04a60648022824f019493e41258b1e4602017c043080a176c0174117845a0032089c199001904460cb800c821f3d547a880bd01aa3d4c2728f4e821300b47a940f7808602d206fc56d01bd03b6851802d2191019e210806681d7108c03340e5883e019a06cc41d00cd035620d806681a3109c03340c98a46019a062c42b00cd030e2148066817b109403340b387760572057c3b524a502a602d81f081471bec084409b8bd20caa04cc1c300190136026840509be1ec203ac0f10e4901be7f7818d1f0901ae30581ae809f30f4358404b829e304a010c02110ba0dc442d87a9093a074a016c41900cd0086010877e8033012c0974013805a01bc07585370972113c026802500d613b43cd801300321ac40ca804e80d700b434380eb0a6e043c088919100d6066c2e085b502ca113c31c806f07fa009422d80f109d500b60758537007e01840128169005a044c3a79191009e16540c58075022e01747fb877107fa03c410b845d09d501d6030865d232203ac01f802502d20ccc075921f039a0bec0c3868e809f03ac0998775242d00b6075802d032a4d22016c02d0eea06546f3402d832a14dc3cd857300c203ac01f802502d2485c2c784cd005a1d2c20680f1042e11742ae403b83da01d2001c0a309f200ec000804f195e02bc216863d00e2151c30c800d0b22000c04c84a50aa619a410b82d908b6009404d9207065e0ffc11481de81370b6430c804f036e1d0c27681df24920cb41144003801a013c0008caf015e028c04d80a90006111c9d44003801a1644027856d000232bc057842f085a170c00186fd0bad02a604d804f000232bc05786670155026e00685910c32013c2b68001195e02bc05184f90076000c31e8071015219bc33693f323321344012809b10ea000413c832902ea02fa054c217099e4aca051c03b0002013c65780af085a186405180a90019028e0008619009e32bc057842d0076028c059842f0a8e00342c880c304fa02f2061c03b28d600342c88619009e15b40008caf0076028c31e8071004a13442ae8669042e030c1b1939504160b540ef819b020e0d02061d151054e37141b382d4816732bc0388483033e)))) (q (q (ReplayFast.packedGroup 6 0x10a02dc0c3018a42ac03b90ce80870604765805c8083030c31f80eb03024242006c0650086003200ac087041a10cc032808124f2010400a91e70476035c0318fa91faa3f7c7c28009011a0a4402d80cb2669018e04180631f0600b40c18f8680c71b9401c846708ca3f947e98fcd1f4e1bec02d826b0c923f9a00acfd11fda3eac7f180151f11017626c801e80a704a428e8160802b18141358014807b040c04f80b48067432c84f80d52161009e84d815d21550036480800c801f003c3df80270066019420a80e30e1900ce00787bf00de018c03a807702aa014c04284dd01c64a9a013c00f00de01d403b8155004e014c047402780ea05540df400f80de01dc0aa800f0bb61844042806500ba105200ac4650065003e071806f00c601dc0aa800f010a4d2c88881a92b2a00540089171094a020c703808a801f020c03b806500ea00a4007833d07ce49e402080b90bba009caac836922fa504a013c6ab259a215a007c06f00ee055403280a30d561abc1d4803d010e02041068097004e010401f800e814701942f186690cce105472c92bf010e4a3421980270082083404b800f8012028c857800f1fd5028e30080e5212a003c7ef406f80c601dc30387070f1a02e435580a30cd201bc02e835480df181c88881a900224632025c04b00dd058604f81be81db02dc3ce406d80da0bfa04bc09701da02f406a909c821305840d780d9021106be7a780d120d506b6378809482a718240668798801b054c006416982d200320aec15d001903de07b800c805f00bc00641ab8376003206fc0df001904c6098800c824b049400640a18142003201ec03d00190226044800c8027004c00641a983d200320d3c1d30019007e00f800c83471c1400641a1a72600320cfc27b00190246048800c833b07540064199936e003203cc0790019065e19a800c832b1d4400641938a2600320c7c9b500190636261800c8317152c006418989e200320acc61f00190546144800c80af015c00640a7814e003202ec05d001904b6879800c82573634006410d9a820032083c5310019040e2c8800c81c7200c00640dd897e0032069c4bd0019033e25a800c81731fe400640b7900e003205ac5c3001901de2e0800c80eb16ec006406d8b720032034c5b70019018e2da800c80ab15cc00640498ade0032012c0d1218d007602a8b2c800300340b18255074e01dc000801d004a570c3498063079a15dc10082d703b20e042aa9249114a01a402488a880d3003429b802880c718f410440498c0e183c3cd401d801a0124089807700c601b40ca8533016a0072024c00d00ee018c0368113074e0654ae180dd0169009603b8071020e1a4c00ec001074e04340674001800217540064001801a01dc0fc81f50ae6058c0128001003a01243c080e30bd2164403a4049801a0e9c2b981630f52164ca8287c4803b00340ca807703ea000409b802503f200740fb8113074e012405b869300d206cc069926f261d02d6937805880d30034334833501c61aaa024c00d0ab2154c03b81f9003a0e9c12a917d2236184c11c82370cd21aac0ba847502060212000c00d004a01dc0fc801d074e09543b380010bea012488d86130d2a4872024c00d00ee00940fc801d000217d43b383a7016e062c00685530a5a163c2b98163254d00060fb83a7000245f41bc851900d10096006807703f200740fb81f50e6a0e9c0ca857302c602d42c7852d0172009411d82370f361b34024860f09aa03c441940b9801a163c2b981631d92087c8ad84cd0a9a1572012c00d016a14b42c7807703ee1cd412a857302c602e41f7802509aa146c8bd837322ad036e25c800c817300342968077017244d4001824881730034296858f0ae601dc0fc801d03ee1cd41d38255025a00a40428de30cae1b3402480db0d5502d60068533001a02d403b81f5025607e40fb81510172056432f918c82b300342e092e082a3003405a812b00ee07e400e81f5074e15cc0b1823b046e1e6c970917d0d9a183c05b86ab01e219a42da855c817300340ca81f5026e07e40fb83a704aa058c0d580f1003e016405c8085226a463205cc12d09da1c7a05ac07703ea07dc39a83a704aa058c2a9855529760e0414e84d10c5101de006817500ee02e40748189016a1e3487940b5801a03a42b985c103423b240428407016902e60068159032a4ddc0ba8077031e02e4091d3110eca05440d440b9801a01dc0ba81890b1e146c3c38247100605fc0898255032a49bc2e0818d0172048a0c7c4cd0311063600681751a820034089819524de170400681890b1e15cc0b1916b1ad2101c0264189801a06540ac81370226008c0ba8077074e058c02c8189031a063c99789d3078643b444b8b110e662bfa0c7c18d161e1c9c596418d95562aec55682a915510626006812b276e1f120a6c5f3029a4dac79b414d829a051c7e441558b7e003206ec5bf01b901de006825503121cd42b981630e3a05541b9807704360a920c5c1b30f2501de00685910ae61cd412a815506e60fbc0b1849d00ee15720c4c00d074e15cc032944a830f1be404a41838a4e00320c0c5bd001905fe9ee800c82f32b1455187271581020e041803882eb14cc0064159879a09540aac3f5054504e63038918824700341d3857302c60a1c2da92a6820700342b9816308e616ca06bd16b0019) (q (ReplayFast.packedGroup 6 0x2ab402d8aef00a200ac014805300462cb404a8003014e01e4562892515264b744ea816315b6007c099867d0992032408d87b723d634f439686b70eae009c019405b822e014c011800d00a22cb4070809480b300340c981731526045c0298023001a0144596809515de016495e4057801a02e4595805702e6013c5494057801a000c562807b0335014e203800d00520132028c17d008700340218b2d02ea05ec086404f820e0142026c83904c9010e0068839008600a41ae800d008600a458887cd003a2ab40b2801f0992032417940438206003458880cf009a2ab40b984071526008c6ca8935032a010c595404d8f9a101c00e8022808b05cc55c40418206112a016c15b0059009e0678026807f0374060403d82ea1e7a01dc09f27f900ce0ba879a805f05d43cc402d820203f2015c02b07860ed4596402b955a0edc55d4017809a00e2006c0b70022040c05b81a301b605d40868111013e003408980752452133409880df0e9e53e2006c10302ea02dc01587750f3203b400680450cb6550404f94c103462574266848f021a125c2ee88ea801b05d405b802b0eea03b40a9800d002e01ba015c0b702ea043408180b7005a00ac06981a2805b02dc0898045017d00ae05b8045022200b40ba80b70226530401185dd005e059c015803a805f06940158022805b00b40ba80b7002e057c074402d816e044c478804e8057046c0044025826e008c09a8008801b038c02e808701a6003200bc0b7031100560cb8a5c801b05d40064011831200540c080110012005c0dc4011802200fc38e8014802f0524020401580220054032928c802b004400b8025001200b40dc863f005201948f392790056035c050801500720504155401780220194946878f004a00240088065251a00b40198069005200bc06a8ebd002e1c540c3402f804a00240088065251a00b4019806900523bf400b90db0e2a06b2016c1431fd200b47f84025886600460ba8122801b04ec0068011004a42ec0688f76804b031405e8f6c802304ec006813d1ee500360c5810d015d00260069011019e003480880db001a40440088009202a00348088e291c560394062900b005e3cda004c00d202200942268103001200340c09010804b00348088181001a404406d8f371c5238ac80980672016018c057400d801a015c0298025201638a471584371e6e034401e405780a60094805901501864a4479b4053820e0432012c025005a00f60ba9012804b009421d803c804b129c0c48024807b404c0c4802c801b0034253803c801b129c0c4800d1e6e030c06c90152016062c057400d8312129c006900b004a4b3c80e8065010e49e411d8f8d20120cec7fe846506262c52008c1812025002680980090e3a00fc7e4814f201100267148e2b20263cdc03380c520164054008814c8007083408180090006015c6f74003800608340048f4900ca4b52004c0cf0092083491781270012016c06781550109002610680530012016c001862f0e0e06f421f80ba80070834024800300e237bc0ba815880e3083400180cf009200249178139040a007c0ba8607265a44fc41d83cd00e2033c0818049016a04bc3c38043016e01cc056819b024204ac0f9866302da1d02039c0f301ea0ce2001c20d000601c4067804904624b5493e922e8007000c029405782ea063200dc9530b120edc3d782b715d605cc54782bd00362b5c57f809b15820d4c2a08057007101ae0ba818e80b3065449a40538012204406b403180722b445448aa300622b4a020c07f00a60164020801902120344035810e808301fc029805901920104039806b0102051c0338ffe8103027c6a68d4f232e008a020c0c501ca35346a780411e9d01fe02980cf00b2006408480d109be35346a7801e80eb044409b406f8c5e1982036c18302c1017607184bb0206068a02dc1750219013616e8a92808705d40cc403782e62a3a013c45302060d52012d01101aa405200bc0650fe245c2008c17100d5001e008800700ee3df2003c00700ee0042003c0070022019c0c090ce8023001c00881551efa001c00880d902aa430a008c3ed02ba009c0338f6a8013012406792f2800f001c0048011006e005c0248103019e114c97a8043004a182c317804d24ce369c0a54043819e017497a40178012005c01bcef31d5e182c48c40178012005c02d806d000e010c8bb8499092e37240578215008200da036c00700c7123c0d3405b802e01dc85340178022005c848815702aa429a00bc103002200240038017034e001c057809f2166157406884d9218d005e8bb80110012127c24e80171b9202bc859821501a2431c27184e5006f411c7dd90d520ba435c7fa80a921ee031a00bc545002200240c18007002e009601290b2802f01ac08f40118012001c7b18f750c16005c202806b013e004408f918c802f358c0038453003e136409281291ee1002600380091ec6358c00b8f71017a3dac01b8f790087040c2479198806f005c7b880bd1ed6358c003803700fe01b40944037802e3dc405e8f6b0e36033c00b8f71017a3dac6b1863f000e45dc7a0809f0a3e085401b8f2b0083040c24784ea802f05547be40098186010400b805b03063724021917709ca027c27184d903023fbc09f80c3018a001c7659059001242fc0a284a1018e18d47db8859217a227c7014043800e) (ReplayFast.packedGroup 5 0x260028175001a2cb40be802102f62c4401180090026002c02a8173026e09140a880c920060d14077810b1601004e0ed800880170034002819715de2cac5498021004605ec0be800b16021d3c00983d7141205ec04880cd0079004e006819a8017045c0028b1107720e5c3d18003007215a404a800b155a09140bb858b0166494c4288853049e43c4444802d2869002e0588a088013045c0068014800b045c04a83d9000a02e40d08009057a29748a58ae88013045c001800502fe00240d08039012a0edc40b802e8013045c00281a10132025415e8ad6800b0f640048655003e00140048117012a000c01c88a3125e208449290ed07160f6493082b70016004c0be802b0e660af400d8ad68027045c04a80030072228c49788210716498455588c115fd002e73a9271155651e40114009822e02540018039000a228c49788210cf6009400482bd001621a41f982bf056e027407c874f0356004c56c8abd15aa55d4ad685d0802703ec0094025804a00dc08b8095000600e400288a3125e208415e800b057e0adc56b8aff1582017c5754025822e02540018039000a228c496881f294600260b9801e800b002458e817d16ae001454f8e75161a01141c28088800b045c0048b1d02fa2d5c1db8003007202540b58817057a2c34573874f05a203ec70b8ab900620d4c0024009800600e418583b1069200943f28a9f0ad222cc40b800b014a2c3444b88990e9e43b4498884502de03e4096864500462b446ca811d1d222d5c55c817b14120024073804725760872012c17315720464185802516ae0d242c6932f0a7a008c1c2927116190096010817b02e60092017c2bd1515007e08b8095000600e454f88a3125e20843f282bf057a498415b8a8915162a4402f8a8c80372a3c0008aea80272b0c0828aec8007012400180cf00d5000e001801f07b220e4014801308a6069c09440138036000e0558175021a02e400f83d9107200bc0b980030812004c2aa803b01e1004e08b8103007e01f432f80ab019e114c0248191033a25ac020874b002639f2001c0031512013c568402f880e008c001801f07b2066c03d8e8102f1006e00f83d90052013408b8103004605d408680b908a6000c00f83d90092025441c8951099200cc1db82f3005e05cc0c98043056e2a3457d8abf15da0b14129801a8087045c11f801e805f045c081801f07b200a4067809503361e4415e8117003e024c0174033822e040c00f83d90052033c04a803303361e441334033822e007c04a8193056e2bf2017c01f076e2a9456b80a709f9007e0ba801f0219009e3968757005d007e08b8043001a02e4595805700b2))) (q (ReplayFast.packedGroup 3 0x1c011800b00121f340028039012a2ab4015819b003a320408d80b910a221ac8788aef0ef21f240004007880e045c0018039012a0034002800b01722cac33d801300ee0554041800f000e41cc23c806101ee49e40254013822e000c005807702aa101c041806d003100464dd80b91655002e08b800300720034002800b1656159c04a867b0012004408a8013152605cc556948310a2215487889390f6a009c6d24013822e05d404f8151001a00a4008800300720254002800b165619ec0b5818510d2066c07c80ff002e03a45808169006a021a005c09f02ea0034002800302fe067c0d08023002e02fc7d181510191) (q (ReplayFast.packedGroup 1 0x24d495e8d9515de2c4405c8b2b0cf6061443480ff002e1f24580400f822e000c01c800d000a00040b98a930016025487880108003045c00688390006) (ReplayFast.packedGroup 0 0x8b80070046002c0068009000a000c01c8095107200040b98a93001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38715 : (runProg 6 (evenMask 217) (s38715,get4 s38715 0) p38715).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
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
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h64 h72 h76 h80 h92 h99 h103 h106 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s38715 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3306,(R Z7345 u92 92),(R u1 Z3 1)⟩,⟨Z980,Z4370,Z980,Z980⟩,⟨(R u106 Z1755 106),Z5317,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2530 49),Z6240,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3564,(R (R Z7722 u64 64) u92 92),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1143 u88 88),Z4719,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1967,Z5469,Z1967,Z1967⟩,⟨Z2751,(R Z6494 u92 92),Z2751,Z2751⟩⟩,⟨⟨Z476,Z3818,Z476,Z476⟩,⟨(R Z1355 u92 92),(R (R Z4827 u8 8) u72 72),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2212,Z5708,Z2212,Z2212⟩,⟨Z2871,Z6673,Z2871,Z2871⟩⟩,⟨⟨(R Z745 u16 16),Z4122,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1499 93),Z5111,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2382,Z6052,Z2382,Z2382⟩,⟨Z3051,(R Z6906 u92 92),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3339,Z7493,(R u65 Z29 65)⟩,⟨Z999,Z4455,Z999,Z999⟩,⟨Z1833,Z5342,Z1833,Z1833⟩,⟨(R u49 Z2577 49),Z6280,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z256,Z3620,Z7754,Z256⟩,⟨(R Z1195 u88 88),(R (R Z4767 u8 8) u72 72),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 (R u99 Z2021 99) 103),Z5526,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2776,Z6538,Z2776,Z2776⟩⟩,⟨⟨Z529,Z3866,Z529,Z529⟩,⟨Z1383,(R (R Z4849 u8 8) u72 72),Z1383,Z1383⟩,⟨(R u12 Z2249 12),Z5784,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u113 Z2927 113),Z6748,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4187,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1531 93),Z5164,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2424 109),Z6096,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3105,Z7017,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3434,Z7544,(R u65 Z64 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z4515,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1855,Z5376,Z1855,Z1855⟩,⟨(R Z2649 u60 60),Z6378,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z298,Z3718,Z7810,Z298⟩,⟨(R u24 Z1223 24),(R (R Z4786 u8 8) u72 72),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2068,Z5582,Z2068,Z2068⟩,⟨(R Z2810 u39 39),Z6602,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z3979 u8 8) u72 72),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1414,(R (R Z4874 u8 8) u72 72),Z1414,Z1414⟩,⟨(R u109 Z2313 109),Z5966,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u106 Z2978 106),Z6801,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z907,Z4247,Z907,Z907⟩,⟨(R u29 Z1568 29),Z5231,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u80 Z2481 80),Z6146,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3198,(R Z7177 u92 92),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3495,Z7625,(R u65 Z116 65)⟩,⟨Z1095,Z4583,Z1095,Z1095⟩,⟨Z1928,Z5432,Z1928,Z1928⟩,⟨Z2677,Z6418,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z408 1),Z3765,(R Z7847 u64 64),(R u1 Z408 1)⟩,⟨Z1310,(R (R Z4807 u8 8) u72 72),Z1310,Z1310⟩,⟨(R u106 Z2174 106),Z5621,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u103 Z2833 103),Z6634,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4009 u8 8) u72 72),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1483 29),Z5071,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2331 45),Z6010,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3018,Z6842,Z3018,Z3018⟩⟩,⟨⟨Z936,Z4314,Z936,Z936⟩,⟨(R u80 Z1642 80),Z5264,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2510 113),(R Z6192 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3263,Z7250,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3310,(R (R Z7352 u64 64) u92 92),(R u1 Z11 1)⟩,⟨Z986,Z4382,Z986,Z986⟩,⟨(R u103 (R u99 Z1797 99) 103),Z5327,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u113 Z2550 113),(R Z6252 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3575,(R (R Z7729 u64 64) u92 92),(R (R Z193 u72 72) u76 76)⟩,⟨(R Z1147 u88 88),(R (R Z4752 u8 8) u72 72),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1974,Z5479,Z1974,Z1974⟩,⟨Z2757,(R Z6506 u92 92),Z2757,Z2757⟩⟩,⟨⟨(R u106 Z495 106),Z3825,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R Z1359 u92 92),(R (R Z4833 u8 8) u72 72),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u99 Z2220 99),Z5716,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z2878,Z6680,Z2878,Z2878⟩⟩,⟨⟨(R u80 Z755 80),Z4131,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1503 29),Z5118,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2394 45),Z6070,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u124 Z3084 124),Z6911,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3353,(R Z7514 u92 92),(R u1 Z36 1)⟩,⟨Z1003,Z4467,Z1003,Z1003⟩,⟨Z1837,Z5350,Z1837,Z1837⟩,⟨(R u49 Z2590 49),(R Z6290 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3637,Z7797,(R Z270 u8 8)⟩,⟨(R Z1199 u88 88),(R (R Z4771 u8 8) u72 72),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2041,Z5533,Z2041,Z2041⟩,⟨Z2780,Z6546,Z2780,Z2780⟩⟩,⟨⟨Z554,Z3875,Z554,Z554⟩,⟨Z1401,(R (R Z4855 u8 8) u72 72),Z1401,Z1401⟩,⟨(R u106 Z2270 106),Z5806,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u113 Z2939 113),Z6757,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4199,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1535 93),Z5207,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6108,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7045,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3455,Z7553,(R u65 Z68 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z4531,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1860,Z5381,Z1860,Z1860⟩,⟨(R Z2653 u60 60),Z6386,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3733,Z7820,(R (R Z322 u8 8) u39 39)⟩,⟨Z1254,(R (R Z4790 u8 8) u72 72),Z1254,Z1254⟩,⟨Z2083,Z5593,Z2083,Z2083⟩,⟨Z2818,Z6610,Z2818,Z2818⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z3990 u8 8) u72 72),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u12 Z1419 12),(R (R Z4892 u8 8) u72 72),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2317 109),Z5978,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z2985 124),Z6812,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z922,Z4258,Z922,Z922⟩,⟨(R u93 Z1582 93),Z5237,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2492 49),Z6154,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3208,(R Z7187 u64 64),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3501,(R Z7689 u92 92),(R u65 Z126 65)⟩,⟨Z1102,Z4605,Z1102,Z1102⟩,⟨Z1943,Z5438,Z1943,Z1943⟩,⟨(R u113 Z2713 113),Z6426,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3773,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1322,(R (R Z4812 u8 8) u72 72),Z1322,Z1322⟩,⟨(R u106 Z2179 106),Z5653,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2843,Z6644,Z2843,Z2843⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4025 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1487 93),Z5078,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2338 45),Z6018,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 Z3029 124),Z6857,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z954,Z4319,Z954,Z954⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5273,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2515 113),Z6204,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3294,(R Z7256 u64 64),Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3319,(R Z7376 u64 64),(R u65 Z19 65)⟩,⟨Z991,Z4415,Z991,Z991⟩,⟨(R u103 (R u99 Z1809 99) 103),Z5331,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u113 Z2554 113),Z6264,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3595,Z7743,(R u1 Z206 1)⟩,⟨(R u24 Z1154 24),(R (R Z4756 u8 8) u72 72),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u103 Z2006 103),Z5504,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2768,(R Z6514 u92 92),Z2768,Z2768⟩⟩,⟨⟨(R u106 Z505 106),Z3845,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1368,(R (R Z4838 u8 8) u72 72),Z1368,Z1368⟩,⟨(R u99 Z2229 99),Z5724,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R Z2889 u88 88),Z6692,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z776,Z4151,Z776,Z776⟩,⟨(R u29 Z1507 29),Z5139,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6078,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u124 Z3092 124),(R Z6948 u92 92),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3373,(R (R Z7521 u64 64) u92 92),(R u1 Z40 1)⟩,⟨(R u24 Z1007 24),Z4475,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u99 Z1847 99),Z5357,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u113 Z2605 113),(R Z6358 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z290,Z3671,(R Z7802 u64 64),Z290⟩,⟨(R u24 Z1205 24),(R (R Z4775 u8 8) u72 72),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R (R Z2053 u8 8) u39 39),Z5547,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2784,Z6554,Z2784,Z2784⟩⟩,⟨⟨Z558,Z3880,Z558,Z558⟩,⟨Z1405,(R (R Z4862 u8 8) u72 72),Z1405,Z1405⟩,⟨(R u106 Z2279 106),Z5864,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z2964,Z6771,Z2964,Z2964⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4211,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1554 29),Z5213,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2469,(R Z6126 u92 92),Z2469,Z2469⟩,⟨Z3175,(R Z7094 u64 64),Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z88,Z3462,(R Z7563 u64 64),Z88⟩,⟨(R u29 Z1057 29),Z4546,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1894 u39 39),Z5404,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u124 Z2665 124),Z6396,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u103 Z341 103),Z3741,(R Z7829 u64 64),(R u103 Z341 103)⟩,⟨(R u93 Z1281 93),(R (R Z4797 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5599,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2822,Z6618,Z2822,Z2822⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z3995 u8 8) u72 72),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u12 Z1427 12),(R (R Z4897 u8 8) u72 72),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2321 109),Z5990,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u106 Z2989 106),(R Z6831 u92 92),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z926,Z4270,Z926,Z926⟩,⟨(R u93 Z1592 93),Z5248,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2499 49),Z6164,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3234 u64 64),Z7209,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3517,(R Z7705 u92 92),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1114,Z4618,Z1114,Z1114⟩,⟨Z1951,Z5445,Z1951,Z1951⟩,⟨Z2731,Z6434,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z446 65),Z3795,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1329,(R (R Z4816 u8 8) u72 72),Z1329,Z1329⟩,⟨(R u106 Z2184 106),Z5666,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u24 Z2850 24),Z6654,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4030 u8 8) u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1491 93),Z5090,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2358 109),(R Z6026 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3033 124),Z6864,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z960,Z4333,Z960,Z960⟩,⟨(R Z1734 u42 42),Z5283,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2522,Z6212,Z2522,Z2522⟩,⟨Z3298,(R Z7271 u64 64),Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3328,(R Z7391 u64 64),(R u65 Z24 65)⟩,⟨(R u24 Z995 24),Z4427,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1829,Z5338,Z1829,Z1829⟩,⟨(R u113 Z2558 113),Z6272,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3615,Z7748,(R u65 Z233 65)⟩,⟨Z1167,(R (R Z4762 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u103 (R u99 Z2010 99) 103),Z5515,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨Z2772,(R Z6524 u92 92),Z2772,Z2772⟩⟩,⟨⟨(R u12 Z518 12),Z3854,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1378,(R (R Z4844 u8 8) u72 72),Z1378,Z1378⟩,⟨(R u99 Z2235 99),Z5755,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z2893,Z6704,Z2893,Z2893⟩⟩,⟨⟨(R u80 Z819 80),Z4175,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1527 93),Z5156,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2420 109),Z6086,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u124 (R Z3101 u92 92) 124),(R Z6989 u92 92),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3385,Z7540,(R u1 Z44 1)⟩,⟨Z1019,Z4506,Z1019,Z1019⟩,⟨(R u99 Z1851 99),Z5362,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6370,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3691,Z7806,(R Z294 u72 72)⟩,⟨(R u24 Z1212 24),(R (R Z4782 u8 8) u72 72),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u103 Z2061 103),Z5557,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2789,Z6562,Z2789,Z2789⟩⟩,⟨⟨(R Z562 u76 76),Z3885,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1409 u92 92),(R (R Z4867 u8 8) u72 72),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2297 45),Z5958,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z2972 u42 42) u60 60),Z6793,(R (R Z2972 u42 42) u60 60),(R (R Z2972 u42 42) u60 60)⟩⟩,⟨⟨Z883,Z4231,Z883,Z883⟩,⟨(R u29 Z1564 29),Z5221,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u80 Z2476 80),Z6138,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3181 u64 64),(R Z7157 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3488,Z7607,(R u1 Z99 1)⟩,⟨(R u93 Z1077 93),Z4555,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5419,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u124 Z2671 124),(R Z6406 u92 92),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u103 Z345 103),Z3760,Z7835,(R u103 Z345 103)⟩,⟨(R u93 Z1293 93),(R (R Z4801 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2164 106),Z5613,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u103 Z2829 103),(R Z6626 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z618,(R (R Z4002 u8 8) u72 72),Z618,Z618⟩,⟨(R u29 Z1473 29),Z5059,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2325 109),Z6002,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3011,(R Z6836 u92 92),Z3011,Z3011⟩⟩,⟨⟨Z931,Z4298,Z931,Z931⟩,⟨Z1606,Z5256,Z1606,Z1606⟩,⟨(R u49 Z2505 49),Z6180,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3258,(R Z7241 u92 92),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3546,(R Z7712 u92 92),(R Z164 u8 8)⟩,⟨Z1138,Z4687,Z1138,Z1138⟩,⟨Z1961,Z5455,Z1961,Z1961⟩,⟨Z2743,Z6442,Z2743,Z2743⟩⟩,⟨⟨Z459,Z3810,Z459,Z459⟩,⟨Z1343,(R (R Z4822 u8 8) u72 72),Z1343,Z1343⟩,⟨(R u106 Z2188 106),Z5678,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u24 Z2859 24),Z6664,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z722,(R (R Z4042 u8 8) u72 72),Z722,Z722⟩,⟨(R u93 Z1495 93),Z5103,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6038,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3041,Z6875,Z3041,Z3041⟩⟩,⟨⟨Z969,Z4354,Z969,Z969⟩,⟨(R u106 Z1749 106),Z5312,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2526 49),Z6220,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u124 Z3302 124),Z7312,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 Z3307 124),(R Z7346 u92 92),(R u1 Z4 1)⟩,⟨Z983,Z4374,Z983,Z983⟩,⟨(R u106 Z1756 106),Z5318,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2531 49),Z6242,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3566,(R Z7724 u92 92),(R Z190 u72 72)⟩,⟨(R Z1144 u88 88),Z4730,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1969,Z5471,Z1969,Z1969⟩,⟨Z2752,(R Z6496 u92 92),Z2752,Z2752⟩⟩,⟨⟨(R Z484 u42 42),Z3820,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1356 u92 92),(R (R Z4828 u8 8) u72 72),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2214 u35 35),Z5711,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z2872,Z6674,Z2872,Z2872⟩⟩,⟨⟨(R Z746 u16 16),Z4123,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1500,Z5113,Z1500,Z1500⟩,⟨(R u45 Z2383 45),(R Z6058 u92 92),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u124 Z3079 124),Z6907,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3341,Z7495,(R u65 Z31 65)⟩,⟨(R u24 Z1000 24),Z4462,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1834,Z5343,Z1834,Z1834⟩,⟨(R u49 Z2579 49),Z6284,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z265,Z3632,Z7756,Z265⟩,⟨(R Z1196 u88 88),(R (R Z4768 u8 8) u72 72),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 (R u99 Z2022 99) 103),Z5528,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2777,Z6540,Z2777,Z2777⟩⟩,⟨⟨Z531,Z3868,Z531,Z531⟩,⟨Z1384,(R (R Z4850 u8 8) u72 72),Z1384,Z1384⟩,⟨(R u12 Z2251 12),Z5785,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u113 Z2928 113),Z6751,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4190,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1532 93),Z5192,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2435,(R Z6100 u64 64),Z2435,Z2435⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7021 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3451,(R Z7545 u64 64),(R u65 Z65 65)⟩,⟨(R Z1038 u88 88),Z4518,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1856,Z5377,Z1856,Z1856⟩,⟨(R Z2650 u60 60),Z6380,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R Z299 u72 72),Z3719,(R Z7811 u64 64),(R Z299 u72 72)⟩,⟨(R u24 (R Z1224 u8 8) 24),(R (R Z4787 u8 8) u72 72),(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨Z2070,Z5586,Z2070,Z2070⟩,⟨Z2815,Z6604,Z2815,Z2815⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z3982 u8 8) u72 72),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1415,(R (R Z4875 u8 8) u72 72),Z1415,Z1415⟩,⟨(R u109 Z2314 109),Z5968,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u106 Z2982 106),(R Z6805 u64 64),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z908,Z4250,Z908,Z908⟩,⟨(R u29 Z1569 29),Z5233,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2482,Z6148,Z2482,Z2482⟩,⟨Z3205,Z7180,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3496,(R Z7626 u64 64),(R u65 Z117 65)⟩,⟨(R u24 Z1096 24),Z4597,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1936,Z5433,Z1936,Z1936⟩,⟨Z2681,Z6420,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z414 1),Z3767,(R Z7848 u64 64),(R u1 Z414 1)⟩,⟨Z1316,(R (R Z4808 u8 8) u72 72),Z1316,Z1316⟩,⟨(R u106 Z2176 106),Z5623,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2835,Z6636,Z2835,Z2835⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4011 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1484 93),Z5072,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2332 45),Z6012,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3023 u60 60),Z6843,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z941,Z4315,Z941,Z941⟩,⟨(R u80 Z1648 80),Z5266,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2511 113),Z6194,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u124 Z3291 124),Z7251,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3314,(R Z7361 u64 64),(R u1 Z14 1)⟩,⟨Z988,Z4383,Z988,Z988⟩,⟨(R u103 (R u99 Z1798 99) 103),Z5328,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u113 Z2551 113),Z6254,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z194,Z3578,(R (R Z7731 u64 64) u92 92),Z194⟩,⟨Z1148,(R (R Z4753 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1975,Z5480,Z1975,Z1975⟩,⟨Z2762,(R Z6508 u92 92),Z2762,Z2762⟩⟩,⟨⟨Z502,Z3830,Z502,Z502⟩,⟨Z1360,(R (R Z4834 u8 8) u72 72),Z1360,Z1360⟩,⟨(R u99 Z2223 99),Z5719,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z2880,Z6682,Z2880,Z2880⟩⟩,⟨⟨(R u80 Z756 80),Z4134,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1504 29),Z5123,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2395 45),Z6072,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u124 Z3086 124),Z6927,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3357,(R Z7516 u92 92),(R u1 Z37 1)⟩,⟨Z1004,Z4470,Z1004,Z1004⟩,⟨Z1838,Z5351,Z1838,Z1838⟩,⟨(R u113 Z2602 113),(R Z6292 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z281,Z3639,Z7798,Z281⟩,⟨Z1200,(R (R Z4772 u8 8) u72 72),Z1200,Z1200⟩,⟨Z2042,Z5538,Z2042,Z2042⟩,⟨Z2781,Z6548,Z2781,Z2781⟩⟩,⟨⟨Z555,Z3877,Z555,Z555⟩,⟨Z1402,(R (R Z4857 u8 8) u72 72),Z1402,Z1402⟩,⟨(R u124 (R u106 Z2271 106) 124),Z5812,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨Z2942,Z6759,Z2942,Z2942⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4202,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1536 93),Z5208,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6114,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7047,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3456,(R Z7556 u64 64),(R u65 Z69 65)⟩,⟨Z1042,Z4534,Z1042,Z1042⟩,⟨Z1862,Z5385,Z1862,Z1862⟩,⟨(R Z2654 u60 60),Z6388,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3735,(R Z7822 u64 64),(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 Z1255 29),(R (R Z4793 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2107 u42 42),Z5594,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u103 Z2819 103),Z6612,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z3991 u8 8) u72 72),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u12 Z1421 12),(R (R Z4893 u8 8) u72 72),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2318 109),Z5980,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 (R u106 Z2986 106) 124),Z6813,(R u124 (R u106 Z2986 106) 124),(R u124 (R u106 Z2986 106) 124)⟩⟩,⟨⟨Z923,Z4262,Z923,Z923⟩,⟨(R u93 Z1583 93),Z5238,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2493 49),Z6156,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3209,(R Z7204 u92 92),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3503,(R Z7690 u92 92),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u24 Z1107 24),Z4606,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1945,Z5439,Z1945,Z1945⟩,⟨(R u113 Z2714 113),Z6428,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3774,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1323,(R (R Z4813 u8 8) u72 72),Z1323,Z1323⟩,⟨(R u106 Z2180 106),Z5654,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u24 Z2844 24),Z6648,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z671,(R (R Z4026 u8 8) u72 72),Z671,Z671⟩,⟨(R u93 Z1488 93),Z5079,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2339 45),Z6020,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u124 Z3030 124),Z6858,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z957,Z4322,Z957,Z957⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5275,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2517 113),Z6206,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u124 Z3295 124),Z7265,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3320,(R Z7382 u64 64),(R u65 Z20 65)⟩,⟨Z992,Z4418,Z992,Z992⟩,⟨(R u103 (R u99 Z1810 99) 103),Z5334,(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨(R u113 Z2555 113),Z6266,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3596,Z7745,(R u65 Z221 65)⟩,⟨(R u24 Z1155 24),(R (R Z4757 u8 8) u72 72),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u103 Z2007 103),Z5508,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2769,(R Z6516 u92 92),Z2769,Z2769⟩⟩,⟨⟨(R Z506 u76 76),Z3847,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1369,(R (R Z4839 u8 8) u72 72),Z1369,Z1369⟩,⟨(R u99 Z2230 99),Z5739,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R Z2890 u88 88),Z6694,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u80 Z806 80),Z4154,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1508 29),Z5144,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2411 109),Z6080,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u124 Z3095 124),Z6951,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3375,Z7523,(R u1 Z41 1)⟩,⟨(R u24 Z1008 24),Z4477,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u99 Z1848 99),Z5358,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u113 Z2612 113),(R Z6360 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z291,Z3675,Z7803,Z291⟩,⟨(R u24 Z1206 24),(R (R Z4778 u8 8) u72 72),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u103 Z2057 103),Z5549,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2785,Z6556,Z2785,Z2785⟩⟩,⟨⟨(R Z559 u76 76),Z3881,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1406,(R (R Z4863 u8 8) u72 72),Z1406,Z1406⟩,⟨(R u124 (R u106 Z2280 106) 124),Z5926,(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩,⟨(R (R Z2967 u42 42) u60 60),Z6772,(R (R Z2967 u42 42) u60 60),(R (R Z2967 u42 42) u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4215,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1555 29),Z5216,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u80 Z2470 80),(R Z6128 u92 92),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3176,(R Z7106 u64 64),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3463,(R Z7582 u92 92),(R u1 Z89 1)⟩,⟨Z1065,Z4547,Z1065,Z1065⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5408,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2667,(R Z6397 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R u103 Z342 103),Z3756,(R Z7831 u64 64),(R u103 Z342 103)⟩,⟨(R u93 Z1286 93),(R (R Z4798 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2121 109),Z5604,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2823 103),Z6620,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z3997 u8 8) u72 72),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u12 Z1430 12),(R (R Z4899 u8 8) u72 72),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2322 109),Z5992,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2990,(R Z6832 u92 92),Z2990,Z2990⟩⟩,⟨⟨Z927,Z4277,Z927,Z927⟩,⟨(R u93 Z1593 93),Z5249,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2500 49),(R Z6166 u64 64),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R Z3235 u64 64),Z7217,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3519,(R Z7707 u92 92),Z141⟩,⟨Z1120,Z4619,Z1120,Z1120⟩,⟨Z1953,Z5448,Z1953,Z1953⟩,⟨Z2734,Z6436,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z447 65),Z3797,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1330,(R (R Z4817 u8 8) u72 72),Z1330,Z1330⟩,⟨(R u106 Z2185 106),Z5668,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2852,Z6656,Z2852,Z2852⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4031 u8 8) u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1492 93),Z5092,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2359 109),(R Z6028 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u124 Z3034 124),(R Z6868 u64 64),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z962,Z4334,Z962,Z962⟩,⟨Z1735,Z5284,Z1735,Z1735⟩,⟨(R u49 Z2523 49),Z6214,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3299,(R Z7277 u64 64),Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3331,(R Z7396 u64 64),(R u65 Z25 65)⟩,⟨(R u24 Z996 24),Z4433,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1830,Z5339,Z1830,Z1830⟩,⟨Z2574,Z6274,Z2574,Z2574⟩⟩,⟨⟨Z244,Z3616,Z7749,Z244⟩,⟨Z1187,(R (R Z4763 u8 8) u72 72),Z1187,Z1187⟩,⟨(R u103 Z2013 103),Z5517,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2773,(R Z6528 u92 92),Z2773,Z2773⟩⟩,⟨⟨(R u12 Z519 12),Z3855,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1380,(R (R Z4845 u8 8) u72 72),Z1380,Z1380⟩,⟨Z2238,Z5757,Z2238,Z2238⟩,⟨(R u49 Z2895 49),(R Z6706 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4182,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1528 93),Z5159,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2421 109),Z6088,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u124 (R Z3102 u92 92) 124),(R (R Z6991 u64 64) u92 92),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3388,Z7541,(R u1 Z45 1)⟩,⟨Z1025,Z4507,Z1025,Z1025⟩,⟨(R u99 Z1852 99),Z5363,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u113 Z2616 113),Z6372,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3694,(R Z7807 u64 64),(R Z295 u72 72)⟩,⟨(R u24 Z1214 24),(R (R Z4783 u8 8) u72 72),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u103 Z2062 103),Z5558,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2796,Z6564,Z2796,Z2796⟩⟩,⟨⟨(R Z563 u76 76),Z3886,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R Z1410 u92 92),(R (R Z4870 u8 8) u72 72),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2298 45),Z5960,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z2973 124),(R Z6795 u92 92),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z894,Z4234,Z894,Z894⟩,⟨(R u29 Z1565 29),Z5223,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u80 Z2477 80),Z6140,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R Z3182 u64 64),Z7158,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3489,(R Z7617 u64 64),(R u1 Z100 1)⟩,⟨(R u93 Z1082 93),Z4567,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5421,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u124 Z2672 124),(R Z6408 u92 92),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u103 Z346 103),Z3762,(R Z7839 u64 64),(R u103 Z346 103)⟩,⟨(R u93 Z1299 93),(R (R Z4802 u8 8) u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u106 Z2165 106),Z5615,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u103 Z2830 103),(R Z6628 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4003 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1475 29),Z5061,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2326 109),Z6004,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3012,(R (R Z6838 u64 64) u92 92),Z3012,Z3012⟩⟩,⟨⟨Z932,Z4306,Z932,Z932⟩,⟨(R u24 Z1611 24),Z5257,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u113 Z2506 113),Z6182,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3259,(R Z7243 u92 92),Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z177,Z3547,(R Z7715 u92 92),Z177⟩,⟨Z1139,Z4691,Z1139,Z1139⟩,⟨Z1962,Z5460,Z1962,Z1962⟩,⟨Z2748,(R Z6445 u64 64),Z2748,Z2748⟩⟩,⟨⟨(R u12 Z460 12),Z3811,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1350,(R (R Z4824 u8 8) u72 72),Z1350,Z1350⟩,⟨Z2189,Z5679,Z2189,Z2189⟩,⟨Z2867,Z6668,Z2867,Z2867⟩⟩,⟨⟨Z724,(R (R Z4043 u8 8) u72 72),Z724,Z724⟩,⟨(R u93 Z1496 93),Z5104,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2363 109),Z6046,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3043,Z6876,Z3043,Z3043⟩⟩,⟨⟨Z970,Z4362,Z970,Z970⟩,⟨Z1751,Z5313,Z1751,Z1751⟩,⟨(R u49 Z2527 49),Z6224,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u124 Z3303 124),(R Z7319 u64 64),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u124 Z3308 124),(R Z7347 u92 92),(R u1 Z7 1)⟩,⟨Z984,Z4379,Z984,Z984⟩,⟨(R Z1761 u97 97),Z5321,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2532 49),Z6244,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3572,(R Z7725 u92 92),(R Z191 u76 76)⟩,⟨(R Z1145 u88 88),Z4731,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1971,Z5475,Z1971,Z1971⟩,⟨Z2754,(R Z6502 u92 92),Z2754,Z2754⟩⟩,⟨⟨Z491,Z3821,Z491,Z491⟩,⟨(R Z1357 u92 92),(R (R Z4829 u8 8) u72 72),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2215 u35 35),Z5713,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z2874,Z6676,Z2874,Z2874⟩⟩,⟨⟨(R Z747 u16 16),Z4125,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1501 29),Z5114,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2385 45),(R Z6060 u92 92),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u124 Z3080 124),Z6909,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3351,Z7496,(R (R u65 Z34 65) u97 97)⟩,⟨(R u24 Z1001 24),Z4463,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1835,Z5347,Z1835,Z1835⟩,⟨(R u49 Z2586 49),Z6288,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z267,Z3633,Z7761,Z267⟩,⟨(R Z1197 u88 88),(R (R Z4769 u8 8) u72 72),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2027 103),Z5530,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2778,Z6542,Z2778,Z2778⟩⟩,⟨⟨Z550,Z3873,Z550,Z550⟩,⟨Z1385,(R (R Z4853 u8 8) u72 72),Z1385,Z1385⟩,⟨(R u12 Z2260 12),Z5788,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u113 Z2933 113),(R Z6753 u92 92),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4194,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1533 93),Z5194,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2456 u64 64),Z6102,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7029,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3452,(R Z7551 u64 64),(R u65 Z66 65)⟩,⟨(R Z1039 u92 92),Z4519,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1857,Z5378,Z1857,Z1857⟩,⟨Z2651,Z6382,Z2651,Z2651⟩⟩,⟨⟨Z300,Z3722,(R Z7816 u64 64),Z300⟩,⟨(R u24 (R Z1226 u8 8) 24),(R (R Z4788 u8 8) u72 72),(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨Z2073,Z5588,Z2073,Z2073⟩,⟨(R u103 Z2816 103),Z6606,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z3983 u8 8) u72 72),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u12 Z1416 12),(R (R Z4889 u8 8) u72 72),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2315 109),Z5974,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z2983 124),(R Z6807 u92 92),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z920,Z4253,Z920,Z920⟩,⟨(R u93 Z1580 93),Z5234,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2490 49),Z6150,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3206,Z7181,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3498,(R Z7629 u64 64),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u24 Z1098 24),Z4599,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1937,Z5434,Z1937,Z1937⟩,⟨(R u49 Z2682 49),Z6422,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3769,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1317,(R (R Z4809 u8 8) u72 72),Z1317,Z1317⟩,⟨(R u106 Z2177 106),Z5624,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2840,Z6638,Z2840,Z2840⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4013 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1485 93),Z5075,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2333 45),Z6014,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3026 124),(R Z6847 u64 64),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z945,Z4317,Z945,Z945⟩,⟨(R (R Z1654 u88 88) u92 92),Z5268,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2512 113),Z6196,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3292,Z7252,Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3317,Z7370,(R u1 Z16 1)⟩,⟨Z989,Z4402,Z989,Z989⟩,⟨(R u99 Z1799 99),Z5329,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u113 Z2552 113),Z6256,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3589,Z7741,(R u1 Z195 1)⟩,⟨(R u24 Z1151 24),(R (R Z4754 u8 8) u72 72),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1976,Z5495,Z1976,Z1976⟩,⟨Z2763,(R Z6510 u92 92),Z2763,Z2763⟩⟩,⟨⟨(R u106 Z503 106),Z3842,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1363,(R (R Z4836 u8 8) u72 72),Z1363,Z1363⟩,⟨(R u99 Z2224 99),Z5721,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z2887,Z6684,Z2887,Z2887⟩⟩,⟨⟨(R u80 Z757 80),Z4146,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1505 29),Z5129,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2398 45),Z6074,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u124 Z3089 124),(R Z6931 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3359,(R Z7517 u92 92),(R u1 Z38 1)⟩,⟨Z1005,Z4471,Z1005,Z1005⟩,⟨(R u99 Z1845 99),Z5352,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u113 Z2603 113),Z6350,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z282,Z3641,Z7800,Z282⟩,⟨(R u24 Z1202 24),(R (R Z4773 u8 8) u72 72),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2044,Z5540,Z2044,Z2044⟩,⟨Z2782,Z6550,Z2782,Z2782⟩⟩,⟨⟨Z556,Z3878,Z556,Z556⟩,⟨Z1403,(R (R Z4858 u8 8) u72 72),Z1403,Z1403⟩,⟨(R u124 Z2274 124),Z5816,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z2946,(R Z6763 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4206,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1552,Z5209,Z1552,Z1552⟩,⟨(R (R Z2460 u16 16) u64 64),Z6118,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7067 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3458,Z7559,(R u65 Z70 65)⟩,⟨(R u29 Z1044 29),Z4538,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1863,Z5386,Z1863,Z1863⟩,⟨(R u124 Z2659 124),Z6392,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R Z326 u39 39),Z3738,Z7825,(R Z326 u39 39)⟩,⟨(R u29 Z1267 29),(R (R Z4794 u8 8) u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5597,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2820,Z6614,Z2820,Z2820⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z3993 u8 8) u72 72),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1424,(R (R Z4894 u8 8) u72 72),Z1424,Z1424⟩,⟨(R u109 Z2319 109),(R Z5986 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z2987 124),(R Z6817 u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z924,Z4263,Z924,Z924⟩,⟨(R u93 Z1590 93),Z5243,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2496 49),Z6160,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3211,Z7205,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3505,(R Z7694 u92 92),(R u65 Z128 65)⟩,⟨(R u24 Z1108 24),Z4607,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1946,Z5441,Z1946,Z1946⟩,⟨(R u113 Z2719 113),Z6430,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3793,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1327,(R (R Z4814 u8 8) u72 72),Z1327,Z1327⟩,⟨(R u106 Z2182 106),Z5659,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2846,(R Z6650 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4027 u8 8) u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1489 93),Z5088,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6022,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R u124 Z3031 124),(R Z6862 u64 64),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z958,Z4323,Z958,Z958⟩,⟨Z1712,Z5279,Z1712,Z1712⟩,⟨(R u113 Z2519 113),Z6208,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u124 Z3296 124),Z7266,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3321,(R Z7387 u64 64),(R u65 Z21 65)⟩,⟨Z993,Z4422,Z993,Z993⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5335,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u113 Z2556 113),Z6268,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3613,Z7746,(R u65 Z226 65)⟩,⟨(R u24 Z1158 24),(R (R Z4758 u8 8) u72 72),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u103 (R u99 Z2008 99) 103),Z5510,(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨Z2770,(R Z6518 u92 92),Z2770,Z2770⟩⟩,⟨⟨Z512,Z3850,Z512,Z512⟩,⟨Z1370,(R (R Z4840 u8 8) u72 72),Z1370,Z1370⟩,⟨(R u99 Z2232 99),Z5742,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R Z2891 u88 88),Z6696,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u80 Z807 80),Z4155,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1509 29),Z5146,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2412 109),Z6082,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u124 Z3099 124),(R Z6958 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3382,(R Z7530 u64 64),(R u1 Z42 1)⟩,⟨Z1009,Z4479,Z1009,Z1009⟩,⟨(R u99 Z1849 99),Z5359,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6362,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨Z292,Z3677,Z7804,Z292⟩,⟨(R u24 Z1208 24),(R (R Z4779 u8 8) u72 72),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u103 Z2058 103),Z5550,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2786,Z6558,Z2786,Z2786⟩⟩,⟨⟨(R Z560 u76 76),Z3882,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R Z1407 u92 92),(R (R Z4864 u8 8) u72 72),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u124 (R u106 Z2282 106) 124),Z5954,(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨(R (R Z2969 u42 42) u60 60),Z6774,(R (R Z2969 u42 42) u60 60),(R (R Z2969 u42 42) u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4218,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1556 29),Z5218,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u80 Z2471 80),Z6130,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R Z3179 u64 64),(R (R Z7127 u64 64) u92 92),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3465,(R (R Z7587 u64 64) u92 92),(R u1 Z90 1)⟩,⟨(R u93 Z1070 93),Z4550,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1905 109),Z5413,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 Z2668 124),(R Z6398 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z343,Z3758,Z7833,Z343⟩,⟨(R u93 Z1287 93),(R (R Z4799 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2122 109),Z5606,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2827 103),Z6622,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z3998 u8 8) u72 72),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1468 29),(R (R Z4900 u8 8) u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2323 109),Z5998,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u106 Z2991 106),(R Z6833 u92 92),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z928,Z4294,Z928,Z928⟩,⟨(R u93 Z1594 93),Z5252,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2502 49),(R Z6168 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3237,Z7219,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3531,(R Z7709 u92 92),(R u12 Z150 12)⟩,⟨Z1127,Z4678,Z1127,Z1127⟩,⟨Z1956,Z5453,Z1956,Z1956⟩,⟨Z2736,Z6438,Z2736,Z2736⟩⟩,⟨⟨(R u65 Z452 65),Z3799,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1333,(R (R Z4820 u8 8) u72 72),Z1333,Z1333⟩,⟨(R u106 Z2186 106),Z5674,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u24 Z2853 24),Z6658,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4034 u8 8) u72 72),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1493 93),Z5093,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6030,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R u124 Z3035 124),Z6869,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z967,Z4346,Z967,Z967⟩,⟨(R Z1736 u42 42),Z5308,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2524 49),Z6216,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3300,Z7278,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3333,(R Z7397 u64 64),(R u65 Z26 65)⟩,⟨Z997,Z4435,Z997,Z997⟩,⟨Z1831,Z5340,Z1831,Z1831⟩,⟨Z2575,Z6276,Z2575,Z2575⟩⟩,⟨⟨Z247,Z3618,Z7751,Z247⟩,⟨Z1191,(R (R Z4764 u8 8) u72 72),Z1191,Z1191⟩,⟨(R u103 (R u99 Z2015 99) 103),Z5522,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2774,(R (R Z6530 u64 64) u92 92),Z2774,Z2774⟩⟩,⟨⟨(R u12 Z522 12),Z3857,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1381,(R (R Z4847 u8 8) u72 72),Z1381,Z1381⟩,⟨Z2242,Z5759,Z2242,Z2242⟩,⟨(R u49 Z2907 49),(R Z6708 u64 64),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4183,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1529 93),Z5161,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6090,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u124 (R Z3103 u92 92) 124),Z6994,(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3412,Z7542,(R u65 Z62 65)⟩,⟨Z1031,Z4510,Z1031,Z1031⟩,⟨(R u99 Z1853 99),Z5369,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z6374,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3704,Z7808,(R Z296 u72 72)⟩,⟨(R u24 Z1216 24),(R (R Z4784 u8 8) u72 72),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u103 Z2064 103),Z5573,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2802,(R Z6566 u64 64),Z2802,Z2802⟩⟩,⟨⟨Z564,Z3927,Z564,Z564⟩,⟨(R Z1411 u92 92),(R (R Z4871 u8 8) u72 72),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2303 45),Z5962,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 (R u106 Z2975 106) 124),Z6798,(R u124 (R u106 Z2975 106) 124),(R u124 (R u106 Z2975 106) 124)⟩⟩,⟨⟨Z904,Z4238,Z904,Z904⟩,⟨(R u29 Z1566 29),Z5225,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u80 Z2479 80),Z6142,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3183,Z7165,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3491,Z7618,(R u1 Z102 1)⟩,⟨(R u93 Z1083 93),Z4574,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1917 109),Z5422,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2673,Z6410,Z2673,Z2673⟩⟩,⟨⟨(R Z347 u72 72),Z3763,Z7844,(R Z347 u72 72)⟩,⟨Z1304,(R (R Z4803 u8 8) u72 72),Z1304,Z1304⟩,⟨(R u106 Z2170 106),Z5616,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2831,Z6630,Z2831,Z2831⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4006 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1476 29),Z5062,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2328 109),Z6006,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3016,Z6840,Z3016,Z3016⟩⟩,⟨⟨Z933,Z4310,Z933,Z933⟩,⟨(R u24 Z1617 24),Z5258,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2507 113),Z6184,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3260,(R (R Z7247 u64 64) u92 92),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z183,Z3559,(R (R Z7717 u64 64) u92 92),Z183⟩,⟨Z1140,Z4706,Z1140,Z1140⟩,⟨Z1963,Z5463,Z1963,Z1963⟩,⟨Z2749,(R Z6446 u64 64),Z2749,Z2749⟩⟩,⟨⟨Z465,Z3813,Z465,Z465⟩,⟨Z1353,(R (R Z4825 u8 8) u72 72),Z1353,Z1353⟩,⟨Z2199,Z5703,Z2199,Z2199⟩,⟨Z2868,(R Z6670 u64 64),Z2868,Z2868⟩⟩,⟨⟨Z741,(R (R Z4046 u8 8) u72 72),Z741,Z741⟩,⟨(R u93 Z1497 93),Z5105,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2364 109),Z6048,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3044,(R Z6877 u64 64),Z3044,Z3044⟩⟩,⟨⟨Z971,Z4363,Z971,Z971⟩,⟨(R u106 Z1752 106),Z5314,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2528 49),(R Z6232 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3304,(R Z7331 u64 64),Z3304,Z3304⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u124 Z3309 124),(R Z7348 u92 92),(R u1 Z8 1)⟩,⟨Z985,Z4381,Z985,Z985⟩,⟨(R u103 (R u99 Z1796 99) 103),Z5323,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u113 Z2549 113),(R Z6250 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3574,(R (R Z7726 u64 64) u92 92),(R (R Z192 u72 72) u76 76)⟩,⟨Z1146,(R (R Z4751 u8 8) u72 72),Z1146,Z1146⟩,⟨Z1972,Z5477,Z1972,Z1972⟩,⟨Z2756,(R Z6504 u92 92),Z2756,Z2756⟩⟩,⟨⟨(R u106 Z492 106),Z3823,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1358,(R (R Z4832 u8 8) u72 72),Z1358,Z1358⟩,⟨(R u99 Z2217 99),Z5715,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z2877,Z6678,Z2877,Z2877⟩⟩,⟨⟨(R Z748 u16 16),Z4130,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1502 29),Z5116,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2386 45),Z6062,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u124 Z3083 124),Z6910,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨Z35,Z3352,(R Z7500 u64 64),Z35⟩,⟨(R u24 Z1002 24),Z4466,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1836,Z5348,Z1836,Z1836⟩,⟨(R u49 Z2588 49),(R Z6289 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3635,(R Z7762 u64 64),(R Z268 u8 8)⟩,⟨(R Z1198 u88 88),(R (R Z4770 u8 8) u72 72),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2030,Z5531,Z2030,Z2030⟩,⟨Z2779,Z6544,Z2779,Z2779⟩⟩,⟨⟨Z551,Z3874,Z551,Z551⟩,⟨Z1400,(R (R Z4854 u8 8) u72 72),Z1400,Z1400⟩,⟨(R u106 Z2269 106),Z5805,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u113 Z2934 113),Z6756,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z830,Z4198,Z830,Z830⟩,⟨(R u93 Z1534 93),Z5204,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2457 u16 16),Z6106,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7043,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3454,Z7552,(R u65 Z67 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z4530,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1858,Z5380,Z1858,Z1858⟩,⟨(R Z2652 u60 60),Z6384,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z321 u8 8),Z3724,Z7818,(R Z321 u8 8)⟩,⟨(R u24 (R Z1227 u8 8) 24),(R (R Z4789 u8 8) u72 72),(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R Z2082 u72 72),Z5589,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2817,Z6608,Z2817,Z2817⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z3986 u8 8) u72 72),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1418,(R (R Z4890 u8 8) u72 72),Z1418,Z1418⟩,⟨(R u109 Z2316 109),Z5976,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 (R u106 Z2984 106) 124),Z6810,(R u124 (R u106 Z2984 106) 124),(R u124 (R u106 Z2984 106) 124)⟩⟩,⟨⟨Z921,Z4254,Z921,Z921⟩,⟨(R u93 Z1581 93),Z5236,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2491 49),Z6152,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3207,Z7183,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3500,(R Z7631 u64 64),(R u65 Z125 65)⟩,⟨(R u24 Z1099 24),Z4602,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1940,Z5437,Z1940,Z1940⟩,⟨(R u113 Z2708 113),Z6424,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3771,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1321,(R (R Z4811 u8 8) u72 72),Z1321,Z1321⟩,⟨(R u106 Z2178 106),Z5648,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2841,Z6640,Z2841,Z2841⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4015 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1486 93),Z5076,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2337 45),Z6016,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3028 124),Z6856,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z953,Z4318,Z953,Z953⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5271,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2514 113),Z6202,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3293,Z7253,Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3318,Z7372,(R u1 Z18 1)⟩,⟨(R u24 Z990 24),Z4414,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u103 (R u99 Z1808 99) 103),Z5330,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u113 Z2553 113),Z6262,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3591,Z7742,(R u1 Z201 1)⟩,⟨(R u24 Z1152 24),(R (R Z4755 u8 8) u72 72),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u103 (R u99 Z2004 99) 103),Z5497,(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨Z2764,(R Z6512 u92 92),Z2764,Z2764⟩⟩,⟨⟨(R u106 Z504 106),Z3843,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1364,(R (R Z4837 u8 8) u72 72),Z1364,Z1364⟩,⟨Z2225,Z5723,Z2225,Z2225⟩,⟨(R Z2888 u88 88),(R Z6688 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u80 Z758 80),Z4147,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1506 29),Z5136,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2409 109),Z6076,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u124 Z3090 124),Z6946,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3372,(R Z7520 u92 92),(R u1 Z39 1)⟩,⟨(R u24 Z1006 24),Z4474,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u99 Z1846 99),Z5353,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6352,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨Z283,Z3661,Z7801,Z283⟩,⟨(R u24 Z1203 24),(R (R Z4774 u8 8) u72 72),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2047,Z5542,Z2047,Z2047⟩,⟨Z2783,Z6552,Z2783,Z2783⟩⟩,⟨⟨Z557,Z3879,Z557,Z557⟩,⟨Z1404,(R (R Z4859 u8 8) u72 72),Z1404,Z1404⟩,⟨(R u124 Z2276 124),Z5858,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z2953,(R Z6768 u92 92),Z2953,Z2953⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4210,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1553,Z5210,Z1553,Z1553⟩,⟨(R (R Z2461 u16 16) u64 64),Z6120,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3158,Z7087,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3460,(R Z7560 u64 64),(R u65 Z71 65)⟩,⟨(R u29 Z1056 29),Z4539,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1870,Z5388,Z1870,Z1870⟩,⟨(R u124 Z2663 124),Z6394,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z340,Z3739,(R Z7826 u64 64),Z340⟩,⟨Z1278,(R (R Z4795 u8 8) u72 72),Z1278,Z1278⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5598,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u103 Z2821 103),Z6616,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z3994 u8 8) u72 72),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u12 Z1425 12),(R (R Z4896 u8 8) u72 72),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2320 109),(R Z5988 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 (R u106 Z2988 106) 124),(R Z6829 u92 92),(R u124 (R u106 Z2988 106) 124),(R u124 (R u106 Z2988 106) 124)⟩⟩,⟨⟨Z925,Z4266,Z925,Z925⟩,⟨(R u93 Z1591 93),Z5247,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2497 49),Z6162,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3232 u64 64),Z7207,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3506,(R (R Z7696 u64 64) u92 92),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u24 Z1111 24),Z4615,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1948,Z5442,Z1948,Z1948⟩,⟨(R u113 Z2720 113),Z6432,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3794,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1328,(R (R Z4815 u8 8) u72 72),Z1328,Z1328⟩,⟨(R u106 Z2183 106),Z5661,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u24 Z2847 24),(R Z6652 u64 64),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4029 u8 8) u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1490 93),Z5089,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2357 109),Z6024,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3032 124),Z6863,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z959,Z4327,Z959,Z959⟩,⟨(R Z1733 u42 42),Z5281,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6210,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨(R u124 Z3297 124),Z7267,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3325,Z7390,(R u65 Z22 65)⟩,⟨(R u24 Z994 24),Z4426,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1818,Z5336,Z1818,Z1818⟩,⟨(R u113 Z2557 113),Z6270,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3614,(R Z7747 u64 64),(R u65 Z232 65)⟩,⟨Z1160,(R (R Z4759 u8 8) u72 72),Z1160,Z1160⟩,⟨(R u103 (R u99 Z2009 99) 103),Z5512,(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨Z2771,(R Z6520 u92 92),Z2771,Z2771⟩⟩,⟨⟨(R u12 Z513 12),Z3852,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1376,(R (R Z4843 u8 8) u72 72),Z1376,Z1376⟩,⟨(R u99 Z2233 99),Z5748,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R Z2892 u88 88),(R Z6700 u64 64),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u80 Z813 80),Z4167,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1510 29),Z5153,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6084,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z6987 u92 92),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3384,Z7539,(R u1 Z43 1)⟩,⟨Z1018,Z4494,Z1018,Z1018⟩,⟨(R u99 Z1850 99),Z5361,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u113 Z2614 113),Z6364,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z293,Z3679,Z7805,Z293⟩,⟨(R u24 Z1210 24),(R (R Z4780 u8 8) u72 72),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u103 Z2059 103),Z5555,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2787,Z6560,Z2787,Z2787⟩⟩,⟨⟨(R Z561 u76 76),Z3883,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R Z1408 u92 92),(R (R Z4866 u8 8) u72 72),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u124 Z2285 124),Z5956,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R (R Z2970 u42 42) u60 60),(R Z6778 u64 64),(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4230,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1557 29),Z5220,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u80 Z2474 80),Z6132,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R Z3180 u64 64),Z7147,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3467,(R Z7596 u64 64),(R u1 Z91 1)⟩,⟨(R u93 Z1076 93),Z4551,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1906 109),Z5418,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 Z2669 124),(R Z6400 u64 64),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u103 Z344 103),Z3759,Z7834,(R u103 Z344 103)⟩,⟨(R u93 Z1292 93),(R (R Z4800 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2128 109),Z5608,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2828,Z6624,Z2828,Z2828⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z3999 u8 8) u72 72),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1469 29),(R (R Z4903 u8 8) u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2324 109),Z6000,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2999,(R Z6834 u92 92),Z2999,Z2999⟩⟩,⟨⟨Z930,Z4297,Z930,Z930⟩,⟨(R u93 Z1595 93),Z5254,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2504 49),Z6178,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3242,(R Z7240 u92 92),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3545,(R (R Z7711 u64 64) u92 92),(R u12 Z161 12)⟩,⟨Z1128,Z4679,Z1128,Z1128⟩,⟨Z1957,Z5454,Z1957,Z1957⟩,⟨Z2742,Z6440,Z2742,Z2742⟩⟩,⟨⟨Z455,Z3800,Z455,Z455⟩,⟨Z1341,(R (R Z4821 u8 8) u72 72),Z1341,Z1341⟩,⟨(R u106 Z2187 106),Z5676,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u24 Z2856 24),Z6660,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z715,(R (R Z4035 u8 8) u72 72),Z715,Z715⟩,⟨(R u93 Z1494 93),Z5101,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6034,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3038,(R Z6873 u64 64),Z3038,Z3038⟩⟩,⟨⟨Z968,Z4350,Z968,Z968⟩,⟨(R Z1737 u42 42),Z5309,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2525 49),Z6218,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u124 Z3301 124),Z7285,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3337,(R Z7490 u92 92),(R u65 Z28 65)⟩,⟨Z998,Z4450,Z998,Z998⟩,⟨Z1832,Z5341,Z1832,Z1832⟩,⟨(R u49 Z2576 49),Z6278,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z255,Z3619,(R Z7753 u64 64),Z255⟩,⟨Z1193,(R (R Z4766 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u103 (R u99 Z2016 99) 103),Z5523,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨Z2775,(R (R Z6532 u64 64) u92 92),Z2775,Z2775⟩⟩,⟨⟨Z524,Z3861,Z524,Z524⟩,⟨Z1382,(R (R Z4848 u8 8) u72 72),Z1382,Z1382⟩,⟨Z2247,Z5775,Z2247,Z2247⟩,⟨(R u113 Z2921 113),(R Z6712 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4186,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1530 93),Z5163,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6094,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u124 (R Z3104 u92 92) 124),Z7009,(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3432,Z7543,(R u65 Z63 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z4511,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u99 Z1854 99),Z5373,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2628,Z6376,Z2628,Z2628⟩⟩,⟨⟨(R Z297 u72 72),Z3716,Z7809,(R Z297 u72 72)⟩,⟨(R u24 Z1219 24),(R (R Z4785 u8 8) u72 72),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2067,Z5575,Z2067,Z2067⟩,⟨Z2805,(R Z6568 u64 64),Z2805,Z2805⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z3978 u8 8) u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1412,(R (R Z4872 u8 8) u72 72),Z1412,Z1412⟩,⟨(R u45 Z2312 45),Z5964,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z2976 124),Z6800,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z906,Z4246,Z906,Z906⟩,⟨(R u29 Z1567 29),Z5229,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u80 Z2480 80),Z6144,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3195,(R Z7169 u64 64),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3493,(R Z7622 u64 64),(R u65 Z115 65)⟩,⟨(R u93 Z1088 93),Z4575,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1924,Z5425,Z1924,Z1924⟩,⟨(R u124 Z2674 124),Z6412,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z406,Z3764,Z7846,Z406⟩,⟨Z1307,(R (R Z4804 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u106 Z2171 106),Z5619,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u103 Z2832 103),Z6632,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4007 u8 8) u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1477 29),Z5064,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2329,Z6008,Z2329,Z2329⟩,⟨Z3017,Z6841,Z3017,Z3017⟩⟩,⟨⟨Z934,Z4313,Z934,Z934⟩,⟨(R (R Z1629 u16 16) u64 64),Z5259,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2508 113),(R Z6190 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3261,Z7249,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3560,(R Z7718 u92 92),(R (R Z188 u72 72) u76 76)⟩,⟨(R Z1142 u88 88),Z4715,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1966,Z5464,Z1966,Z1966⟩,⟨Z2750,(R Z6448 u64 64),Z2750,Z2750⟩⟩,⟨⟨(R u12 Z471 12),Z3816,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R Z1354 u92 92),(R (R Z4826 u8 8) u72 72),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2211 u35 35),Z5707,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z2869,(R Z6672 u64 64),Z2869,Z2869⟩⟩,⟨⟨Z742,(R (R Z4047 u8 8) u72 72),Z742,Z742⟩,⟨(R u93 Z1498 93),Z5106,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2365 109),Z6050,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3045,(R Z6882 u64 64),Z3045,Z3045⟩⟩,⟨⟨Z979,Z4366,Z979,Z979⟩,⟨(R u106 Z1753 106),Z5316,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2529 49),Z6238,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3305,(R Z7343 u92 92),Z3305,Z3305⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38715 ok38715)
