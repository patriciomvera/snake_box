import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s36068 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195235) (lf 738667307924226060) (lf 57349)) (node (lf 127005875314855) (lf 8265006121918684200988) (lf 127005875314855) (lf 127005875314855)) (node (lf 126457193447558) (lf 1008901980485648430) (lf 126457193447558) (lf 126457193447558)) (node (lf 15906726059) (lf 1071941932593037320) (lf 15906726059) (lf 15906726059))) (node (node (lf 1122313) (lf 878296495940796446) (lf 1062930883168043028) (lf 1122313)) (node (lf 131403384938639) (lf 8264952079822667284510) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712209) (lf 1080980470881746996) (lf 1712209) (lf 1712209)) (node (lf 13724904574675183108148) (lf 81372115238932) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 46731190509587) (lf 131953073610798) (lf 936856480001851440) (lf 46731190509587)) (node (lf 135802102669463) (lf 954862088324022324) (lf 135802102669463) (lf 135802102669463)) (node (lf 1007711) (lf 9371864829330008408128) (lf 1007711) (lf 1007711)) (node (lf 2089087) (lf 1098969578946330662) (lf 2089087) (lf 2089087))) (node (node (lf 85837127663780156267462668) (lf 1008923975214694486) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685058205) (lf 1080969475228434476) (lf 12685058205) (lf 12685058205)) (node (lf 876645) (lf 9372081008709192351820) (lf 876645) (lf 876645)) (node (lf 3309863) (lf 1130538760359821392) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335435) (lf 3277173) (lf 6051198666989325418510) (lf 1335435)) (node (lf 92919873962120) (lf 9371864809538799108124) (lf 92919873962120) (lf 92919873962120)) (node (lf 7047028805) (lf 9371900848231422787630) (lf 7047028805) (lf 7047028805)) (node (lf 139104396091597) (lf 85221546786828) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9887797112474035109892) (lf 95668787241006) (lf 7674584207470803320854) (lf 9887797112474035109892)) (node (lf 12148170899) (lf 9371810767442782191646) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 1080969475899523126) (lf 14430134419) (lf 14430134419)) (node (lf 9298262528114529304756) (lf 1130534358286712852) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 7822230220957683957892) (lf 864791194952532022) (lf 936849884542795832) (lf 7822230220957683957892)) (node (lf 4362543157) (lf 11274928200) (lf 4362543157) (lf 4362543157)) (node (lf 1663131) (lf 1080987068756918336) (lf 1663131) (lf 1663131)) (node (lf 211114554818624) (lf 129752774836272) (lf 211114554818624) (lf 211114554818624))) (node (node (lf 14966841503) (lf 711654507863588892) (lf 14966841503) (lf 14966841503)) (node (lf 8523341855) (lf 9298077842039919706156) (lf 8523341855) (lf 8523341855)) (node (lf 1990891) (lf 1080981572540874836) (lf 1990891) (lf 1990891)) (node (lf 3391797) (lf 1130538762373087342) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000343173) (lf 3359103) (lf 738668411193950222) (lf 10000343173)) (node (lf 26941055082509) (lf 9298167905236374257692) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162573) (lf 1080963978207084596) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203907735787) (lf 698139315632504846) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9961593105863866925062) (lf 16107503779) (lf 936831192845123606) (lf 9961593105863866925062)) (node (lf 93091568025198314593337364) (lf 1144001175227056158) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098995421161226388) (lf 954863182198456374) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577650871) (lf 1062934734277804054) (lf 16577650871) (lf 16577650871))) (node (node (lf 118209782210711) (lf 1135012670153392192) (lf 1071971067906293840) (lf 118209782210711)) (node (lf 1548467) (lf 131955623788628) (lf 1548467) (lf 1548467)) (node (lf 15101304989) (lf 139646433083464) (lf 15101304989) (lf 15101304989)) (node (lf 3326217) (lf 1130533261190987832) (lf 3326217) (lf 3326217))) (node (node (lf 1368227) (lf 6715389547731715719196) (lf 1368227) (lf 1368227)) (node (lf 12953575609) (lf 9298167914032467279916) (lf 12953575609) (lf 12953575609)) (node (lf 15906676933) (lf 1144046261780856928) (lf 15906676933) (lf 15906676933)) (node (lf 3408193) (lf 882780298319101960) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617368583) (lf 810737553593761820) (lf 6789077440436839301140) (lf 2617368583)) (node (lf 26941189349415) (lf 6641602572536254922782) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854109071898132620) (lf 1135006070465953844) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175186128) (lf 1130517865209397262) (lf 16175186128) (lf 16175186128))) (node (node (lf 1155209) (lf 1008900885470511148) (lf 8707755005684329529380) (lf 1155209)) (node (lf 9002839869819446395028) (lf 783720904437121068) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553951382) (lf 9371954895824997842998) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1007731) (lf 1062939682415673380) (lf 1007731) (lf 1007731))) (node (node (lf 466965) (lf 138549404860488) (lf 466965) (lf 466965)) (node (lf 4362575925) (lf 7084360466799689891884) (lf 4362575925) (lf 4362575925)) (node (lf 8523604047) (lf 1008918473160114252) (lf 8523604047) (lf 8523604047)) (node (lf 3359007) (lf 936857584546742342) (lf 3359007) (lf 3359007))) (node (node (lf 125905692565637) (lf 9297942725255005323292) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111747289221) (lf 7822239238048180518958) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911047) (lf 747682759421771784) (lf 16040911047) (lf 16040911047)) (node (lf 3539277) (lf 8781541966586139164680) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 155659) (lf 3228009) (lf 891789696731316236) (lf 155659)) (node (lf 127005338427527) (lf 918820090991411228) (lf 127005338427527) (lf 127005338427527)) (node (lf 4899528773) (lf 918829986730311726) (lf 4899528773) (lf 4899528773)) (node (lf 1941613) (lf 1107970729612066824) (lf 1941613) (lf 1941613))) (node (node (lf 92368171745412) (lf 864780749256523806) (lf 9076626827968315326484) (lf 92368171745412)) (node (lf 1071961176664260750) (lf 819741998432305182) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1513262256791076936) (lf 9298122882434240004148) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 139104664576213) (lf 1130504671472320532) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 46732801187861) (lf 819754099167117364) (lf 108858631045168) (lf 46732801187861)) (node (lf 135802505322663) (lf 864791195288076342) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810643) (lf 131954280874048) (lf 1810643) (lf 1810643)) (node (lf 140204310388927) (lf 101165472088112) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14832345229) (lf 1135024766928781398) (lf 14832345229) (lf 14832345229)) (node (lf 16980091037) (lf 94563235069996) (lf 16980091037) (lf 16980091037)) (node (lf 843843) (lf 1135023662652096590) (lf 843843) (lf 843843)) (node (lf 3457325) (lf 138004682096744) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1089541) (lf 3309943) (lf 7674512145478718750734) (lf 1089541)) (node (lf 3154485291) (lf 131951864954908) (lf 3154485291) (lf 3154485291)) (node (lf 5436416009) (lf 9371909855430677545006) (lf 5436416009) (lf 5436416009)) (node (lf 139104127590573) (lf 882790748511567884) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11610988677) (lf 100066832859171) (lf 8781397859094644441110) (lf 11610988677)) (node (lf 16308920467) (lf 131951999123486) (lf 16308920467) (lf 16308920467)) (node (lf 64327135158341) (lf 100060793208886) (lf 64327135158341) (lf 64327135158341)) (node (lf 13798732086116386390102) (lf 1130494776001740822) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 3691175955) (lf 954863187500105782) (lf 8781541999571487998020) (lf 3691175955)) (node (lf 106115288719529) (lf 16107503688) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510321741) (lf 1144046259633373248) (lf 6510321741) (lf 6510321741)) (node (lf 3219847) (lf 138005084799024) (lf 3219847) (lf 3219847))) (node (node (lf 1581215) (lf 1080950782456741916) (lf 1581215) (lf 1581215)) (node (lf 17114341567) (lf 131952938696748) (lf 17114341567) (lf 17114341567)) (node (lf 8929278100447367282850) (lf 9298167936022699835476) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408183) (lf 639585920856735752) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074117765) (lf 3473791) (lf 828740400520232974) (lf 11074117765)) (node (lf 59926403915789) (lf 9372080982320913285148) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947084) (lf 7527136372163099492404) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203907735727) (lf 738675560569667598) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10671480967) (lf 783720904101576748) (lf 7305658340891777351716) (lf 10671480967)) (node (lf 99517816152213) (lf 9298113863140357341214) (lf 99517816152213) (lf 99517816152213)) (node (lf 7986667591) (lf 1135007169977630774) (lf 7986667591) (lf 7986667591)) (node (lf 140204310323383) (lf 1130538756467507222) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 963870386419851410) (lf 112155286896675) (lf 1108015258624950376) (lf 963870386419851410)) (node (lf 1564851) (lf 1144031964371599446) (lf 1564851) (lf 1564851)) (node (lf 16980353229) (lf 1135023662652096584) (lf 16980353229) (lf 16980353229)) (node (lf 3293453) (lf 1130512371275055172) (lf 3293453) (lf 3293453))) (node (node (lf 29140078338053) (lf 7895981168451274506268) (lf 29140078338053) (lf 29140078338053)) (node (lf 581699) (lf 9372080991117006307372) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 85221547401228) (lf 15369543845) (lf 15369543845)) (node (lf 3195205) (lf 1098953083654111240) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4765048839) (lf 107212853280796) (lf 675621314945531924) (lf 4765048839)) (node (lf 61026184060967) (lf 1080958479172468766) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535523139599) (lf 8265060178308352278580) (lf 44535523139599) (lf 44535523139599)) (node (lf 7852679251) (lf 1071941932995690510) (lf 7852679251) (lf 7852679251))) (node (node (lf 1204243) (lf 810743601377476654) (lf 8781587017975575740452) (lf 1204243)) (node (lf 31339772698647) (lf 963864889532268588) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510272597) (lf 105558351347776) (lf 6510272597) (lf 6510272597)) (node (lf 2056435) (lf 1130504672680280102) (lf 2056435) (lf 2056435))) (node (node (lf 237595) (lf 954875282128011340) (lf 237595) (lf 237595)) (node (lf 4094074925) (lf 8264952087519248678956) (lf 4094074925) (lf 4094074925)) (node (lf 17114603743) (lf 1080980472492359756) (lf 17114603743) (lf 17114603743)) (node (lf 3490079) (lf 1062958374113345606) (lf 3490079) (lf 3490079))) (node (node (lf 8412490009117514285188) (lf 7896017197248293535772) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026937276495052932) (lf 9297978763947629002798) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15503777959) (lf 828747552714588168) (lf 15503777959) (lf 15503777959)) (node (lf 3539279) (lf 9076861008551869251592) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1204357) (lf 3195245) (lf 882782499758440460) (lf 1204357)) (node (lf 8486322021408760414342) (lf 131951864905756) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729796874311) (lf 1080976072432517166) (lf 57729796874311) (lf 57729796874311)) (node (lf 132507057873101) (lf 698139315498287116) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9597722763) (lf 918823944785068062) (lf 8781532965983954173972) (lf 9597722763)) (node (lf 1369129474381430828) (lf 9297978755151535980574) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16174948557) (lf 9371954894725486215220) (lf 16174948557) (lf 16174948557)) (node (lf 16980549813) (lf 1130512368053829652) (lf 16980549813) (lf 16980549813))) (node (node (lf 99516339626117) (lf 918833290969448500) (lf 1062963868517138480) (lf 99516339626117)) (node (lf 9076653869361651925142) (lf 105564391145536) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827027) (lf 8265096213702441074752) (lf 1827027) (lf 1827027)) (node (lf 1148555359906676926) (lf 138001863180336) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10551960965571011592206) (lf 1135030262339436640) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592303) (lf 131952938647596) (lf 4362592303) (lf 4362592303)) (node (lf 1925349) (lf 1144031961552699470) (lf 1925349) (lf 1925349)) (node (lf 3522863) (lf 138005219033192) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 675618012652552206) (lf 4630585349)) (node (lf 11745452171) (lf 8265096193911231774748) (lf 11745452171) (lf 11745452171)) (node (lf 15772262603) (lf 1135039059170656302) (lf 15772262603) (lf 15772262603)) (node (lf 8855504637150434525356) (lf 85221547245580) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13758734477) (lf 11274879011) (lf 82470351798294) (lf 13758734477)) (node (lf 31339638579221) (lf 8265060166213724373022) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470319301) (lf 131953609736246) (lf 134704470319301) (lf 134704470319301)) (node (lf 17114783987) (lf 882790749182656534) (lf 17114783987) (lf 17114783987))) (node (node (lf 30238650327059) (lf 1135007172595253302) (lf 1062957271447568452) (lf 30238650327059)) (node (lf 12953526453) (lf 131955086917708) (lf 12953526453) (lf 12953526453)) (node (lf 8389369941) (lf 1008918473160097864) (lf 8389369941) (lf 8389369941)) (node (lf 3350935) (lf 1130511270958104632) (lf 3350935) (lf 3350935))) (node (node (lf 1843357) (lf 92369446305820) (lf 1843357) (lf 1843357)) (node (lf 12819226783) (lf 1080980470344876076) (lf 12819226783) (lf 12819226783)) (node (lf 7047258181) (lf 9372081013107238862932) (lf 7047258181) (lf 7047258181)) (node (lf 3391803) (lf 7231790284410349322248) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221798021) (lf 3342721) (lf 7674728318260832927758) (lf 13221798021)) (node (lf 90673421238057828838834188) (lf 92369580523550) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130305886871693) (lf 1080969475765305396) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080995317913796782) (lf 137998239137806) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 96217938911367) (lf 864785697394393132) (lf 936838887815643172) (lf 96217938911367)) (node (lf 134702591025317) (lf 9298122870339612098590) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116164807) (lf 1080980471015964726) (lf 135804116164807) (lf 135804116164807)) (node (lf 2015476) (lf 882795697320525860) (lf 2015476) (lf 2015476))) (node (node (lf 1543675913) (lf 13086867528) (lf 1543675913) (lf 1543675913)) (node (lf 1466539) (lf 138554572603516) (lf 1466539) (lf 1466539)) (node (lf 1826911) (lf 1135024762163740744) (lf 1826911) (lf 1826911)) (node (lf 3408153) (lf 138001863475268) (lf 3408153) (lf 3408153))) (node (node (lf 99517413531813) (lf 9371720694350722990108) (lf 99517413531813) (lf 99517413531813)) (node (lf 1728707) (lf 7896017207143898185774) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 698134917183275016) (lf 7047274567) (lf 7047274567)) (node (lf 3162439) (lf 7305793433487435923464) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355786375) (lf 963859940924637212) (lf 6789140490831622602772) (lf 13355786375)) (node (lf 34637770711055) (lf 7822203200455068467230) (lf 34637770711055) (lf 34637770711055)) (node (lf 61028331806735) (lf 954862082686828596) (lf 61028331806735) (lf 61028331806735)) (node (lf 16443662547) (lf 1130538755930636302) (lf 16443662547) (lf 16443662547))) (node (node (lf 10134659219) (lf 95668450951214) (lf 1062940778772693030) (lf 10134659219)) (node (lf 65424633159703) (lf 918829992770109486) (lf 65424633159703) (lf 65424633159703)) (node (lf 712777) (lf 131954280824896) (lf 712777) (lf 712777)) (node (lf 8389566525) (lf 1130512369261789222) (lf 8389566525) (lf 8389566525))) (node (node (lf 1269907) (lf 1144026466477916236) (lf 1269907) (lf 1269907)) (node (lf 8389107757) (lf 819749695013699628) (lf 8389107757) (lf 8389107757)) (node (lf 17114587295) (lf 1080981572004003916) (lf 17114587295) (lf 17114587295)) (node (lf 3227941) (lf 1130538759688732742) (lf 3227941) (lf 3227941))) (node (node (lf 10846928735012479320070) (lf 819740898920677404) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217821735768226848834) (lf 7896071250339426730030) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1621353597059760200) (lf 891797947497889800) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3359067) (lf 639588119879991308) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 936825695286984716) (lf 1204359)) (node (lf 101716168335497) (lf 7896125283639350624284) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259986953) (lf 7896161322331974303790) (lf 57729259986953) (lf 57729259986953)) (node (lf 130307900154029) (lf 1130485979237498892) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1155085) (lf 131952335372318) (lf 9076861015148939018260) (lf 1155085)) (node (lf 1466419) (lf 7896071241543333707806) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 864791188845625398) (lf 14430150867) (lf 14430150867)) (node (lf 139104664461525) (lf 137998642249748) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 810733704834072708) (lf 1008905283517022260) (lf 7305793459875714990136) (lf 810733704834072708)) (node (lf 1515577) (lf 1008911880922333248) (lf 1515577) (lf 1515577)) (node (lf 1728715) (lf 8265105220901695832128) (lf 1728715) (lf 1728715)) (node (lf 8523620417) (lf 114359611818032) (lf 8523620417) (lf 8523620417))) (node (node (lf 10671546511) (lf 1144052854756982908) (lf 10671546511) (lf 10671546511)) (node (lf 4228309023) (lf 7822338316140471222316) (lf 4228309023) (lf 4228309023)) (node (lf 1925351) (lf 138554572243022) (lf 1925351) (lf 1925351)) (node (lf 3309873) (lf 1108015261108060268) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483200005) (lf 3441021) (lf 6789140487533087719438) (lf 2483200005)) (node (lf 26941055131685) (lf 1080981568782778396) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 7527091336166825705524) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 1130534357749841932) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 13087604814) (lf 7674728322658879438870) (lf 1171471)) (node (lf 64325524299797) (lf 963857187447881758) (lf 64325524299797) (lf 64325524299797)) (node (lf 134704470204565) (lf 8265060179407863906358) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783959) (lf 936833944711200790) (lf 17114783959) (lf 17114783959))) (node (node (lf 118208171532435) (lf 954868685058244672) (lf 8781587036667273412678) (lf 118208171532435)) (node (lf 516147) (lf 16107503694) (lf 516147) (lf 516147)) (node (lf 8389369885) (lf 116553870327880) (lf 8389369885) (lf 8389369885)) (node (lf 3178761) (lf 1130517868027969592) (lf 3178761) (lf 3178761))) (node (node (lf 303139) (lf 131952670900252) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 1080981569856520236) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 1135039061855010902) (lf 7852564549) (lf 7852564549)) (node (lf 3522875) (lf 675614714117668872) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1543577607) (lf 107213659275292) (lf 936826794798612494) (lf 1543577607)) (node (lf 1062944631225090188) (lf 963862689837924382) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886822541) (lf 954862082686779444) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192107217) (lf 1130511268139532302) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14026924173) (lf 918841537910636588) (lf 7305793448880598712356) (lf 14026924173)) (node (lf 134702322458773) (lf 9371954882630858309662) (lf 134702322458773) (lf 134702322458773)) (node (lf 122609976533143) (lf 9298122883533751631926) (lf 122609976533143) (lf 122609976533143)) (node (lf 2015416) (lf 1130512369127571492) (lf 2015416) (lf 2015416))) (node (node (lf 188425) (lf 117660831105096) (lf 188425) (lf 188425)) (node (lf 2056363) (lf 783720898397323308) (lf 2056363) (lf 2056363)) (node (lf 6510338079) (lf 1144037459110920264) (lf 6510338079) (lf 6510338079)) (node (lf 3440925) (lf 1098986071620747332) (lf 3440925) (lf 3440925))) (node (node (lf 125906229469349) (lf 7822203199355556839452) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681079912863791333380) (lf 9371756733043346669614) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798663) (lf 666607519896076296) (lf 7986798663) (lf 7986798663)) (node (lf 3342663) (lf 8781532959386884407304) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208417415) (lf 1144003926019784732) (lf 6789149498030877360148) (lf 11208417415)) (node (lf 91277957943850287122169870) (lf 9371729702649489375262) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644900102929465414) (lf 1135006070466002996) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9224480056519836713138) (lf 738675560972320788) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161207443) (lf 107214061289518) (lf 891803992664358950) (lf 14161207443)) (node (lf 93696104703966975552176150) (lf 131953073651758) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 794697) (lf 7896125303430559924288) (lf 794697) (lf 794697)) (node (lf 1139548161054703804) (lf 137999850209318) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 51129237020685) (lf 1008922875703066708) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953559213) (lf 864785691287486508) (lf 12953559213) (lf 12953559213)) (node (lf 15101321425) (lf 9298167931624653324364) (lf 15101321425) (lf 15101321425)) (node (lf 3162407) (lf 1071971070926241872) (lf 3162407) (lf 3162407))) (node (node (lf 100617059377319) (lf 9371765730346996776988) (lf 100617059377319) (lf 100617059377319)) (node (lf 98531217821735768159698950) (lf 9371810776238875213870) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449976939) (lf 85221278810120) (lf 7449976939) (lf 7449976939)) (node (lf 3539291) (lf 7674512144379207122956) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 90117) (lf 3342691) (lf 6789140486433576091660) (lf 90117)) (node (lf 127004935774343) (lf 1080969474154692636) (lf 127004935774343) (lf 127004935774343)) (node (lf 1035945575395639430) (lf 131953072865326) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943819) (lf 1130534357481406472) (lf 16040943819) (lf 16040943819))) (node (node (lf 1188989884648439812) (lf 783715955963707422) (lf 1071938082557001748) (lf 1188989884648439812)) (node (lf 855780147877691534) (lf 1080962877219045406) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 44535523156041) (lf 9371900851529957670964) (lf 44535523156041) (lf 44535523156041)) (node (lf 16980549875) (lf 137998641790996) (lf 16980549875) (lf 16980549875))) (node (node (lf 3557007381) (lf 1135002774548742190) (lf 107759119401008) (lf 3557007381)) (node (lf 100617327796375) (lf 963869287578779700) (lf 100617327796375) (lf 100617327796375)) (node (lf 1007691) (lf 954868679756595264) (lf 1007691) (lf 1007691)) (node (lf 8523800687) (lf 1130537658029604902) (lf 8523800687) (lf 8523800687))) (node (node (lf 10537312397) (lf 131955757965398) (lf 10537312397) (lf 10537312397)) (node (lf 16980091061) (lf 9298023798844391161900) (lf 16980091061) (lf 16980091061)) (node (lf 942181) (lf 963886874261880910) (lf 942181) (lf 942181)) (node (lf 3326247) (lf 129752774836328) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335443) (lf 3309941) (lf 666610813397794830) (lf 1335443)) (node (lf 101166412513416) (lf 954848888547295260) (lf 101166412513416) (lf 101166412513416)) (node (lf 4899512329) (lf 8265105211006091182126) (lf 4899512329) (lf 4899512329)) (node (lf 139104396091565) (lf 137998104920076) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9887797121270128132100) (lf 107214062026798) (lf 738672809240461334) (lf 9887797121270128132100)) (node (lf 16308936883) (lf 954849988058873886) (lf 16308936883) (lf 16308936883)) (node (lf 16309182611) (lf 9298023804341949300790) (lf 16309182611) (lf 16309182611)) (node (lf 2023543) (lf 1130538756333289492) (lf 2023543) (lf 2023543))) (node (node (lf 954862087519248516) (lf 100066497462326) (lf 9076861034940148318264) (lf 954862087519248516)) (node (lf 106115288719541) (lf 116559507521608) (lf 106115288719541) (lf 106115288719541)) (node (lf 9224371956932425629850) (lf 9298167925027583557696) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162371) (lf 130852286480432) (lf 3162371) (lf 3162371))) (node (node (lf 8191210140077751713934) (lf 7822131141761518780444) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575607) (lf 9371864818334892130348) (lf 12953575607) (lf 12953575607)) (node (lf 1925315) (lf 9298122900026426048596) (lf 1925315) (lf 1925315)) (node (lf 3424565) (lf 7305541231908302716936) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074084997) (lf 3383707) (lf 8707601871202370748430) (lf 11074084997)) (node (lf 59926672416805) (lf 9371954881531346681884) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928551661581) (lf 9297978767246163886132) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192090799) (lf 666610818430959630) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9961593105864873598982) (lf 16107724968) (lf 9076861016248450646038) (lf 9961593105864873598982)) (node (lf 93091568007182266614972436) (lf 7896161313535881281566) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9003002017000365523092) (lf 963870381587415094) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310421719) (lf 1071941933532561430) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 118209782145159) (lf 1135014321366990912) (lf 1098992666073170000) (lf 118209782145159)) (node (lf 1548459) (lf 1008923975550238806) (lf 1548459) (lf 1548459)) (node (lf 14832804045) (lf 963886874261880904) (lf 14832804045) (lf 14832804045)) (node (lf 3178765) (lf 1130534360702631992) (lf 3178765) (lf 3178765))) (node (node (lf 1400995) (lf 7084324429206577840156) (lf 1400995) (lf 1400995)) (node (lf 12953559225) (lf 9371954890327439704108) (lf 12953559225) (lf 12953559225)) (node (lf 15906676901) (lf 9372081019704308629600) (lf 15906676901) (lf 15906676901)) (node (lf 3440961) (lf 891787497708060680) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4764852231) (lf 819744752848519196) (lf 7231799298206673846292) (lf 4764852231)) (node (lf 26941189349391) (lf 7822194193255813709854) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854107422429315212) (lf 1144013269854912564) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175169744) (lf 85221681463310) (lf 16175169744) (lf 16175169744))) (node (node (lf 1712269) (lf 131952939393068) (lf 9076689887159191650340) (lf 1712269)) (node (lf 9002857884217955877012) (lf 94569274867756) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108003719927611542) (lf 1135039059707527222) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1007723) (lf 1071946881670430756) (lf 1007723) (lf 1007723))) (node (node (lf 466953) (lf 138551552344136) (lf 466953) (lf 466953)) (node (lf 4362575917) (lf 810742495758942252) (lf 4362575917) (lf 4362575917)) (node (lf 6375989279) (lf 131955086180428) (lf 6375989279) (lf 6375989279)) (node (lf 3408159) (lf 1130517868967493702) (lf 3408159) (lf 3408159))) (node (node (lf 125906229436549) (lf 9371729701549977747484) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026937276964839618) (lf 7896026214343152943150) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16040911015) (lf 1130494775062216712) (lf 16040911015) (lf 16040911015)) (node (lf 3359055) (lf 936823496263729160) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 936825693676109836) (lf 77978150488493595035746308)) (node (lf 6715398561535624495238) (lf 954848888547246108) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729259987013) (lf 7822338317239982850094) (lf 57729259987013) (lf 57729259987013)) (node (lf 68726792233005) (lf 1130538755527983112) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1138699) (lf 86866250719262) (lf 7305793440084505690132) (lf 1138699)) (node (lf 1071961176664227982) (lf 7822239229252087496734) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1513262256791060552) (lf 9371909858729212428340) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 139104664576181) (lf 882790749048438804) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99516339626131) (lf 864790095440904244) (lf 1062958370958917680) (lf 99516339626131)) (node (lf 135801968320663) (lf 963870387090407478) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810635) (lf 1135012667535769664) (lf 1810635) (lf 1810635)) (node (lf 1148555360443678942) (lf 101163324604464) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 8117414155484147122316) (lf 1144031964036055126) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9298023808193998979228) (lf 954857684640268332) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 843811) (lf 1008923970718318670) (lf 843811) (lf 843811)) (node (lf 3359023) (lf 134150821412968) (lf 3359023) (lf 3359023)))) (node (node (node (lf 872488965) (lf 3342711) (lf 666610817155891214) (lf 872488965)) (node (lf 11745468587) (lf 1134992876326469660) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874249) (lf 1080987067548958766) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104127393965) (lf 891797947766325260) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13758472325) (lf 100066833752118) (lf 828744798566744086) (lf 13758472325)) (node (lf 8929043885775664726162) (lf 1134993975838048286) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7852433477) (lf 954863182198407222) (lf 7852433477) (lf 7852433477)) (node (lf 13798732086116386258998) (lf 85222217875478) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 3691241495) (lf 963870386754863158) (lf 936856481612562500) (lf 3691241495)) (node (lf 12953526455) (lf 138549740404808) (lf 12953526455) (lf 12953526455)) (node (lf 8389402717) (lf 9372081002112122585152) (lf 8389402717) (lf 8389402717)) (node (lf 3293443) (lf 135250333057072) (lf 3293443) (lf 3293443))) (node (node (lf 1843359) (lf 9297870667660967264284) (lf 1843359) (lf 1843359)) (node (lf 12819292335) (lf 1135001672419491884) (lf 12819292335) (lf 12819292335)) (node (lf 1876069) (lf 9371954912317672259668) (lf 1876069) (lf 1876069)) (node (lf 3424567) (lf 5534689829625983565832) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221601413) (lf 3506559) (lf 891790796242944014) (lf 13221601413)) (node (lf 90671650296583557193433100) (lf 774711505488019486) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344827939107644646129676) (lf 7822284277342989189172) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 140203773485231) (lf 747682759824424974) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11745222791) (lf 878297596391964716) (lf 7674593222366639472676) (lf 11745222791)) (node (lf 134702322573461) (lf 9371900839435329765406) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839052823) (lf 1144014369366589494) (lf 5839052823) (lf 5839052823)) (node (lf 140204310192311) (lf 747687708499165220) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 963870385950048390) (lf 112161125400648) (lf 9076870070726705397868) (lf 963870385950048390)) (node (lf 1564843) (lf 131956429095008) (lf 1564843) (lf 1564843)) (node (lf 14832738461) (lf 1144030862041055304) (lf 14832738461) (lf 14832738461)) (node (lf 3162383) (lf 936856485035114564) (lf 3162383) (lf 3162383))) (node (node (lf 10773348923200854310916) (lf 8264916049926136627228) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1614019) (lf 7084360467899201519662) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 90170356359204) (lf 1892455) (lf 1892455)) (node (lf 3227973) (lf 7231952413996934955016) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9597689991) (lf 918823944650850332) (lf 9002686729286012026900) (lf 9597689991)) (node (lf 61026184060943) (lf 9297933719155262193694) (lf 61026184060943) (lf 61026184060943)) (node (lf 61028331806791) (lf 1080976072835170356) (lf 61028331806791) (lf 61028331806791)) (node (lf 7852679219) (lf 1130534357884059662) (lf 7852679219) (lf 7852679219))) (node (node (lf 1543675923) (lf 819750800632234030) (lf 9002947946860493013028) (lf 1543675923)) (node (lf 65424767508519) (lf 1008900885806055468) (lf 65424767508519) (lf 65424767508519)) (node (lf 712789) (lf 954868679756546112) (lf 712789) (lf 712789)) (node (lf 2056427) (lf 882796796832153638) (lf 2056427) (lf 2056427))) (node (node (lf 253979) (lf 1008918477656555596) (lf 253979) (lf 253979)) (node (lf 4094074909) (lf 1080962878158569516) (lf 4094074909) (lf 4094074909)) (node (lf 15101321375) (lf 9298113888429124780108) (lf 15101321375) (lf 15101321375)) (node (lf 3522847) (lf 1071965573368102982) (lf 3522847) (lf 3522847))) (node (node (lf 8412526037914533249156) (lf 8264952078723155656732) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670172895966150788) (lf 9371765740242601426990) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1108016365720617126) (lf 1130504670667014152) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3178833) (lf 5460875833932270125068) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1335429) (lf 3244397) (lf 7674737324360576057356) (lf 1335429)) (node (lf 8486322024707295297670) (lf 1134992876326420508) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453641) (lf 963865983540903982) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507057873069) (lf 666609718919331852) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11476770955) (lf 954852741804097566) (lf 7674737328758622568468) (lf 11476770955)) (node (lf 167129056133164) (lf 9371765731446508404766) (lf 167129056133164) (lf 167129056133164)) (node (lf 16175079633) (lf 1135039059573309492) (lf 16175079633) (lf 16175079633)) (node (lf 16443547861) (lf 936833944576983060) (lf 16443547861) (lf 16443547861))) (node (node (lf 117108525670533) (lf 98966985883700) (lf 129749620686896) (lf 117108525670533)) (node (lf 9076626847213796245654) (lf 105564391194688) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827019) (lf 1080980471687053376) (lf 1827019) (lf 1827019)) (node (lf 9408965512754617893054) (lf 108856349163547) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10551960982613777399830) (lf 1144037461594194016) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592287) (lf 1135001672419442732) (lf 4362592287) (lf 4362592287)) (node (lf 1990885) (lf 131956428505166) (lf 1990885) (lf 1990885)) (node (lf 3178801) (lf 1071986464089030764) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1409392645) (lf 3375485) (lf 8781325797102559870990) (lf 1409392645)) (node (lf 15772016811) (lf 1080980469271134236) (lf 15772016811) (lf 15772016811)) (node (lf 13758980235) (lf 1144046258425413678) (lf 13758980235) (lf 13758980235)) (node (lf 9298240007368015970476) (lf 137998105378828) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 95118293049477) (lf 11275624520) (lf 1071939182068629526) (lf 95118293049477)) (node (lf 64324987412517) (lf 1080976071358775326) (lf 64324987412517) (lf 64324987412517)) (node (lf 117112149942421) (lf 1135007169977581622) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880279) (lf 1130511268676403222) (lf 16577880279) (lf 16577880279))) (node (node (lf 47830836371475) (lf 1144014371850010678) (lf 1071964470836527172) (lf 47830836371475)) (node (lf 12416622761) (lf 1135019267558703180) (lf 12416622761) (lf 12416622761)) (node (lf 6241820701) (lf 131955086164040) (lf 6241820701) (lf 6241820701)) (node (lf 3482023) (lf 891813891691561016) (lf 3482023) (lf 3482023))) (node (node (lf 15101075613) (lf 954855490448949276) (lf 15101075613) (lf 15101075613)) (node (lf 17114325167) (lf 9298113870836938735660) (lf 17114325167) (lf 17114325167)) (node (lf 7047258149) (lf 1080987070233313366) (lf 7047258149) (lf 7047258149)) (node (lf 3440955) (lf 7674512142180183867400) (lf 3440955) (lf 3440955)))) (node (node (node (lf 7231862348606289805445) (lf 10939334723) (lf 882783599270068238) (lf 7231862348606289805445)) (node (lf 130303739076749) (lf 918826693564137502) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 9298023803242437673012) (lf 130306155323589) (lf 130306155323589)) (node (lf 1144046262788374702) (lf 828747553117241358) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 783713206178758790) (lf 94568939323436) (lf 7305739405685070168100) (lf 783713206178758790)) (node (lf 134702591025301) (lf 9371909846634584522782) (lf 134702591025301) (lf 134702591025301)) (node (lf 118211661586583) (lf 9371900852629469298742) (lf 118211661586583) (lf 118211661586583)) (node (lf 16510779576) (lf 891802890870751259) (lf 16510779576) (lf 16510779576))) (node (node (lf 3825393685) (lf 116559171977288) (lf 3825393685) (lf 3825393685)) (node (lf 1466523) (lf 139654084231294) (lf 1466523) (lf 1466523)) (node (lf 6510338135) (lf 1144031961552699464) (lf 6510338135) (lf 6510338135)) (node (lf 3424537) (lf 1062957274601717828) (lf 3424537) (lf 3424537))) (node (node (lf 95119098552453) (lf 7084333436405832597532) (lf 95119098552453) (lf 95119098552453)) (node (lf 1613893) (lf 8264952088618760306734) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 698136016694919176) (lf 7047274535) (lf 7047274535)) (node (lf 3211591) (lf 7674728314962298044424) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10134610055) (lf 1008895937198424092) (lf 7305649324896429572116) (lf 10134610055)) (node (lf 61026049777679) (lf 8264925058224903012382) (lf 61026049777679) (lf 61026049777679)) (node (lf 43435743043599) (lf 963869282075787316) (lf 43435743043599) (lf 43435743043599)) (node (lf 16443662515) (lf 698140415546802196) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013707411) (lf 918829992434565166) (lf 7674728331454972461094) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 95668786544686) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510256201) (lf 1135012667535720512) (lf 6510256201) (lf 6510256201)) (node (lf 114852565098911132447113276) (lf 936839992360697894) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1269899) (lf 117658683621454) (lf 1269899) (lf 1269899)) (node (lf 8389107741) (lf 8264961094718503436332) (lf 8389107741) (lf 8389107741)) (node (lf 1144037465621446814) (lf 9298122895628379537484) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3260709) (lf 114359612014672) (lf 3260709) (lf 3260709))) (node (node (lf 10847144912193109418018) (lf 7896026204447548293148) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 98530627489893313900199942) (lf 8265006131814288850990) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1621353597059760200) (lf 1130512367248523272) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3391835) (lf 6051198665889813790732) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 8707800028486463782924) (lf 1335431)) (node (lf 101716168319113) (lf 8265060165114212745244) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436416069) (lf 8265096203806836424750) (lf 5436416069) (lf 5436416069)) (node (lf 139104396091621) (lf 738675560435449868) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 24740957888523) (lf 1134996726899245086) (lf 6125057705276382412822) (lf 24740957888523)) (node (lf 3691421747) (lf 8265006123018195828766) (lf 3691421747) (lf 3691421747)) (node (lf 16309199059) (lf 7822284278442500816950) (lf 16309199059) (lf 16309199059)) (node (lf 139104664461493) (lf 1062934734143586324) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 954848892909928580) (lf 131953476263988) (lf 7674728341350577111096) (lf 954848892909928580)) (node (lf 35737953558581) (lf 131954281611328) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056403) (lf 1080981571198697536) (lf 2056403) (lf 2056403)) (node (lf 8389402689) (lf 138002668585008) (lf 8389402689) (lf 8389402689))) (node (node (lf 12819095703) (lf 1144052856904466556) (lf 12819095703) (lf 12819095703)) (node (lf 8523341879) (lf 7896125292435443646508) (lf 8523341879) (lf 8523341879)) (node (lf 1990887) (lf 139654083887182) (lf 1990887) (lf 1990887)) (node (lf 3326257) (lf 1130538762238869612) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4630683653) (lf 3473789) (lf 7231862345302922264590) (lf 4630683653)) (node (lf 26941055131661) (lf 9298122869240100470812) (lf 26941055131661) (lf 26941055131661)) (node (lf 42336231399437) (lf 7822239241346715402292) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438094895) (lf 1098963530625744908) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 43433863667727) (lf 116559508168788) (lf 7674737329858134196246) (lf 43433863667727)) (node (lf 64324987297813) (lf 1008893184392675358) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653364932) (lf 1080976072969388086) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17114783927) (lf 1130517865746268182) (lf 17114783927) (lf 17114783927))) (node (node (lf 118209782145171) (lf 963875884313002048) (lf 1062958370959196230) (lf 118209782145171)) (node (lf 417835) (lf 138549740404814) (lf 417835) (lf 417835)) (node (lf 15101305045) (lf 117653516173384) (lf 15101305045) (lf 15101305045)) (node (lf 3211529) (lf 101165472481336) (lf 3211529) (lf 3211529))) (node (node (lf 319523) (lf 1134999475544096796) (lf 319523) (lf 319523)) (node (lf 4362575921) (lf 9298122878036193493036) (lf 4362575921) (lf 4362575921)) (node (lf 7852564517) (lf 1144046261109768278) (lf 7852564517) (lf 7852564517)) (node (lf 3244349) (lf 6789077433839769534472) (lf 3244349) (lf 3244349)))) (node (node (node (lf 2617319431) (lf 774708756574732316) (lf 9076861011850404134926) (lf 2617319431)) (node (lf 1062952877763674252) (lf 1008898686111711262) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707854109071898132676) (lf 963869282075738164) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175186156) (lf 891797947900542990) (lf 16175186156) (lf 16175186156))) (node (node (lf 1171593) (lf 94568939372588) (lf 7674728330355460833316) (lf 1171593)) (node (lf 6936804533563976614036) (lf 1135039058096914462) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116066455) (lf 9371909859828724056118) (lf 135804116066455) (lf 135804116066455)) (node (lf 1999032) (lf 936838892849070116) (lf 1999032) (lf 1999032))) (node (node (lf 466967) (lf 123156241842248) (lf 466967) (lf 466967)) (node (lf 2056347) (lf 8264925065921484406828) (lf 2056347) (lf 2056347)) (node (lf 6376054863) (lf 138554572243016) (lf 6376054863) (lf 6376054863)) (node (lf 3473693) (lf 1130537660042870852) (lf 3473693) (lf 3473693))) (node (node (lf 125905424130181) (lf 7895990175650529263644) (lf 125905424130181) (lf 125905424130181)) (node (lf 97926681115941660810297348) (lf 7084369475098456277038) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798631) (lf 698140414741495816) (lf 7986798631) (lf 7986798631)) (node (lf 3375437) (lf 7674737322161552801800) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13355901063) (lf 92369916772382) (lf 828743699055116308) (lf 13355901063)) (node (lf 91277957943849737030778894) (lf 7084360459103108497438) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100948774286038799349235726) (lf 1144013269854961716) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2007157) (lf 747682760227078164) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 954858789453594670) (lf 936839988938145830) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 1135002774884286510) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778333) (lf 8265060184905422045248) (lf 778333) (lf 778333)) (node (lf 1139548161054572732) (lf 1062940781927301158) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10478020865789331144716) (lf 131955623747668) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953559197) (lf 7822284272944942678060) (lf 12953559197) (lf 12953559197)) (node (lf 15101305041) (lf 9371954907919625748556) (lf 15101305041) (lf 15101305041)) (node (lf 3211559) (lf 1130534362313244752) (lf 3211559) (lf 3211559))) (node (node (lf 96218610196615) (lf 864776895194464284) (lf 96218610196615) (lf 96218610196615)) (node (lf 127008023044231) (lf 95662746697774) (lf 127008023044231) (lf 127008023044231)) (node (lf 109412288176133265261412394) (lf 137997836943368) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3318163) (lf 666609717644263436) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3178857) (lf 7305649320498383061004) (lf 155653)) (node (lf 100617059360903) (lf 9298023790048298139676) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035945575395639430) (lf 1135002771931070510) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943787) (lf 1098963530357309448) (lf 16040943787) (lf 16040943787))) (node (node (lf 11342520455) (lf 810737553727979550) (lf 8781478922788425629716) (lf 11342520455)) (node (lf 1071961176664260774) (lf 9297969747952281223198) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53331750412365) (lf 8265105214304626065460) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443662549) (lf 828747553519894548) (lf 16443662549) (lf 16443662549))) (node (node (lf 5704491029) (lf 1135014320159031342) (lf 1062957271447273520) (lf 5704491029)) (node (lf 135801968418983) (lf 1008905283852566580) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608356753915930) (lf 963875879145553984) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 115457101795695841518534718) (lf 1107976778201088038) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12684861589) (lf 131955758227542) (lf 12684861589) (lf 12684861589)) (node (lf 12684992669) (lf 9371810775139363586092) (lf 12684992669) (lf 12684992669)) (node (lf 876647) (lf 1008922871206674510) (lf 876647) (lf 876647)) (node (lf 3375405) (lf 138004547862632) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597587) (lf 3252619) (lf 6789068429939049660430) (lf 1597587)) (node (lf 101166412497032) (lf 963856087936253980) (lf 101166412497032) (lf 101166412497032)) (node (lf 57729259970569) (lf 1080981569990737966) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507057627309) (lf 828747552983023628) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11610988683) (lf 98967322124340) (lf 8707601875600417259542) (lf 11610988683)) (node (lf 12282388627) (lf 963857187447832606) (lf 12282388627) (lf 12282388627)) (node (lf 8929188018558074372242) (lf 9371810780636921724982) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 65428660084791) (lf 738675561106538518) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1237015) (lf 918834390481076278) (lf 7674737355146901635140) (lf 1237015)) (node (lf 101717107974313) (lf 117659019165768) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810525) (lf 9371954901322555981888) (lf 1810525) (lf 1810525)) (node (lf 3187075) (lf 138004682096688) (lf 3187075) (lf 3187075))) (node (node (lf 1302685) (lf 7895918118056491204636) (lf 1302685) (lf 1302685)) (node (lf 12953575599) (lf 963864884029276204) (lf 12953575599) (lf 12953575599)) (node (lf 1925283) (lf 9371909876321398472788) (lf 1925283) (lf 1925283)) (node (lf 3506485) (lf 630578721601978376) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221568645) (lf 3408255) (lf 9002749776382260445198) (lf 13221568645)) (node (lf 33538393350157) (lf 1135039057962696732) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939109294114947140) (lf 9371765743541136310324) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203907735783) (lf 698140415144149006) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671480971) (lf 138549740724348) (lf 747687701318516772) (lf 10671480971)) (node (lf 93091568025198314593222676) (lf 8265096195010743402526) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1098999269653250196) (lf 1008906378532208694) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140204310421687) (lf 1130534358420930582) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 819742003734659206) (lf 1144019869408149568) (lf 1107999865462128720) (lf 819742003734659206)) (node (lf 1548443) (lf 131955758006358) (lf 1548443) (lf 1548443)) (node (lf 16980353237) (lf 1008922871206674504) (lf 16980353237) (lf 16980353237)) (node (lf 3195149) (lf 1130538758749208632) (lf 3195149) (lf 3195149))) (node (node (lf 1466531) (lf 7527046286976412385308) (lf 1466531) (lf 1466531)) (node (lf 106115624304824) (lf 1135039059036438572) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443547845) (lf 1144052859924365436) (lf 16443547845) (lf 16443547845)) (node (lf 3547567) (lf 74773770403848) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617434119) (lf 864780749122306076) (lf 7305586274501646270484) (lf 2617434119)) (node (lf 34637904994343) (lf 7895981169550786134046) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707854109071898083468) (lf 7822338320538517733428) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1990771) (lf 137998239596558) (lf 1990771) (lf 1990771))) (node (node (lf 1712265) (lf 1135001675037114412) (lf 936838889426518052) (lf 1712265)) (node (lf 9002857885867424645268) (lf 918828893258481708) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568553853078) (lf 1144046258962284598) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2072827) (lf 91269867372582) (lf 2072827) (lf 2072827))) (node (node (lf 1261038683465875464) (lf 139648916504648) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 4362575901) (lf 7527082324569524437036) (lf 4362575901) (lf 4362575901)) (node (lf 8523603999) (lf 7896161338824648720460) (lf 8523603999) (lf 8523603999)) (node (lf 3440927) (lf 108862053875782) (lf 3440927) (lf 3440927))) (node (node (lf 6641602578041397330052) (lf 7084360458003596869660) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 954875284410613892) (lf 8264961095818015064110) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16577781959) (lf 85221278351368) (lf 16577781959) (lf 16577781959)) (node (lf 3408207) (lf 1062924286098735112) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1106053) (lf 3342697) (lf 8707691942095406694412) (lf 1106053)) (node (lf 8486322024707362447522) (lf 963856087936204828) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 40136939708425) (lf 7896125293534955274286) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429720636300764741676) (lf 698136016963354636) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1006739467) (lf 89620801454110) (lf 7674728321559367811092) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 8264961087021922041886) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132506252353741) (lf 1080987067951611956) (lf 132506252353741) (lf 132506252353741)) (node (lf 16980549861) (lf 1130511268542185492) (lf 16980549861) (lf 16980549861))) (node (node (lf 117108525670547) (lf 98966985834548) (lf 1107994367903711280) (lf 117108525670547)) (node (lf 7010591510958326464662) (lf 1008906383364194358) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056413) (lf 1144019866924728384) (lf 2056413) (lf 2056413)) (node (lf 1148555360443678910) (lf 138001057775664) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1302559) (lf 131956429054048) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 963864884029227052) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 131955757334606) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457327) (lf 138005084799080) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 6051207674188580175886) (lf 1409359877)) (node (lf 11611234443) (lf 1144000075715428380) (lf 11611234443) (lf 11611234443)) (node (lf 7047028745) (lf 9298167915131978907694) (lf 7047028745) (lf 7047028745)) (node (lf 9298240007368016167116) (lf 1130512367516958732) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 11611119757) (lf 107214598897718) (lf 891795194289455126) (lf 11611119757)) (node (lf 1482805) (lf 1144001175227007006) (lf 1482805) (lf 1482805)) (node (lf 5704818709) (lf 963870381587365942) (lf 5704818709) (lf 5704818709)) (node (lf 13798700558169410289718) (lf 137998776008726) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 5838725143) (lf 1008906383028650038) (lf 8707800059272789360708) (lf 5838725143)) (node (lf 12416639145) (lf 139649252048968) (lf 12416639145) (lf 12416639145)) (node (lf 6510321693) (lf 112155421147208) (lf 6510321693) (lf 6510321693)) (node (lf 3318163) (lf 138005219033136) (lf 3318163) (lf 3318163))) (node (node (lf 15101075615) (lf 9371657643955939688476) (lf 15101075615) (lf 15101075615)) (node (lf 12819292319) (lf 1144008871808450604) (lf 12819292319) (lf 12819292319)) (node (lf 7315726437) (lf 1135039061720793172) (lf 7315726437) (lf 7315726437)) (node (lf 3506487) (lf 666607514862911496) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11074183301) (lf 3178881) (lf 1062927584633159694) (lf 11074183301)) (node (lf 90673421238059478307651620) (lf 783718704742776862) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130305886871749) (lf 7896071253637961613364) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203773452463) (lf 1130494775464869902) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11745353871) (lf 810742501865848876) (lf 747687705076613156) (lf 11745353871)) (node (lf 103916265447573) (lf 8265105202209998159902) (lf 103916265447573) (lf 103916265447573)) (node (lf 7986667543) (lf 7896161326730020814902) (lf 7986667543) (lf 7986667543)) (node (lf 9372058511608756486326) (lf 90170355744804) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 963870386419851398) (lf 112163272884296) (lf 9076897092324469669996) (lf 963870386419851398)) (node (lf 1564827) (lf 1135030262674980960) (lf 1564827) (lf 1564827)) (node (lf 16980353181) (lf 1008923970718318664) (lf 16980353181) (lf 16980353181)) (node (lf 3211535) (lf 1130517868833275972) (lf 3211535) (lf 3211535))) (node (node (lf 10773348927598900822020) (lf 1080958479038251036) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630403) (lf 810743595270570030) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 107762542403652) (lf 7449944167) (lf 7449944167)) (node (lf 3293509) (lf 7305739390291907379208) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10134560903) (lf 89620667285532) (lf 6125057704176870785044) (lf 10134560903)) (node (lf 25841409253391) (lf 9371720695450234617886) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523106831) (lf 9298077846437966217268) (lf 44535523106831) (lf 44535523106831)) (node (lf 7986896947) (lf 1098963530759962638) (lf 7986896947) (lf 7986896947))) (node (node (lf 3422724115) (lf 864786796906020910) (lf 9076734923155465437220) (lf 3422724115)) (node (lf 30239992635415) (lf 131952939434028) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510272585) (lf 963875879145504832) (lf 6510272585) (lf 6510272585)) (node (lf 2072701) (lf 1130511269750145062) (lf 2072701) (lf 2072701))) (node (node (lf 1286299) (lf 1008918479804039244) (lf 1286299) (lf 1286299)) (node (lf 8389107765) (lf 9297969755648862617644) (lf 8389107765) (lf 8389107765)) (node (lf 17114587351) (lf 9371900864724097204300) (lf 17114587351) (lf 17114587351)) (node (lf 3178789) (lf 1130534361642156102) (lf 3178789) (lf 3178789))) (node (node (lf 8412526040113556504708) (lf 1080962877084827676) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 864786790799114286) (lf 1630279) (lf 1630279)) (node (lf 1621353597059760200) (lf 882790748243132424) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3211601) (lf 6051171644292049518604) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1597573) (lf 3309933) (lf 891789699013197836) (lf 1597573)) (node (lf 101716168335525) (lf 1144000075715379228) (lf 101716168335525) (lf 101716168335525)) (node (lf 7047028807) (lf 1008901980485697582) (lf 7047028807) (lf 7047028807)) (node (lf 139104127639757) (lf 1130484879725854732) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13624254603) (lf 963859941058854942) (lf 891794097059708948) (lf 13624254603)) (node (lf 167130062790702) (lf 864777994706092062) (lf 167130062790702) (lf 167130062790702)) (node (lf 1728595) (lf 1144046258828066868) (lf 1728595) (lf 1728595)) (node (lf 16443547829) (lf 1130517865612050452) (lf 16443547829) (lf 16443547829))) (node (node (lf 117110136348821) (lf 954862087988478004) (lf 135247849914416) (lf 117110136348821)) (node (lf 9076653869361651826838) (lf 954868685393788992) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056415) (lf 9298113881832055013440) (lf 2056415) (lf 2056415)) (node (lf 8523849825) (lf 108862053597232) (lf 8523849825) (lf 8523849825))) (node (node (lf 10551960982613777399822) (lf 138554572562556) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523358271) (lf 1144008871808401452) (lf 8523358271) (lf 8523358271)) (node (lf 1876163) (lf 1135030259721961550) (lf 1876163) (lf 1876163)) (node (lf 3211569) (lf 1130534364192292972) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483134469) (lf 3391869) (lf 6125057700878335901710) (lf 2483134469)) (node (lf 8633859947400709554314) (lf 9371900838335818137628) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772246155) (lf 9372080992216517935150) (lf 15772246155) (lf 15772246155)) (node (lf 9298226494919463764140) (lf 1062934733606715404) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 112711552835717) (lf 13087604808) (lf 7305739397988488773654) (lf 112711552835717)) (node (lf 31339638464533) (lf 9298077834343338311710) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007206597) (lf 1144014369366540342) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880247) (lf 891797948437413910) (lf 16577880247) (lf 16577880247))) (node (node (lf 47832447049751) (lf 105564055601216) (lf 9076861041537218084932) (lf 47832447049751)) (node (lf 12953526441) (lf 117659019165774) (lf 12953526441) (lf 12953526441)) (node (lf 8389369933) (lf 1135019264605519944) (lf 8389369933) (lf 8389369933)) (node (lf 3514795) (lf 1130512370469748792) (lf 3514795) (lf 3514795))) (node (node (lf 1843393) (lf 963862689703706652) (lf 1843393) (lf 1843393)) (node (lf 17114325151) (lf 9371900847131911159852) (lf 17114325151) (lf 17114325151)) (node (lf 7315693637) (lf 9298167937122211463254) (lf 7315693637) (lf 7315693637)) (node (lf 3473723) (lf 666607518621007880) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1105927) (lf 734173611149213724) (lf 7674737325460087685134) (lf 1105927)) (node (lf 846771849111306380) (lf 92369580572702) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912724033677) (lf 9371810779537410097204) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144046262788341934) (lf 1130504671069667342) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 9597722761) (lf 107213927022636) (lf 7674674287159932289060) (lf 9597722761)) (node (lf 103915996881045) (lf 1080987066475216926) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804116164759) (lf 8265105215404137693238) (lf 135804116164759) (lf 135804116164759)) (node (lf 16510779576) (lf 891802896575283236) (lf 16510779576) (lf 16510779576))) (node (node (lf 188437) (lf 116561319460936) (lf 188437) (lf 188437)) (node (lf 2056371) (lf 1144052855092527228) (lf 2056371) (lf 2056371)) (node (lf 6510338127) (lf 131956428505160) (lf 6510338127) (lf 6510338127)) (node (lf 3375389) (lf 1071964473856475204) (lf 3375389) (lf 3375389))) (node (node (lf 125905692598437) (lf 783712101901647900) (lf 125905692598437) (lf 125905692598437)) (node (lf 46734412161093) (lf 1080962878292787246) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927751) (lf 1130481580922486792) (lf 7449927751) (lf 7449927751)) (node (lf 3227975) (lf 882780300735184904) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11208351879) (lf 131952335355932) (lf 7674584206371291693076) (lf 11208351879)) (node (lf 91276186993368266130636814) (lf 1080959578684112926) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 52232104501263) (lf 1008905279020580916) (lf 52232104501263) (lf 52232104501263)) (node (lf 16577880275) (lf 675621316220600340) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161191059) (lf 918841538044854318) (lf 882796793409601574) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 963865989043896366) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 794709) (lf 1144019866924679232) (lf 794709) (lf 794709)) (node (lf 139104664527037) (lf 1130517866820010022) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1286173) (lf 963886879429279828) (lf 1286173) (lf 1286173)) (node (lf 95509714830349899516968988) (lf 1080963977670213676) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1843297) (lf 9371909871923351961676) (lf 1843297) (lf 1843297)) (node (lf 3309861) (lf 138002668781648) (lf 3309861) (lf 3309861))) (node (node (lf 10847144907794593103878) (lf 8264961085922410414108) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217785703672605851654) (lf 1080969475362652206) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 197919140266056) (lf 936833943771676680) (lf 197919140266056) (lf 197919140266056)) (node (lf 3473755) (lf 666609713886167052) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1597575) (lf 3178869) (lf 9076861010750892507148) (lf 1597575)) (node (lf 828755251310133384) (lf 1080976071224557596) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729796874309) (lf 1080980470479093806) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507057823949) (lf 747682759690207244) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 42334217805837) (lf 1144003926154002462) (lf 738672805482364950) (lf 42334217805837)) (node (lf 92487031301390908245950482) (lf 1080969474288910366) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14295916691) (lf 7896071254737473241142) (lf 14295916691) (lf 14295916691)) (node (lf 139104664330421) (lf 1062930884175167508) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 954862087519248530) (lf 1135006073083625524) (lf 882806689014251576) (lf 954862087519248530)) (node (lf 3825655861) (lf 1135012670488936512) (lf 3825655861) (lf 3825655861)) (node (lf 1728667) (lf 9298122889031309770816) (lf 1728667) (lf 1728667)) (node (lf 211114689265760) (lf 10402725936) (lf 211114689265760) (lf 211114689265760))) (node (node (lf 14966579351) (lf 756691609286066204) (lf 14966579351) (lf 14966579351)) (node (lf 4228243487) (lf 8265060173910305767468) (lf 4228243487) (lf 4228243487)) (node (lf 1892547) (lf 1144052852273938510) (lf 1892547) (lf 1892547)) (node (lf 3162419) (lf 1130537662861443182) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630814725) (lf 3506557) (lf 7305649321597894688782) (lf 4630814725)) (node (lf 59926672416811) (lf 9371909845535072895004) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928820162629) (lf 7896026217641687826484) (lf 59928820162629) (lf 59928820162629)) (node (lf 13503584176538450182190) (lf 1107970729880502284) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 9961448981879698046982) (lf 117660831776854) (lf 891795196571336726) (lf 9961448981879698046982)) (node (lf 93089501971846011145191444) (lf 131951999172638) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 990909030104334484) (lf 9298077847537477845046) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577781975) (lf 85222218334230) (lf 16577781975) (lf 16577781975))) (node (node (lf 100615985488007) (lf 1008911880586788928) (lf 1071965570348154950) (lf 100615985488007)) (node (lf 94905178124558540946620442) (lf 963886879764824148) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101305037) (lf 123151745400904) (lf 15101305037) (lf 15101305037)) (node (lf 3227913) (lf 138001058168888) (lf 3227913) (lf 3227913))) (node (node (lf 417827) (lf 6420241642551826022428) (lf 417827) (lf 417827)) (node (lf 4362543153) (lf 9371909854331165917228) (lf 4362543153) (lf 4362543153)) (node (lf 6778560549) (lf 9372081014206750490710) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 7305649318299359805448) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 783715955829489692) (lf 6124994653782087483412) (lf 4764803079)) (node (lf 1062952877763625100) (lf 131952670916638) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8117504253868195217548) (lf 1008905279020531764) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507124990160) (lf 1130512367651176462) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 14026924169) (lf 107213927071788) (lf 7674737337554715590692) (lf 14026924169)) (node (lf 9002857885867424759972) (lf 1144046257351671838) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951430) (lf 1080987068085829686) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1024123) (lf 1130517866685792292) (lf 1024123) (lf 1024123))) (node (node (lf 3825377289) (lf 123158389325896) (lf 3825377289) (lf 3825377289)) (node (lf 9224227824150015983770) (lf 1080959579623637036) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523604055) (lf 139654083887176) (lf 8523604055) (lf 8523604055)) (node (lf 3490077) (lf 1107993270875504708) (lf 3490077) (lf 3490077))) (node (node (lf 99517413499013) (lf 8264925057125391384604) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115943859833552900) (lf 819750794525327406) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6912794663) (lf 1130485978969063432) (lf 6912794663) (lf 6912794663)) (node (lf 3391821) (lf 891787499989942280) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13356032135) (lf 107213659291678) (lf 936830091722620948) (lf 13356032135)) (node (lf 131403384971431) (lf 810734799177547806) (lf 131403384971431) (lf 131403384971431)) (node (lf 100949364644900102929465358) (lf 7896161325630509187124) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727329169461) (lf 1130494775867523092) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1220629) (lf 963865988708352046) (lf 9076861025044543668262) (lf 1220629)) (node (lf 101717107859607) (lf 1144009974139043886) (lf 101717107859607) (lf 101717107859607)) (node (lf 761931) (lf 1080976073640476736) (lf 761931) (lf 761931)) (node (lf 1139548160517701820) (lf 1071947981182058534) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10478164998020038606868) (lf 1135023665269669972) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 16980123837) (lf 7896071249239915102252) (lf 16980123837) (lf 16980123837)) (node (lf 123709958095056) (lf 1135039061183922252) (lf 123709958095056) (lf 123709958095056)) (node (lf 3227943) (lf 1098992668690514000) (lf 3227943) (lf 3227943))) (node (node (lf 127005338443943) (lf 7822284264148849655836) (lf 127005338443943) (lf 127005338443943)) (node (lf 126458200121538) (lf 954858784151896110) (lf 126458200121538) (lf 126458200121538)) (node (lf 16040960235) (lf 1062934733338279944) (lf 16040960235) (lf 16040960235)) (node (lf 3514795) (lf 8707538819708075819020) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548871) (lf 3211625) (lf 7674584201973245181964) (lf 548871)) (node (lf 127005875364007) (lf 9371810766343270563868) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453701) (lf 1144009971320029230) (lf 44535120453701) (lf 44535120453701)) (node (lf 9224444023324234301610) (lf 1130537656016338952) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11342520453) (lf 819744752982736926) (lf 9002839851673342902292) (lf 11342520453)) (node (lf 1071952929991475342) (lf 9371756724247253647390) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1513254010252525640) (lf 1080981570393391156) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 16443662517) (lf 828743703551475732) (lf 16443662517) (lf 16443662517))) (node (node (lf 5704687637) (lf 1144009973803499566) (lf 936857579513495600) (lf 5704687637)) (node (lf 135801968418967) (lf 131953476304948) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827037) (lf 1008911876090347584) (lf 1827037) (lf 1827037)) (node (lf 140204310388959) (lf 1130538757541249062) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12684861581) (lf 1135024764781297750) (lf 12684861581) (lf 12684861581)) (node (lf 16980091053) (lf 918828887084433452) (lf 16980091053) (lf 16980091053)) (node (lf 942183) (lf 131955623100494) (lf 942183) (lf 942183)) (node (lf 3391789) (lf 130852286480488) (lf 3391789) (lf 3391789)))) (node (node (node (lf 7158066364012550996100) (lf 3277175) (lf 7231790287708884205582) (lf 7158066364012550996100)) (node (lf 1400875) (lf 1008892084881047580) (lf 1400875) (lf 1400875)) (node (lf 7047094345) (lf 9298122879135705120814) (lf 7047094345) (lf 7047094345)) (node (lf 139104127590605) (lf 1130504670935449612) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13758472331) (lf 107214464679988) (lf 747680004737122326) (lf 13758472331)) (node (lf 16308953267) (lf 1008893184392626206) (lf 16308953267) (lf 16308953267)) (node (lf 1744981) (lf 918834384642572342) (lf 1744981) (lf 1744981)) (node (lf 69826975031351) (lf 747682760361295894) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 2080563219) (lf 100066497511478) (lf 891820485338775620) (lf 2080563219)) (node (lf 12416639157) (lf 123156577386568) (lf 12416639157) (lf 12416639157)) (node (lf 6510321749) (lf 1135039060378615872) (lf 6510321749) (lf 6510321749)) (node (lf 3195139) (lf 134150821412912) (lf 3195139) (lf 3195139))) (node (node (lf 15100797085) (lf 8264852999531353325596) (lf 15100797085) (lf 15100797085)) (node (lf 12953575583) (lf 1008900880974069804) (lf 12953575583) (lf 12953575583)) (node (lf 1990819) (lf 1080987070099095636) (lf 1990819) (lf 1990819)) (node (lf 3359031) (lf 7305550239107557474312) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000375941) (lf 3441023) (lf 9076536752677232869390) (lf 10000375941)) (node (lf 59926672416781) (lf 1144046257217454108) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344237589254090412032012) (lf 864790089333997620) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507192058031) (lf 1130485979371716622) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11745222795) (lf 139649252352126) (lf 7231871364596804927524) (lf 11745222795)) (node (lf 101716973740181) (lf 1080980469405351966) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 131953609785398) (lf 1761367) (lf 1761367)) (node (lf 140204310323415) (lf 1098963531296833558) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 963857191810515078) (lf 1144021520621748288) (lf 9076861048134287851600) (lf 963857191810515078)) (node (lf 2056381) (lf 1135024765116842070) (lf 2056381) (lf 2056381)) (node (lf 14832803997) (lf 131955623100488) (lf 14832803997) (lf 14832803997)) (node (lf 3244301) (lf 891820488761327684) (lf 3244301) (lf 3244301))) (node (node (lf 1351717) (lf 7822194192156302082076) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 1144046258291195948) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 85221278965768) (lf 16443547813) (lf 16443547813)) (node (lf 3178821) (lf 1062924286098276360) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4764917767) (lf 89620667236380) (lf 7674521155976508391444) (lf 4764917767)) (node (lf 26941189316623) (lf 8264916051025648255006) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523139655) (lf 7896125296833490157620) (lf 44535523139655) (lf 44535523139655)) (node (lf 7986913395) (lf 1062934733740933134) (lf 7986913395) (lf 7986913395))) (node (node (lf 114358739894408) (lf 1144008874291871788) (lf 8707800041680603316260) (lf 114358739894408)) (node (lf 1499191) (lf 94569274916908) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 9372080996614564446262) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089211) (lf 137999849750566) (lf 2089211) (lf 2089211))) (node (node (lf 1269787) (lf 139651063988296) (lf 1269787) (lf 1269787)) (node (lf 8389140541) (lf 7822230229749414133804) (lf 8389140541) (lf 8389140541)) (node (lf 15101321431) (lf 8265096220299510841420) (lf 15101321431) (lf 15101321431)) (node (lf 3473695) (lf 138001997692998) (lf 3473695) (lf 3473695))) (node (node (lf 8412526040113757855906) (lf 810733699665920028) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1026932878448541828) (lf 1080963977804431406) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577781927) (lf 137997836484616) (lf 16577781927) (lf 16577781927)) (node (lf 3457359) (lf 1071931485487693832) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1138821) (lf 3539307) (lf 7674728317161321299980) (lf 1138821)) (node (lf 8486285992611741450374) (lf 1008892084880998428) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416071) (lf 8265060175009817395246) (lf 5436416071) (lf 5436416071)) (node (lf 139104396091627) (lf 1130481581190922252) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 2885804043) (lf 107212987498526) (lf 882786897804951572) (lf 2885804043)) (node (lf 35737416622125) (lf 1080963976730689566) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101206733) (lf 9298167918430513791028) (lf 15101206733) (lf 15101206733)) (node (lf 16980549845) (lf 891797948303196180) (lf 16980549845) (lf 16980549845))) (node (node (lf 117110136283283) (lf 107214463893556) (lf 114356189265968) (lf 117110136283283)) (node (lf 9076653869361651925158) (lf 131953610522678) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810587) (lf 7896161332227578953792) (lf 1810587) (lf 1810587)) (node (lf 1148555360443547838) (lf 107762541953072) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10551816850382935736334) (lf 131956429316192) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592311) (lf 1008900880974020652) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 1135024762163740750) (lf 1892581) (lf 1892581)) (node (lf 3506479) (lf 135250333057128) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 6124994650483552600078) (lf 2483101701)) (node (lf 15772000427) (lf 7896161312436369653788) (lf 15772000427) (lf 15772000427)) (node (lf 5302231115) (lf 9371954891426951331886) (lf 5302231115) (lf 5302231115)) (node (lf 9298240007368016167084) (lf 936833944040112140) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13758603405) (lf 105564391891008) (lf 936831191234248726) (lf 13758603405)) (node (lf 31339638579237) (lf 7896125284738862252062) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135043605) (lf 1008906378532159542) (lf 64327135043605) (lf 64327135043605)) (node (lf 13798732086115580952630) (lf 1130504671606538262) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 5838921751) (lf 131953610481718) (lf 8781587035567761784900) (lf 5838921751)) (node (lf 106115288703145) (lf 1008918477992099916) (lf 106115288703145) (lf 106115288703145)) (node (lf 6241820749) (lf 954875276826345544) (lf 6241820749) (lf 6241820749)) (node (lf 3326211) (lf 882806692436803640) (lf 3326211) (lf 3326211))) (node (node (lf 1581213) (lf 810740302372831260) (lf 1581213) (lf 1581213)) (node (lf 17114325175) (lf 8265096202707324796972) (lf 17114325175) (lf 17114325175)) (node (lf 7852597349) (lf 1144046260975550548) (lf 7852597349) (lf 7852597349)) (node (lf 3359035) (lf 6789068426640514777096) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221666949) (lf 3211649) (lf 7305793436785970806798) (lf 13221666949)) (node (lf 90673421238059478307651596) (lf 864783498035593246) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 112713566560397) (lf 8265006135112823734324) (lf 112713566560397) (lf 112713566560397)) (node (lf 1144046262788374758) (lf 85221681004558) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 96217938911371) (lf 819749701120606252) (lf 891802890870849572) (lf 96217938911371)) (node (lf 101716973625493) (lf 1080981568916996126) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426780905495) (lf 8265096208204882935862) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896633) (lf 828752501791981604) (lf 16577896633) (lf 16577896633))) (node (node (lf 7896026205551422750854) (lf 10939383880) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056383) (lf 1144037461929738336) (lf 2056383) (lf 2056383)) (node (lf 9298167940976408625308) (lf 131955757334600) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3244303) (lf 107762542248004) (lf 3244303) (lf 3244303))) (node (node (lf 88255274414894044026257412) (lf 9297933718055750565916) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1663171) (lf 7822230230848925761582) (lf 1663171) (lf 1663171)) (node (lf 7986815079) (lf 129752774959212) (lf 7986815079) (lf 7986815079)) (node (lf 3342661) (lf 828737105206640648) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208302727) (lf 954852741669879836) (lf 738671705970737172) (lf 11208302727)) (node (lf 61026049810471) (lf 783713201413275678) (lf 61026049810471) (lf 61026049810471)) (node (lf 52232238784527) (lf 9371864822732938641460) (lf 52232238784527) (lf 52232238784527)) (node (lf 16577896691) (lf 1107970730014720014) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570207763) (lf 95662343831587) (lf 9076861023945032040484) (lf 5570207763)) (node (lf 65424633258023) (lf 95668786495534) (lf 65424633258023) (lf 65424633258023)) (node (lf 794711) (lf 1008911876090298432) (lf 794711) (lf 794711)) (node (lf 8389566573) (lf 891803996086911014) (lf 8389566573) (lf 8389566573))) (node (node (lf 1302683) (lf 1135019267223158860) (lf 1302683) (lf 1302683)) (node (lf 4094009373) (lf 9371756731943835041836) (lf 4094009373) (lf 4094009373)) (node (lf 14967038111) (lf 8265105227498765598796) (lf 14967038111) (lf 14967038111)) (node (lf 3195173) (lf 1107994370387132486) (lf 3195173) (lf 3195173))) (node (node (lf 1368103) (lf 9371756723147742019612) (lf 1368103) (lf 1368103)) (node (lf 47834058006599) (lf 7822284274044454305838) (lf 47834058006599) (lf 47834058006599)) (node (lf 197919140266084) (lf 1130511267736879112) (lf 197919140266084) (lf 197919140266084)) (node (lf 3244369) (lf 7231763265011608305676) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138823) (lf 3162479) (lf 8707754992490189996044) (lf 1138823)) (node (lf 92919941079177) (lf 7822338307344378200092) (lf 92919941079177) (lf 92919941079177)) (node (lf 4899528713) (lf 131953072914478) (lf 4899528713) (lf 4899528713)) (node (lf 139104127639725) (lf 698140415009931276) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7453250302387237781643) (lf 1008895937332641822) (lf 936830093333495828) (lf 7453250302387237781643)) (node (lf 167130062790700) (lf 7822284265248361283614) (lf 167130062790700) (lf 167130062790700)) (node (lf 5839167571) (lf 9372080995515052818484) (lf 5839167571) (lf 5839167571)) (node (lf 16443416757) (lf 85222084116500) (lf 16443416757) (lf 16443416757))) (node (node (lf 117110136283269) (lf 963869287243235380) (lf 1108015258624950320) (lf 117110136283269)) (node (lf 9076653868811560468630) (lf 963875884648546368) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826971) (lf 9371900858127027437632) (lf 1826971) (lf 1826971)) (node (lf 8523849793) (lf 138001997414448) (lf 8523849793) (lf 8523849793))) (node (node (lf 86441664369572064459407374) (lf 139654084190334) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228309039) (lf 918828887218683948) (lf 4228309039) (lf 4228309039)) (node (lf 1876131) (lf 1144037459110920270) (lf 1876131) (lf 1876131)) (node (lf 3244337) (lf 1099008061853302892) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 738668407435853838) (lf 4630618117)) (node (lf 1417261) (lf 8265105201110486532124) (lf 1417261) (lf 1417261)) (node (lf 1053954476615417994) (lf 7084369478396991160372) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9298240007367613317292) (lf 1071941932861472780) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7527046286980775231620) (lf 11275624526) (lf 9076626829067826954262) (lf 7527046286980775231620)) (node (lf 64325255864357) (lf 9371864810638310735902) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510330671253) (lf 7896125297933001785398) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114783975) (lf 1130512368188047382) (lf 17114783975) (lf 17114783975))) (node (node (lf 100615985488019) (lf 107215269199936) (lf 936857581124190278) (lf 100615985488019)) (node (lf 864792845495992488) (lf 123156577386574) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6241755165) (lf 1144026463994478664) (lf 6241755165) (lf 6241755165)) (node (lf 3547567) (lf 936849887965347896) (lf 3547567) (lf 3547567))) (node (node (lf 123158188507292) (lf 1008898685977493532) (lf 123158188507292) (lf 123158188507292)) (node (lf 9371810785588483047582) (lf 8265105209906579554348) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7315693605) (lf 9371954913417183887446) (lf 7315693605) (lf 7315693605)) (node (lf 3506491) (lf 9002677715489687502856) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1006706695) (lf 92369916755996) (lf 891790798524825614) (lf 1006706695)) (node (lf 1062952877763674276) (lf 954855490583167006) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306155323533) (lf 918833285130944564) (lf 130306155323533) (lf 130306155323533)) (node (lf 1144045712696983726) (lf 882790748645785614) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1171597) (lf 918828892922937388) (lf 828752498369429540) (lf 1171597)) (node (lf 134702859460773) (lf 9298167906335885885470) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804653068487) (lf 1080981570527608886) (lf 135804653068487) (lf 135804653068487)) (node (lf 16510779576) (lf 891802894427799588) (lf 16510779576) (lf 16510779576))) (node (node (lf 3825393673) (lf 117658683621448) (lf 3825393673) (lf 3825393673)) (node (lf 1400987) (lf 7527055302971760164908) (lf 1400987) (lf 1400987)) (node (lf 8523620447) (lf 1135030259721961544) (lf 8523620447) (lf 8523620447)) (node (lf 3391773) (lf 1130534361507938372) (lf 3391773) (lf 3391773))) (node (node (lf 99517145063557) (lf 783712102304301084) (lf 99517145063557) (lf 99517145063557)) (node (lf 97926090784102505085681668) (lf 9297969756748374245422) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449927719) (lf 698139315229851656) (lf 7449927719) (lf 7449927719)) (node (lf 3293511) (lf 8707745983091911983112) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355835527) (lf 1134996726765027356) (lf 738671709728833556) (lf 13355835527)) (node (lf 91277957943850287122169894) (lf 9297942726354516951070) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 61028197523471) (lf 131953475567668) (lf 61028197523471) (lf 61028197523471)) (node (lf 16577880243) (lf 1130485979774369812) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013723795) (lf 95668451000366) (lf 7674737338654227218470) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 1008901985317683246) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 696393) (lf 7822338327135587500096) (lf 696393) (lf 696393)) (node (lf 1139548161054703836) (lf 91269867831334) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 33537050976269) (lf 963886881576763476) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953559221) (lf 9371765739143089799212) (lf 12953559221) (lf 12953559221)) (node (lf 794705) (lf 1080987069562224716) (lf 794705) (lf 794705)) (node (lf 3326245) (lf 1062963871671484496) (lf 3326245) (lf 3326245))) (node (node (lf 10847144912192639614982) (lf 1080963976596471836) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217821732469624815622) (lf 9298023799943902789678) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 197919140249672) (lf 1130517864806744072) (lf 197919140249672) (lf 197919140249672)) (node (lf 3490139) (lf 7231790286609372577804) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204363) (lf 3195253) (lf 5534689832924518449166) (lf 1204363)) (node (lf 101166412513444) (lf 9298077833243826683932) (lf 101166412513444) (lf 101166412513444)) (node (lf 44535120437257) (lf 9298113871936450363438) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507057823917) (lf 1130494775330652172) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9887652997285959254020) (lf 94569275613228) (lf 7305649325995941199894) (lf 9887652997285959254020)) (node (lf 12282405043) (lf 9298023791147809767454) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 8265006136212335362102) (lf 16309215443) (lf 16309215443)) (node (lf 134705544077493) (lf 1071941933398343700) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 954862087049461892) (lf 1144013272338382900) (lf 891813888269008952) (lf 954862087049461892)) (node (lf 4362543159) (lf 1144019869743693888) (lf 4362543159) (lf 4362543159)) (node (lf 2056395) (lf 9371909865326282195008) (lf 2056395) (lf 2056395)) (node (lf 211114689036352) (lf 16845176880) (lf 211114689036352) (lf 211114689036352))) (node (node (lf 12819095695) (lf 6346391615862070296604) (lf 12819095695) (lf 12819095695)) (node (lf 8523341871) (lf 1080976072298299436) (lf 8523341871) (lf 8523341871)) (node (lf 1892515) (lf 8265105231896812109908) (lf 1892515) (lf 1892515)) (node (lf 3375413) (lf 1108016360619688046) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9463472261) (lf 3539325) (lf 7674584203072756809742) (lf 9463472261)) (node (lf 24741897609229) (lf 1080987066340999196) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 8264961099116549947444) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503516619794991923246) (lf 1130538755796418572) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9961593097067773902854) (lf 123156577935456) (lf 8707754997987748134934) (lf 9961593097067773902854)) (node (lf 93091568025198314593337380) (lf 1134993975838097438) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269653364884) (lf 9371864823832450269238) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577781943) (lf 137998776467478) (lf 16577781943) (lf 16577781943))) (node (node (lf 118208171532423) (lf 131954281570368) (lf 9076861042636729712710) (lf 118208171532423)) (node (lf 1564861) (lf 1008922876038611028) (lf 1564861) (lf 1564861)) (node (lf 16980386013) (lf 16106766408) (lf 16980386013) (lf 16980386013)) (node (lf 3293449) (lf 1062950677531951160) (lf 3293449) (lf 3293449))) (node (node (lf 1351843) (lf 6641602571436743295004) (lf 1351843) (lf 1351843)) (node (lf 11806208975238779568176) (lf 1080987067414741036) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443613413) (lf 1135039062526099552) (lf 16443613413) (lf 16443613413)) (node (lf 3375425) (lf 7674584199774221926408) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1543626759) (lf 878297595318222876) (lf 675621311187435540) (lf 1543626759)) (node (lf 1433647) (lf 1134999475678314526) (lf 1433647) (lf 1433647)) (node (lf 8707800064226900869260) (lf 131953475518516) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507124990160) (lf 936833944174329870) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1712271) (lf 954857689941966892) (lf 891802893152731172) (lf 1712271)) (node (lf 9002857885867424759956) (lf 9372080983420424912926) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 999917328870719638) (lf 9298167919530025418806) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1040507) (lf 90170356203556) (lf 1040507) (lf 1040507))) (node (node (lf 172041) (lf 16107724872) (lf 172041) (lf 172041)) (node (lf 1548349) (lf 9297942734051098345516) (lf 1548349) (lf 1548349)) (node (lf 6376054815) (lf 1144052852273938504) (lf 6376054815) (lf 6376054815)) (node (lf 3522845) (lf 1130538759554515012) (lf 3522845) (lf 3522845))) (node (node (lf 125906229502117) (lf 1080959578549895196) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377247941) (lf 819750794927980590) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577847527) (lf 738675560167014408) (lf 16577847527) (lf 16577847527)) (node (lf 3457357) (lf 8707754990291166740488) (lf 3457357) (lf 3457357)))) (node (node (node (lf 7305658333200028598407) (lf 774708756708950046) (lf 81370840170516) (lf 7305658333200028598407)) (node (lf 131404458746023) (lf 7822230222052832739358) (lf 131404458746023) (lf 131404458746023)) (node (lf 100949364644899552838074382) (lf 8265096207105371308084) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13724936101522781798484) (lf 85222083657748) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1946329107) (lf 1008901984982138926) (lf 891820483057057840) (lf 1946329107)) (node (lf 135802102669479) (lf 98967321378868) (lf 135802102669479) (lf 135802102669479)) (node (lf 1007709) (lf 9298077853035035983936) (lf 1007709) (lf 1007709)) (node (lf 9335178535360133824700) (lf 1130534359494672422) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10478164998020038606860) (lf 1144030864524427348) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12685058221) (lf 8265006130714777223212) (lf 12685058221) (lf 12685058221)) (node (lf 843877) (lf 1144046260438679628) (lf 843877) (lf 843877)) (node (lf 3260711) (lf 1107999867945271376) (lf 3260711) (lf 3260711))) (node (node (lf 100616656707719) (lf 7896071240443822080028) (lf 100616656707719) (lf 100616656707719)) (node (lf 117661100425350) (lf 963865983540854830) (lf 117661100425350) (lf 117661100425350)) (node (lf 15906726091) (lf 1130533257969762312) (lf 15906726091) (lf 15906726091)) (node (lf 3162467) (lf 6125057699778824273932) (lf 3162467) (lf 3162467)))))))
set_option maxRecDepth 524288 in
private def p36068 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x146428984dca5830d4414152bf83ea0a5490dd21b0ef14af61a18282a5770ba40fb52ad87964ab295cc5d9250e48ba95bc53b033a15f2917c1bb245d4ad62fc860ca5670b4c05052b18b3a167c01352af87920bc49369295250f4a1c3eb52ad809611641f344d189a2148a955c19902914aa635885a8861301742ec4305860a0c241ae52a7833248fa952c08302c605640af802924de4354850907503060b4c31b52a38f7a20aa400c831100216323e6c1c104211cb601884ab241e19fc39687cca45f176c91752a18bfa18c294fc2ff04214a761e3803107b54a6e2fe86508d5f1d5c3b146ab84660d722c3c6af0b0e1aaa94cc031241d4a5e0dd85db05e207da94ac1bb0bba07da949c3bd05294a460cc903ea51f099c0fa528d84be034a945c7d7250e07d2944c159214117661e485d909920fda3e9c7c90fa54a1e3fd8780a50b16b42f952838bbe1b34940c5a10cad49fe93d85f2a4fb0fd493dd20b100949e613481f4a41f0f1c2dc84ab07b513961e6920e89c7138c28884e4a4ef01f48d5527589321382939c66f0b8a16a2938c4ad07b51e461e58790a4cf0bc4933526f805e00ac803526d8bb2133c1fb42c7808e007c04982c706b949ae0ce923ea4d31fec39f440380da022218ac5e500e2100a189c31306920c5201cc1b90071499e0dd9256a4cb097c329526383760bac0fb9261a43a17d292fc1bb04ce07d405e925d8efa1d3e412874ea4b700440068144a4b300340a352578ba601940fb43fd879a0ff292ac07708010b960eb811705c30b941a082e08fcf01f43f3525386ce0d841b18b6ca4a3494438d871916a949465a6924f8e2e2d3a0a6c50d0a0e0ebc3874149829a00640a4524d8d76478a925c1bf0092079231bc0f1023118ce31b85910c651c461a3833f0e211e2640d8788a49317442f95247845209e2922c5c903d9490e1858301043d12ce2598522a4830eac186523f81e2051a91ec7bd101918be2e0862e839706e401a8249039548ee08a82dea4730704109c5e7042548de1d291a0a46b0f2c29d853d07d51ee619e87c50f71211e17b88470f5720b43d5449b893619e2919c119097d207e418881e858f0b1c08c5231838608b4013521780ba485a917c2eb03ed48b62ee83f587920fd2410c3c900d20fda3b9c77310322082915c34506ae0952914c04f0235489e0e085e30b51489632a8738a447020c3b7c76f10621cea910c8090f2f20943cb521f8be207d490ec6551009486e4178792a433482c3f5521787920fd490ac0830fa220bc39c5213885610446f9521184560a0a907c04507d119d62d486e90cea148a1ecc3c707b148361e483f0a41720bc3e852098372072a902c6e92409481e1e385b1083a0f62902c6710a4500e615a85b300720732901c5b1084217ca900c69d0df547fe078811aa3fb10bc2948446a3f715c41da8710a3f31b9c2b686cb0e1d47de38682ff051547d60b583990256064a34cc16b073a02ec0ca46898d321a242d446fd8dce0ea42b4870f0bbe0df429f86fd0bfa04728f9c56923e31b9c1d48710a3df34846e087171b7d048e2a486fc823b1b9437d86fd0cde16fc2d440a1823a004409140098012001421f80a08e5306fc02185c705a2086c0f5472780161ca439351ed8c0610da8f4c07b23d147ae37386b10e1e144433c4753905a1d4a8f4c3cd09b6179420251e787661c4a8f2c5b30395478e1d7870c896b12c425a8522a3c3179c36c51df8b9a17d28c7c6ad0b0617ca003c0070002463a8eec2a706b9476e2a18460a3b31a5c36b51d7853e0c3a8eac04f0972047a8e9c01f028d47464178804a39f03c40a547138dce1c4a8e6c3cb037e014401351cb8932148a411c22b04a9205e41788168e5b1cb441151c99cd639a429151c78b9201441f351c58ff61f328e1c8310edd1dde02682d9023d1cc63988776812f05cc04b518f8b6217cc8c383da8ec3463c3b051c1879a0ffa8dfc3cd080146f62f48284a3570f348d551bb8ab2158c5d351b9874a0f128dbc47b236b1ccc3b351b38b8618c28d8c6e70e2146be2fe864ea35b1b9c10985e30bce1c4a8d5c5e9080146a62f38210a34f070410951a581e205128d1c113021a009a8d0c22b0511467e2a184bca33b0f34202519b879a46662f48404a32f07042f48212a32b1f2c3a3c8250e8d1f8e42187e29027209440951938706464637286fc8f9320c43e447e78bd20842399c7330fcd1e1e41b8786a31f210c419518d8f9a1fec3ba518b86f245d28c4c7a3105a1d62386c6e70e19461e3e48831100d46161ca839f17d918be2fe862ea3071e8c4168838a303177c327517f84560a128bec59b0b42193a8bdc58f0b22193a8bcc73510790a3618b8351051945de0e181c506b945d6115825aa2e710cc29147ff871e1ffa8b8c7c10eaf20dc3ab516f83a20dfc12a516d85821f043d0c8370f4145ae1e783d10a4545a61e685e100f610028b3c29f22c545961b383651425458e115837f06b945860b4853902f9457e1c8838f17b91ffe14d82f68f2317141f44655905e1de2329c6530b32195239bc7370f211c9639287ff0b191e3640d878c8f17210c3c5515d893212fa41ac8371069456e3df915990861d828abc84b0ed31ff43b44841908621028aac341061d454e1bf82568e6b1cd43ae515182d214b41b2817ca29f05ac2ac83930325) (ReplayFast.packedGroup 6 0x1a423683f4a1a317841fe50cb80c64b52850c06925290c2620b8308a07f0f3492a5007837e491224dc6e90935072e2db81ca9dbb01a491647118ad21c4276dc3cf23d9048e37281228d33158c34c40fb82e203ea33cc6e90cf108d60e182348e171b9c385470f8dce1c3a107c1c1041d08360e0820c886f0f3c21b418b82da062a0f6c1bf03d907ae0df81ea83cf06fc0f341e9837e07a2105c1c104150f961e583e487d70f2c1f546078dd6181a37dc6e50df51be637286f88def1b9437b42ab838a0aaa252c3d1094907960df81e4834705bc0d146ff8dca1bfa1f3c3cb07cd0f8e1e583e2901b01e48d447f7875e47e23c1c6e723f51de603e91968b070f2c8e344d980c601a481a444d88aa0f9a12ec35106960c3a108c25d21ba0844031877887e317441e4927f07e1100624c84dc84bb498c12e43ff8bd2160a12ed0cb079a000c12e806d07fe100426984d90b1e1784874844d0ef34a2481f458380da46fa226c00321ca174c0dd83cd1db63b74030827303ea1e0c3bc87bd105e20343c9920321b6011427283e70a86148c868844f089a401c14944cd88424a7a18ac2190fcd07de2e981bb251607da12ec00321420c5403780db207e017c8d5821084b309641a1825c862b428400190e5219606ec2e98065042201c42c192570f061ef4406882b062a13322c1c00300ca084403882f10b0643b2354c505067a1aa43fb45838bca46fa266d1bf21ca179487686ad0b0617ba18ac3cd0006131c266831521d9498e2f4800323a301c48df5199807646628b3c07121d717848df50d58bfa18b283ac5d125f647449244211a1ca437420a85d121aa084487290d120ea428486e8415037617441e49262a1ab20bc40285f4a0eb439486e84150422056c3e892af21aa16bc87686cf21d520a62e092ac8fa306ec2e883c92492201441787790fa24b640fb47fd8756459a108d0e521ba1054108475d8eba0cf4354c7fd0f6d084686592a520ea08443eb87fb101620a4001821921ca437497f90ed09921744001806f0382439435485ed21d2160c2f192ef0d5941d683a90dd21aa056c85080f125224be295dc0f125ed4ade156811ea54b000c865806f0382439486e85d12602086497f90ed04221f5c3fd880b1052132495d92b68423000c97f90ed043201bc0e090e521ba17441e483f724da131c85082fd0422082c2f192a521d14c060b090d4a5ff01bc10c926ea5fb1ef43c152fb83760f243bc87d103ee0fdc17384c702954be6001806f21ca10542e883c907ee176426390ed25ef0c2c0a552d78866118290fc1bb04d2487a931c7790fa207dc0fa83f705ce099c2639262a5770bf40aa90a0a56f08442f190e90d531c0c2f685830d514a9612f8149031a033481f92d508ee1f543a780c2a3cf15b48f3529f8076480c8c39198a5231f5c3fd880b21ca17442fa90e4a51748742f951a983820c2c8d4528981b6000a938c1c105fe179c106526f83824a7a931d291029146661e385b124e145c68b883be9f7f0f2497f44b7a40a148c07c84a4896712dc2594003800643423a5c1bb04e607d21edc3c707b510160dd81f6859b06ec2e992ba858f06ec96a82732515084e03c81c10616084a001cfbf21ca10b420284c72332437496b82c725ee0b3486585d302b2428403d84db21da1d2c0af9075231e0b9c8d2818d033240fc92f80030105463e2e981bb03ee1e0c3de880d1056463a3a5d0e50ba61d043de880d0be90b363f39288858f4b5c7df8405098e466486e83cd21ca10b476e8edb0442070403e81592142136c17e90ed232e173c12f815f20ea03c48d2818d0336066481f80570e96020c014926f004e060c16382cd0c6d1d2e87287410e721ef4417880d0e96480c05e90db0116013c0135199a1ca10b41e485d100ba0fdc3eb87d10ff620bc405873925e24a948754405a1ca3efc21692b724c6466497b815921421f9c86585d3080a1e0c3de880d02be41d407892030be6436c2d790eb05a647523f3c1c10fcd101687285d3079a4be497e8404a3334adc1e691990441498e95b83cd21ca3efc21690d502ae428403d92fb00f643948f490ed0b9e466c93190caa33301f48cc52b79f7e437496b9301044243942168b25099243b426590a10602052427784eb164e4adc5915301a602057c83a530182b2428403c82fd239d4bfe26583f6a5fb17a42f090cb21d249e60dd9278a5f7016c8cc90caa5f3439403e807721964bd481f52f780b64bdc0e090caa5ef016c02c90cb21421f9e17e87e6a5eb174c94752f38b6217342f852f18b5e492294fc5e7253d4bbe1738210a5db00b404152eb8356052239fc7fb0e7e020a974c07d233548f63a0923d0be1200e91e874089a3135c26847998e7e0a4c3fd87988b1b1e0c2c687bd10054b9e2a184bea1cf0f3403e8400a00f439c803481190622042972c82f0e954ad612385b508864ad2971d21b05254b86069825f05254b7e0dd929503ea0b9c12f814525bb007c06952bf83764afa96dc04101111ebe42187af06792e863778ba0a51f06ec94752d9825e0fda96bd0d502c63efa96ac5d508ee0fd2969c0bb242d4b461c182daa59f0ba494a52cd83821f9a951c6ad25461e0a262c6c106251306260850909894ae603492b8a1cf091c87343e987960fa2965c3f525930304963c74f0fa94b162c88650a587)) (q (ReplayFast.packedGroup 6 0x18fe135863ea13f12e41f5509d8b3218b2049c605012608d23c8c791204141ce2da808d006e091c836c0a3232a0f62821c575036d410625d811ea07b12b41eb50398a7e1bda166c065059940d616984baa05b14ec25e4fed80c246a2458c80523f903ae81c920c817f17f440740098012427405f80eb205a01bc8cd903d00ce41042e885f7100a482c7df40eb817e01bc8cd909d001208447f69035011200a4022803f00821f6402f90df21b2401483983c72042023407587c71162002a81ac2110012427405f8fed00de466c10c903508da021c070815b2086435a822c10f01f540ee2d785f2a06b056c8695021806e471a7ffc7bb101217da7f6c06f2336427c031846d20d93b661e2834106191f662368b208fa716e41ed474f8e9e2a940958cac8e9f04bc0968a88817f427400480bf205a40d482080650ba61f4c592812f080a19543a747d3817e40d4004902d213a4104108846f207a174c032808701c23fb4265815507ee1f4c810920b20761aa44028825208902fe84e8009042211bc05f8ed901c22c8423690df2192433c80285d3011a2c940968842817f11bc84e8009042202fc23687d921bd02fe76c805f010e038486284cb07e61f5490587bb100a02fc8668fff0ba21f4c863906f890e17c421c906e817f47dc09580bea18b437c86490cf200a174c8624ed9a13e11b476c4a51964a04b452850dd8b6220c286dc33f062d431604690a384ce466284ec21108de437284dc0c1258e0fe2837c5ab07cd41b685185d107ea400693d85f69db3426c030909f235a427276bc5110af93b4e2bf83d88fa700dc2e891c70fa60fda3c8c7bb0f951d3e40285f78bee15fc2fa472b8b5e07da354c4b90f2111be03891c088d315c40d1428d8ad215f20bcc433012d03be76a8ed90a4503b61d5828c81d310143958780818710fc1ec403387b215fc1fa4009806600fc0228029002201b4108906f01d241b40a3814b05ce030c004880d01da410481e8fed2076174482391c681db11b486f900521b2438c8e385cf0f92201c2fa4009831a010401f8045005208440049041207a3fb481d9035238e1f1c32a90a0801311b4234846f21be3b4c76b900521b241cc864808d078e471c0dd80610f8e1f2c00592e50e8e03bc0768009017a05e40bb826d04e21aa2061d06f0066084402280e9164102fe03190db0faa1d3c05f80c3011a099c80040e980da03a2837c087006541b603691c0a08f461c8fe5039a43a47f2074d1c121d100ce036808900da4704837821101d2038401982192072435c869846d208500ce01990c508da40d482084d9043e15dc83681ab02920b9c18090470992463a836c21f1a9a132482392430666473c0a48c5d20da06940818a0ea18b437c81e87d9a192433c3a6c5d324c24832397d1fd0b6200ec40387c907b503a603691c121ba0842019c74d01d2431401991f720da0b9c8e740e981d2410c82040e989b246b482190cc806713641e49037218a40040dd8edd23ee023401987d905ce1cbc074814aa43f10e424352198ba20fd2906c06125e948062e981f4a3fb16c42f851fb8bc246728fcc5d107ea486424451f79dba47b694390a0a2ab45541e2506fa0de08423a6d03d200a023486490cf04ce01843a680c101e21d3c0a5877d05ce07c2837c06d20de02228e3c43f240d41be8e3806d23820c6410f906f23da48fc41381a523fe476431b51eda3da11b40b09020a3e71b6c33786d8a0df470469d91f3061641bc91f81ab09de34f2837d06f23d947ce0a48ca903520c7c67451ed82c241ca8f2c31f187d471e03691c121b946b62ee8267232f465c76e50438ba217d4402880924161eec1fa848700c610e47f6843f088240ec82190778b820f9a837d06f02c241da837c5d10bea201490583f5241a018c26490468e9b433c81e90c920e640140dd826700c200cc04680c10e9a1d3c3be81f103ea0b9c2c4814b01d21c9a836c4d920de408483691a9a1b617741339196a333030492e81f4a32f1f6497e81f4a1db178c10750e98836103c86c50e585ce052286ec427081e437a25bd16b096d210e030925e8e5b108c3964837875e47da418c5d3243d20be2e985f4858f1754163482d838246b2226c3cb0899209e03c92ba904b1054978481b80ae4bd240cc05b251d203e1e592728fff01a495747fb879249b23fcc069259d1fd60dc91e48fe71b9490046fd8dfa47ca3f8c48523f905f60b4817c831f05ac0c7419582d60652379c6dd0de5073e0dc81ce839b06e40e6417f82d205fa0c0c169030105ee0b4817a87af0f1c1eb43dd878e0f723e2c31b0ffd065e0b58196832705ac0c9419182d606420f8c1bb03e10fde1e483f683eb06ec0fa41f3837607ca382c6df0e090fce1e483f287f30f241fc47bd884246623b5c7c50ed51d7e3e2875e8e5f1ef4397479b8f7a1e6a3a0c7bd0e811cae3fd872a8faf1fec3eb47498ff61d223efc81b0fbd1e8e41687a28f6720dc3d94723906e1c8a3eec8370fb91ed642187b48f4f210c3d347ef9032209a1bac82506e91eee41287ee8e8b20c43a2429d905e0a72005c82f001517ee40785fa8a0b1fe428247b78fea14123dac7f10a091ece3f9850486eb1eec1ba433d8f6e0cf23d8c7b306791e763da833c8e471ec419e429d8f3a0a72005c72300151cae395800a8e5f1cbc00550db8bba) (q (ReplayFast.packedGroup 6 0x1c3a395d13f0e564522588cb11036a2c9a7cdc5690e1d1cae39590ef0b0207943c290fd07e23fa402d93148fa701dc875472b8b020fc47f48f9b0e5643ac89f841922911cae7cd85810e5643ac89f472b8e5645223e8c4af0fa51cae7cd83f11fd216040f2878521fa016c3e89123222e057484c9325033246948a682e70e551f462c081e50f0a43f42ee8f9b07e23fa402d87d124da0b3c861909925124b7c1f88fe9005a16040f2878521fa016c39fc73f0f011f461f88fe90fa2430c82d815f2131416e7cd83f11fd216040f2878521fa016c02680f103d616ac83a47d187e23fa42c081e50f0a43f402d8151213201343e84f9b87e23fa42c081e50f0a43f402d800d00ee01cc89f90c32292106493687d183d616ac3e8478580ea437a354c79f058107960f290fd232e1e141f88fe920b6015c35491350062020c39c865503ca3e6c87e52038ba6480a88bd12307e24a947f447858d5244d41f884231fd109c62d9802f0ba6015c39d8739238619543fa81cd10364804202829b06d209b413887af0f0a093a354d14907e23fa421691170d524074939804f07e23fa482d8057010605640b1802f2186448c97d90eea22f079487e83f11fd2416c39c86552292206c88b46a9a4e6013c0f290fd20b60fc47f491490ba61aa48a685af085a475691e92cea32f174c8a450e7805a108c9214f9ba51e445a7ccc5c9260d07960f291488ce719cc15541e5a1ce0fc47f485810bc6079484c8f99056e05748914f9987e23fa40f292b6856f01e417e87cc83cb4c3c87383f11fd2445c82d85810bc6015c7cd8f99260201e4078820f0f9a09fc13e82fd06060d7489181e521de00bc2d9932701061cec3e491c3232e0adc0e69135229a0ab48ea41e5809a0b540f283850c6d4c3e2c085e307e24c3c7f4532787e23fa4023804f203a44d498e84250eea49a49675325809a171c16c81eaa603430c1f881591fd1439e98090e7227d4c8e02583e4a64300c498fc08324d2202c8fe530187e23fa482d805708324c02873c5810bc6439a980d25707e23fa4041802f02c64c04877531d8b66497a98dc5c900a20faa98cc08324af49a492b53178f2e0a4a98ac5d1083200bc989c5b326054c4611a835c8c0b181411a530f8832439c89f530d81ea1292984c5b30b9a0ffc92f52cf8056452e02b80828b03452c2c05147842a1f9a2c0d30921860fc47f4858100aa016c02b90fd20b606641f88fe902be058c84c912305fa46922c0d14707e23fa42c092cea61700ac0415309a28e0fc47f48581203a00ac02c8083229749a440591472296477c8a4530780a20fa2982c02b0b9a4c0e91e8082a28f45241f8842d1fd116068a483f11fd210b42c0463f88720f622f6c3f101063fa22c0c5ed07e23fa406b905b00ae020c06b905b229645242e6873924d2205c405911723fa17c489a85810b5618fc2268471228d4a261f88fe902a24a22980c21522454bde13992008bdb452c1f88fe9006244d401790ef0b9211348a385ed08e2035c82d45eda29200a41f88fe9005e43bc0189135005a426497b914d0b5e452c2e685f10bda202297dc18301e24be61678118a5ef172497ac4b905b20fac05881eca5df16c496352d98b92113296ac4b9104a4532967c08300564072964c04f0d511136025844ca58f0f6c1ec852f092e1ede22487df0f6d4aee2dd925ea4f3175c93c52b7a186054484c52af898e4672939d27321314ab616781eaa52b175c40c42b7856e4a52952c15721854a1e2eb802b250d4a562dd81cc818716f4061527b8baa00ac93d52918862181a945c29f06214a260cc90c2a50f09cc93fc083244a07d293dc46b242d49ce1f8815f1fd149b61f88fe902ae054489182cf2131498e2f4820ea4c310442f8525f806a0904904525d80ca0ba420252458b8e07aa910c06f0086085c044521f853e0eac18851a9852648842fb47d58a0e1382244c37f22e90fc63ea807109120fc4877906d80860222244d1490912109c9224489a22e0fc48779149042e43f42fb88050caa48342444fff8d2e126a3ead13f07e243bc06d80e501c2416c8a3901d00c6103c23691490ba20fd401987d5226a17b63dd921f0b05122606d905a87ff470c2f643f181b6491483690c320b612241ff913f081e11b427791490b660fc21ffd11709f20ffc87e874d22911226036848908da11c48d4913e891345242138fff0911495e40585f6a0db038483651f988da47e2836c0e520b641b40e39117203a0964120914724ae01c4022911702b6448c0448219229243f4213874ca4af049489f84e30996103c5c6506da26a00f42de911701b60394070905b228e407420d8241087e02348365255807a16f492182b50f9e1cc40e6524581ca451a921c4ad07b548b6253811ea43b17240f551c78696096a8d6c5c903d146a6875914aa32f00f41ed81cd094e4ada075c5d301d511963d482f688bf117c2858464a32b1774034826908d6465a81ec03b2079463e312865ca0df174420883f50faa482c3dd880520dd43a614090e38bc6469a86fc28121d9411e8239020a1b30eb41884fbf80ce3efa86bc6830b51434e40385f68fdb0e8c1e24033806e10fc01947eb8f121e72019c4870fda1fac3e4920b0065433603190cb04d64b22864c2a70935431e11985a8a18b461c2fb45ed900e17b2458d20b1161) (ReplayFast.packedGroup 6 0x232e05d8e57088638322c2c34506ae096c0b981710796009c2cb91cd08764f1c290834d0a1e0f9c2308f97113e161470e822101ba4ed44658e0ca51b1ae426e4f9782e605c48e68ecb01be05cc0b883cb004e47341a693b51c92232e133872e8b0b05cc0b883cb004e227c2cb83e7087205bc43f88db239a0d342db81cb0ee2470c4098807044203749da872f0176183473185850bdd11f632880df050510ee1a2835704b64f1c0b881731c6a3bec21d8027037e167c77091bf1ed211f43bd91c3263a3e0a23ec17302de1774034847c88770d141ab825b278e3bec71a863902e605bc1e583cd1ea63da401b85dd00d210ec77082410b7a4824465876c887716540f481ed08763e0a465c65508fb4a3c0fa928d1ccd10ee77d83cd1ed201a42ee83cb1ea600dc6e7835702ce05b41a6840b0b623e5c9e491c50fae0f6c1ec902107ea0fdc297843b092e156c3d987e508fa02e4133828310be027446553c98bba1e04405920d24c2399c06e8f769f2f0f2c7a983cd1ed2102c77d8069006e37f411182cf05a2020c74d8f970e761f243e853c782e205cc0e0802707960f342ca93c71c6a3d4c7b4803727923b840f482171bfa3e0c212805d0ba24c7a9e4c24111ab3e0c1e68f6907963d4c20588d4a78f143c29083cb08c60f349e182430b6e23649e38e291c5600f471885d108160ffc3fa53c7879600d42218f4f04860f341e58f470b6e17443fa93c5a386201c2f753c38b2a0f341e593c3048e23642218ed11e8e07a410b8ded1e9e106446a53c382e205b47148e2b1c3616d40f48215042e38946e88e31006210942e885f1100e1f241ed84a702ba046c70853c19c6e38d42d6834506ae096c7108171069a05cc70e828504d21cbc1218e1b037e47340138e29079a38ac034840b10611cbe0b881731196232401344af8486386a0f3c17302e247347148043009a374470884250e5e12bc71d85c702ba389410a81e68fe715141c187f283cf0b440f353bf813a05fa308c6110c3a16a29dec4850a5202740bf923d26cd4eee2b786c1028213829dcc3890a9a4e848c8868327554ede3d587c28c071bac3018522a76b070c0e08282a76714b496f53b1827204fc01353af85b24e7a9d6c23105114d9e2949366a757186c30785a88d171a2c34d85a8a753146428984e0a74f196495053a58a8e1a3c9d053a38952112a9d0c3890df544fe29a913f26dd4db62a6936ca7330d8c1479398a73f171c0f6539d87660a2e35c856d0e1d0a1e145834b050d4e6e35c84e0a73308a4127526d885e49b29cbc4970f694e560fc8312a72719249c5539183f24e3e12e8284a71b15a49c5c3b323614e2617987a70f3d08362f3820ca70f19f4160538586fa46429c1c50909c14df62b283a10d4e4df28cdd1e923360c3a8f8c56d23e11cde2e181e884f309e439b847ca70308e415e537f85fa01e48d2537d826a1c148ab8196a6f71a4416e478f8f1e09e29bcc07904154dde2e181e6a6eb1aec38753738e461ea4179478f8ed21e3a8bcd36f22f206029b8c5c70b861bfa9b7c60b0a6a1bca9b6c38923214dae19d8239057d4da6324924ca6cf10bc22453658d221bea9b1c5bf25414d861029240a6bf1b14364935d8c3e184c2d4533b870e4cea9adc3ed09b94d560549354a6b308ac1d98288a6af074416d5355814a009a9a9c1d104394d4636084e0a69f0a7c16f534d8d1e4d0a9a5c51308c14d2611580d2a68f17041f4534583fe0c329a1c387268314fc37d533f885e111299ec7ab0ec94cee29f930ea673178c10653378c920ecc142807505114cd610280cb05054cce2b180bb032d4cc612a932f8b8607aa996c1d105b94cae24c84dea65310bc23e532781fa0b7a987c62323214c1e10d906ca6031894058825aa36b46d423e4a6f873e0e8453752fb8bca0ff297ac42f18ed4b7e081817ca307460c16052dd893212ea96ac60b14894ade1d28288a54f0acc3d752a585361eba944c2b304a149ce1b4852f013a04240c047e9819a0a2239bc7370fd144d689a8164a4db112491ec7df0eb545362f291d0a29310dc291513f90761f7c22451358eae1d42891c255045e18b288bc4bf097643f60279076a1df07e414150e996ba18ec5e350df9752358c04e8a28a1872ce484cc0bb15f1407603d91c09fd316f492f472b81e247322f6c5dd03e91606911925e87e3131c0a741e583ca16041f88fe90bda01743e9913e8bdb17b486f913e8bdb445c877914907e23fa42f68029006200b489a90990b921cac96a83e88e5745242e883f11fd210642f68029006244d401690990056407486183f7100a195439550c387e23fa48a484190ba21f5c405911721de17248a4903b25ea4532302c60506b917d603a90e8829f066403992dd029d17b61f88fe9229210642f69269101645241f88fe9083217442fa472b898e445c877872b03ca0fc47f4926d24e6430c87e8215224605749539098a1fb079487e90a105ce05248e7923ca4e71cac1f88fe902ae04bc89190a1042a43f2936c1e500ea01cc87e90c3025e42823cec5b3005e1cec39c91c30caa1fd40e6920106d208a43ce523da51242628cbc02f24464c7288bc3f11fd2437c89f805d262a452286fc5810bc240fc0f2479d8ba6016c900840505360e5c13c878d0f391cae2c081e50fa61caa83ac5d30b6617c282dc3b50ae2)))) (q (q (ReplayFast.packedGroup 6 0x4ad62d6852102e2145c287851d02e61f248e181cb01de47347a38443084a0f6290dd225259d41ce92b92ce9f2f10ac3e98f6496af198c5cf488182e605bc14080d290bf110c839481181b60a220f3c35703ce097c21d834504b62204014885f1022374402280431c5212bc70d85b516ad204612382930f2a20448e192b50396235e46b8051008a377a46bcded00863b4242fc5210a1e38dc7008247008a118c42f8f5491030d5c1a681e7050a097c21d802911ae12bc44085b716af482446cd3170ee1235e1ab834d03ce0a14144843b009a05cc0b891cd04be00a40b788d711b23e5c5ab824705261e5440892b51d1605440ae90e99d623cbc86fc2fd24b52d5e714840d16ad3e5e0b98171239a020c39d873d0f921e5c1498247174738a470885b521cd236612f8e371eaa091c7c384252351235e0b98171239a01745ab88d911ae3daa5abc8d71c55236612382930f2a204495a8f4711af17a481f4881895e386c77182930f2a204495a8ed1009e39e440ac17102de05740a88ecf1d4a183617e814483cf10ec1a2835704b6079c2578815110218346ef88d911ae3b2a46cc1e7110218346ef834506ae096c21d8815095e00a446c8b57234e00a46ef8b57044a3b7c17e8ea500b22e8c041842502a23b440278e78974717342d685210a2e143c28e873d24d21e5c40588cb0be2392420c903f01dd2d5e2e585e91daa3b7c02e85ad08324c0a46cc17302de2b8413580d31c91204e06f8dd28c1b23641a2835704b610ec0f388150bf212bc2db81cb0ee2204c30684410f2e232c14b8439095e05cc0b78b5701a6397a5abc34506ae096c5ab83b902da05bc5cbc493036d2d5e0b68517069a437c8d890e891b322041a2835704b610ec0f38815095e374470d85b7005248248e188071c62173421685f091030d141ab825b0876079c40a84af1102386c2db80450bf200a4904877110261e5c306843d01ba232c70648818a1e148421d804508c60d141ab825b03ce20542fc84af110216dc0e5877110261e5c95a860d087a232c06e8e56919709ac1494881808a3b4442fc443010e2b9240ac4af1dc616dc71b81cb0eea471440a8045009e38040af8e9e902b38dc014852102da143c2318f55088627141ec83dd102a380402081051d3d20562128f8683cf10ec1a2835704b614840b8816d0a1e05cc8e6804d08c6079c7aa8e371d3e110c12389c515ca075c0818b6483cf143c290817302e24734231843b009a010c1a2835704b620544408e291ba238442da885f1c3a083c2e581e71c6122060b9816f048e22042218b571196034c9e348cb96ae145c1a6820f0bce1c4c5d1863b172d22061238ded11023bac10785e91e8e3d3c20c8ae2910309a45704815809a010c0b98171239a00a40eb8881048e20546f68e8b11963bac46bc2690bae016c149921b03e9232e0b98171239a08540ae8f2e902b091c0b684430b6a4ad44e28b65102a47141ec83dd0212375c2128e9691030134021817302e247347148dd11c2216d442f8e1d1c6217340f3485f84d2175c02d81f50ef61f24873443b868a0d5c12d852102e2143c0b9843b119606fc0e391cd0b0a3e5c01384631102217c12393c3278238c242fc3cd0a1e1484231835702da0d3471a8f931ea63da446b82851df609a447a809d10bd235e2ea8037042e37f47c1840d00ba4c7a440c34506ae096c465817302e2143c29091cd08c63e5c21d834d11ae220471a8f931ea610fc7bb88d90e5e236e06f828891b309ac46ac0df1ccd22061a2835704b6143c290817302e2232c8e68463037e009c7cb81c708760d349e182851101232e21d834506ae096c0b8834d02e6236c46584af11ae4f2414482850382009c1e588d9095e23529e4c4af02e205cc39788811f2609a477d81c111aa009a440c72f02e605bc069817102e64f1c0e0802707962202257d3c9095e38d2465c8db08760d141ab825b0a4205c41a6850f02e6118c1e5802703820a1493f93c70e5e4f244658e34a79309041238ee0a78f4f1c13582671df94f1e29085170a1e14747258269239149fe0b9816f01a5236e21d834506ae096c2908171069a143c0b9816f1e4238847918ecd24fe092423183cb004e07041428ee50e5e09cc0698e4e88770d141ab825b0a4205c4287817302de10ec7908e211f2e3b34124927f08c60f2c01381c10b3e21fc77291bf03963c543b685dd00d219540fa825f01a6236c05d8e4ea4ff3b34124817102e6235c2218f0f0796009c2cb83e69f2f3884790852102e2143c0b981bf239a009c2318f0f079a110c78a894d08163c72482ceeb04ce395a465ce1d1c1a386c13382430e5d16160b88173119510ee21d834506ae096c9e3852102e2143c0b985850486091c70d81bf239a009c2318e29079a38ac482843d1c5e101c4a64905848e0f34715817302e2090c70d91cd1c52143c29084631c3a0d5c1a68f970506383448282670c1623d27cbc0690bba03746e88031081a2372482ce1d06ae0d141a6850f050638341339191120923760b9816f01a6097c93f48cb83d206fc2ca80268b0b0d141ab825b278e10ec2c2850f0a42118c46588d711b3037c21e48d782e205cc46b88d9004d10f646e8441087a38a246ece2f08863d2a465c35702e20d340b9816f05061cbc440802711b621fc46588d6910305bc46e88d91102) (ReplayFast.packedGroup 6 0x37c2784c1f71cfe10ac20c89c51ec13b3e767842508563d2a767cdf5083a37b273fc1f7085a39fa763c5210a2e143c28e80ef1d8e3daa73fce7f01d237447008ddf1d8f17342d993c5263939fe0fb817102e6473421684211bd9394e1ab834d02e605bc06991bd207d2e8e97990cb1cad2e868758f468be717042f94b89a3560882572c25f24fd27163e980e691af3d1c4298ed09197386c715885380ba4c523f3c0df1be91e5603488308c1b023423b90cc887b1c3c32741f781d205c40b981f7087a37446f691cd1bbe4c7498491c31c02201c0b98171239a377c2d9924921d637c221ec0e9087a38a42fb802b100e202c8e19269263a020c768816302b2017402d8f2f1d623d1c8a38eea887b03a40b8816d02e6473421e8e1b0b6600bc306880723860734156815902be385c708872d809e18da306c17302e2473470d85b323be49245d18e36887b10f498e91c321a510f60b98171239a495c21e45f388a64e9a21ec02b02e205bc041816302b2016c7678ea50c1a3b2a0fbc1f701d110ee21d85e30bbe3c1221dcf9f0bce3bf217fc05d07ed07de92b82ff0876431401885b107a61ef41ed920f094e07dc71292cf2042394c06f8f3683ef020c0fb805b02da3c049598e7a83ef020c02e815902e205cc0e0843d042a17cc747805303ed17ce0b6816f0be510f60b6816f0106056402e843d0be74dfc05082d31d8d10f674787e71ce50bfe21d8dd11bd210f42e585cf0ba638246f082ff24de469c10a825f1bbe09048d4443d806e16c40b8816d0be613344038dd70f92470c1ed920f1fd2129c7028ddf05a60134090443b8b6205c40b6843b0be6133440387c92386058c6e88dd7006e3fa41ed920f1bbe129c702804d05b2048221dd0d30ba617440b881730f92470c3de81631ba237c46f08dd71fd207046ef804d03ef0f3401341278bfa489a074c0e91e1210ec78e80e901ba049c0fb81bf0382087c45941f79e3a03a478480dd024e07dc0b88173004e0f2c7878f1d01ba049c71085210a1e039478c830188ba10f20fbc045008601047878ecd24aa39fa093c421138a2e22074cf1d01ba05c40b780e9028e051417382fd06023b94795812715ca1cb40fb85b500b6201c6f287c90f29049e28e851709ba0f340b881731712009c0df8ecd0b6607dc02d80611bca036c72740e982e205cc75588cb024e0f2c074802703823b92093c8d702e205b4287851d023640d408c40e99d563c742e980dd11962e24710835702e20d140b983cb239a009c12a8ecd006a01940dd816d02de214c43388d3111a026c093812b01d12e2621084271e1e118c78c4ae5885a10846f289c5808a3c3a465ceab1196010446bc1551cfd232e75581591bc91e5602280411e1e1ef473f472d8b6216cc78780511d9916d62e785f2895b077412a44638b82110e22983e6887b10fc4a6443b82c637921eec68f0df5079e0b881732561073e2dc872c8397166431a40ff8df618ca06ec43b01ba03fc78780451bca013c0af8e7e81ff03747108f2108761484287851d07a6110c23180ff04923b34021804d1bca39fc25e8423095a34ba07fc50f0a420f4c23180dd1c423c84221843b068a0d5c12d80ff0086379498b8f1c81ff143c29083d308c603747108f21088616d421d8029068a0d5c12d8ecd01fe014c0e781cb05a61bfc5d08f26839f110c1128ae48397110c2da816d0142129c1ee87cf0e62072a07fcecd02da271401480411cfe040c0b681cf0eea471446b83dc81bb10ec1a2835704b6148428780ff1c6a10f42318f5303ce37f402184af0f2a3da44658e6701ba3ddc21f8407170d232e0728f691eee101c2368b888f2b43ac07f843b03ce37f40218ee1095e10f47a98e3500523e4c7f487950ee21e5c7c1841d1eee232c06e8e668f2b3fa43ba91c5018616de0728f7683cf03fc21d843d1ea600a471a85b71dc201340f345b79f063fa43ba9269084a4b3c04193091cce016c7c9927f05023bea21ec045009e37f40f3c15f1d3503fe21d834506ae096c0f380ff0b6e143c022852108c610f43ca48d7820a271221ec51d0a1e011402084bd048e039421e8b8709ee2e622dbc43b03ce03fc3ca90eb1be2475422188d70b6e072c8e188071bf2174420a85f0a3ab03fc0f3843b068a0d5c12d879523aa43ac6f8824700524ad446b81cb0ee21d1c40980a3811a028a95ac5210a1e0f4c2048463170d4756123834506ae096c29085170a1e11846fa84410afa15dc5ce4b65808a010c02091d502da2714081810516ca1a5c5cc51d582da27141a2850f06a6147417184c316ca04245cc47958052374402280431c5212bc70d8e310b6a1fd48e1880721d638ac205924881ff079c07f8795174743ac715479581fe10ec20b802900ba020c39d87c923862e8c70d85b70f292e8e0b88173239a01345d14795895e482470d40ff83ce10ec014834506ae096c3ca805d01fe217c731927f04be0a0477b85dd03ea23743bd840d23863d3c0e580511dbd217e02e85ad0832174498140ff80ba0f241238029011a475442f8f4f00a2013c76f8e970372072c3b6877100161d1c07f809e90bf103442f51d58b5a10642e891d48f2b00a487582471eca4ad43bd87950526097c9e0804f1d1e49fc72d920d1dde05440ae85e3234e3ad417e8f32a783148428784631e8e110c98bc425170d)) (q (ReplayFast.packedGroup 6 0x201c3e491c307b6073401c84a7055a048470840c38a42026c019850f03822bc422e80c3068a0d5c10b825501ba021c2c240c3813600cc0e080e902e205cc08080c31c5e3dcc0f383cd24c6009c12f80430422204646c931c83cf030c7b98f79013600cc0e08af11e9638bc0748f610816183479b40c3813600cc1ab834d0186010c0f38810818703a404d8033020207045788357068a09548d585210a1e117457380c311ee10fc5c38407083a3d9247bcf4708d63d522c2c17102e6009c2ca85a30cc218c2080c2370b0a040447b458580861612080c1c115e223d4080841d0f2338c41208ede8203070408091ab0521040657888f507da04040618b208203090421f8edf1dc61e4408048119022083a47bce2f0482084247ac8f91c51136636083108067451c01942918a42145c287851d1c5609040774033806623d4148809b01d2037457284d90e5e00d41209215263a1dc43ba8747238a23dc810890491ef170402283e70872028c72d804511ed485673182671ded1cbe76582671c9113660748ae5069a0d5c1418033068a23d412a84d90b3e232412091bf1da91366148834d06ae0a0c019809b0a4205c4287817315e2117439784d9004d2bc60b88173079601140134ae5869a0d5c14180330522026c0748e2b1c3a383413384d911ef079c8df44d98a42143c022845d010e2bcc577848315e100ce148809b01d20d5c0b8834d02e600cc8a3828309b23874706846d04ce2bcc47b88d3810e009a26cc34d06ae451c141852100660d1447a82550522026c074850f081e234c22e9215087e2b9476584d91c921774236808d04ce4b2a469c40f02e205cc022802711a6253c120922588da392290aced11cae3bac120846d04ce2d62019d147006523e61208ed080670d5c290850f0796117414880e9069a00ca47ac291013603a4290835702e20d342878173037e4734021845d004e1cbc8a380338506485447a88f91dee392c775841108da018c01948f98bba099c72b8407208e398a47ac8f511f210fc2368e56a42b387470691d588da099c47c514781b6026a397c3cd013603a47158f47087e036c1e68eef06ae0d341418e5b04ce23d2148c09b02e205cc1488f61079a1cbc504c1bf0086009a397cef31c5e026c0748357068a0d3412a82110482036c1418e5f04ce2b84043872e85233bcc04d829114113cde06d8e5e941338bc04d80e90bba01a40b9816f01a6397c133928f0efa236e3cb88da92934c7410848db85260a5411b8241077a084479b804304361612148c357069a07de06d82828187236c715409b81d207dc14880c30135236e2358e3687af3d5472b87851dd504062358486813714840b8816d0a1e05cc7188df91ee63d9401584130792017446d914704823b7c0df91cd08ba3d3c5048949129a026c013804d1d2e040439d808282031f24393810107ad451e7188df91ee63d9446d84130a4205c40b6850f02e6451c76f81bf239a11745048b87129a009c02681dd1d2e040c62b514791b60174209802b02e605bc93d80830b023e1c39d857f0e8a028c73188dd01a60a0477b48db80ba104c015817102e605bc21f8f4f239a3b7c12080830b021cf42bf8797242e11b49708e62818707dc46d8df9018605cc0b883cd0382009c027815f1d2d030e07481f705223dcc6fc8e3102e605c41e688db0382009c0148f4f01863b7c0268e97228e054475e514782e605c41e681c1004e00a47188f7301863b7c0268e97228e057479d40c3883e030c7f451bd8d0619e2866c1631d0940d6041922524f12e2634186fa818746340614ae584822e1a46dc3ed052207dc074817102e638c46fc8f731dee00ac02d88db1f0e2b947a791cd1dbe039c7cb85810afe2372572c05b005610fc20f80830e761ce43e4865507b215fc40c81f515ca398a46dc05b005605c40b9826924f21df43c0879724d20a4c0418241083e3b7c8e68f4e8523236c0fb80e91c620a447c3835702e20d141a681731ca60a24731826b206a473412a8edf04822e24570503583ee37e446d82911ca638c47318f871e9e40d48d58ef6a06b015c211928691b707dc1488357069a3d9446d9034a07b05c40b6804d25f140d60fb8df905223e1c0748e3102e605bc20b860d01a6398a7cfce1d1dfa3bbc3068e4a9e5f00ac0188e28938b13d45fe45b9805e00ac70d429181ba0a442f981f701d238c46fc8f4f005616e476f8fe90b7a1dd493489c50b024b3c02d8e6311023bda4e2c40d21d63d922dccdf9138a3cbc2dc80571102398a2dcc5c3274e10e42f98f4f01061cec3e483d90b723e2c7c9903d1d2d3e4e02693ae9e5f3bdc02d90eb01063d9439c80df0bba39fe32a88191cc510f634586fa852303740fb80e906ae0d1412a8e7f1c6208dc2fe86590b8627140b98171239a3d3c01581bf06ae0d3421e85df1e5e3d9402e8f270522020c39d80df0f920a0c9078f8b0cde16a445a8215077a3cea797c5df079a46742d486c30c9d10f632c85fd0a2e0d347c78f2b1eca178421e4f2b80ba4854184429180ba00ac0418f270e7a097c3cb82909e4f196494d4e7f83ee37e24e2c17302e2473487589c51be210246f649c58846105c7a341f781ba0d5c0b8834502e607dc73f89c51e4e473412a85f29e4f43ac784842508322e82784cdf1081637b24e2ce7f03ee3c246fa8411138a) (q (ReplayFast.packedGroup 6 0xd5c1a680b908da099c1418bfa8e6f16141048efb00ee399c39b8f531e4203ac7c1473780f601dc0388dfd00aa399c760858504123bec06e8e3500923e0c0ab8f3f1e42099c40d877d0f021e5c9348293010608dc0169007059e3a6a2c2c7cb0b0a01c47b484111f05161606e8e35009206fc0b88173239a1cdc013420982e205cc10485851bfa01bc3fc91cd0e6f0f347a984071ed11616104817102e6104c20f8f691ea601f48e642098b0a01d4037807d00f2399c6fe8ec104121f647b44209842a08222c2c0dd1c6a01240df817102e6009c1e68f6908c21614733446181ba035c71a40dd81321f9c733880110123e0c39b8dfd0056016c041873b0f92037424085210a1e026423090210b063d4a06ec7371bfa00ac3f38dcf02ce3b847c1842b0b66037477d805b260a020c8cb879c81bb1f9c733809900ea0372404cefb00ea026a400c7370f971f2c6fe47378fce399c04c87368ff305c40b98a088fcf02643f38dfd0ff211b47b4807101b91fe63fc8efb01721204290850f013211841ab834502da0d3412d8f210506099c4eb8c09013a2d623fcc7e71bfa026403780dc8fcf02e424080990102039a3e5c42b1f051ee613985d708e246622c4c1bb25ca19540fa81f1017a1624098800a8f0b10ac2e993128ee3032c04d47478aca065239bc06b01b91cc603b927e8de3104c7cb45fb9d9e4c7c7a544cf82b23b0a233cf1908d63c52221cf1d08323c52220c47108da3daa1ffc07d24c50f5e3e083be8777148428b850f0a3a397c8e4846b1cb50dd620891f886a70d141ab825b0c460d3404d807d00ee0a0c28b8659278e46c457d8afd09261c5457b42b9919638c2122c02b10bd08260ab8f3e82ef09a4971927881ff026c07f8dd300ee37c403a8de10bba06ec1e480731bb6371c6e88de5003600740b38df90412099413482611c020d4c6fa84110ffe411c7048ded0bbe0f5c30485fd0b82203c2d48e050cca16bc9308807100a20248e188010caa482c98e87f921423b746ef8de905da119c81e85fb1bae1ee4122817705720eec378837487af0d4c6fa8de51ba214841ab83450a1e096c6fe8461048e11045ab435381fe204a104cdd300ea37846f28df900ee37c42ee807300aa006c00681f50ef61df432a87c90f2e20142218dfd019608241a987e70bba49848ca90210b5e38046f68e050bfa177c40743539be2104478484631be908266ed8de11be2145c1a683530a3a382418b84e7099e0bc45f140ff9ba2379404d800d041237c403e8de104ce03fc6fc920d0efa1e5c2218dfd07fe0a4a07fc09b041237c46f2807d1bc2099c6e88055001a0d140b6850f02de37e411082230ba648343be879707ae110c6fe85c3257e0a4c1dc8237036e07b4247849305a203fa221c247052510fe2c1845304b510f652580bb15cd0ffe11b843e87af02e407342098172039c04d83ff1bc201e46ed84cb0a2e14741f684df1ba237941ab834502de082412f826b1c020f5c12d8dfd048e299405d8ba487af178c793420981360ffc6f080791bb6145c28e83ed09be0f5c0fd8209099637446f28357068a096c6fe824715d108261ab80b9069a0a2404d81fb00f237446f2800d041210f421fc2410e6e377a21ec5f31bda10246ed84cb0a2e14741f684df171908261ab80b9069a0a2432c85fd013608240fd80791bb6132c6e880550036003400e83450a1e08dc12a85c303d610fc21e862c887f10e42298ded006e102405187430e8e482c3e58ed307ed0f5e04d80791bb6132c28b851d07da137c1eb8bfe87ff026c6f285dd00aa4a3c32a880507ae20bc6fc43d7882a37e2180c17102da00b42dc92f91c210406270846e81d3018485140c38b820114221409b8066039404d403382023dcc04d803303822bc40808f4b02e205cc18080c30086009c1e68f61081622d2061c1011c5e03a401980c30602178c107825f0136084498e88db0ee10c0604d803303822bc40808f4b0b6238bc074817102e6085c108925f2386201c0438027079a3d8420581e78ba247f2080c09b0066070457880e902e205cc08081e7042e0c041e688d286030c047a78edf1eca10fc01b82410b7a4824203918d07b10c0629085170a1e14741eb83012042411c3e785d10e624c7407743019e8e3b442e8931d0b660ffa0f3c09b0066070457881e711ee0c041ebc411083a3d1a180c8f703ce00cc06185e3041e097c08086390136070457881ef06023d1c1eb85d100c6023423692ca860305cc0b8803303821e1401381010a42143c04d8af106011e1647b80e903ce00cc04d81c115e2030c3c2810106ae0d140218255117210fc81087cb0f9e1eec3988487263a39242368ed491ef00cc06185e3237d22e602188f515c5079e01985210a1e026c0e08af108ba030c3c280e902020d5c0b8834502e63d3c21f81e7079a009c021804104aa3b7c74b824116c9079e7318af11e9e3d94203846d1a5904067188033018604043c28e0d013607045788e2902e205cc20e81e70086009c1e68e2b0b0b11b44a841e783822bc4714841d1c1a05c40b981e7004e0f34715846d1171079e0e08af11c52010470881e724de38f42e7929e83cf01047088e1b068a0d4c71282db056a2bfa080c09b006607045788e290432085c7188e251c36021c01e85b1083a05c40b68173004e0f3471585d124c2) (ReplayFast.packedGroup 6 0x20c39c865524160fdc26381310572392a098c4190ba2026c02a80830e72482c1fb84c70caa0d341ab8283010201fc0b781311dca0ae687290a08263174420c921708da00f428b834d241a3e7c77985fd0cb204c2148c5b107b102fe04d8055001a00f478e8e311cc600ac3c880830e72195405f8ebd00f23bdc2ee8818817f00f478e8e631c62026c00687910c1a3e1c00583530102049403f85e3017e097c099c48b253502fe01e800d0f2218347c385e30bfa015401580830e724b9404685c3018202fc23682371ee607a432c81fb0ca102fe01587990105002e1a9809b00aa00f41ab834d02de48ac2dc843d01061cec39c91c324160a441e480bf04be0a0c102807903f6002c78e8edf1c62398c75e81b90b02090404687270afe292c09983f680170f2404d80550b72020c39c92e5241617441fb88531c92386c752808d017a04cc09a88a900150a467b28f1505221fd476a40bf81360ae40408221040601542dc803d06a610f40418739241602fc2e892170886214c3e54443810200f42fe86510cb2214c9128002817f026c0408221040601e402a85b9007a0d4c21e80830e72482c39d91c300363c7476f8e311cc63af47f485810c1a1fec7a785bb1f0e3e3c05f8f8a887b48ac04d800d088610f420c87918ff2104c7b9443d9eca38ac21584251ec23d1c2f98ec6857316e4915835301360034040803d02de039c3c887bb05721fe41488e5b087a2b823fcc419081a118c7a742b986a616e43c885210a2e026c02a850f0a3a020c39c920b15de0ae43e580ee857316e43dd922b013601540b782b9232e090421e8e628f9739248658ee28f77110c78a8e4f1e3a3c8c2e68477242d1e46040835301ce16e4915809b00aa00f42fe86590be61e442218f1d1e1e020c2d8873b0f920f6432884390b1e4e9a3c8c08106a6039c01e8659245605bc15c8aed14ba09048618e4886a7026c040807701ce020404d807d06a608841a6807706ae0a0c02a800d007a1f6423187911dee3b2c7728e1d0f763baa3c8c09b00aa1e447918f871dc638dc7aa87bb884a465a3c8c5b92456026c02a87bb0f0249a404187cb04e62b843fc88f5084a1e423fccf1d084a3c3a3ddc5d724f207d43cec2731c9d0d4e1a6809b00ee0d5c03e828300f601540068081007a0d4c11187bb0fb2162c3ce8f231e1e3b947278f1d1c421094943479d8f3a1fe47348e631c96437472b47f9895e1ce4934865510161f9c40d92951f0d1f9e77b8efd25e63baa3ecc5fd0bc21964328479d807a162c3ce84251d6240f40a88e8a8f3b1e7475e47cb9cc6109472b47bb8102026c03b80e68f3b40f40a88e968b6f16bc3378e6c895f020c967830086a7026c03b808106a63c740738e21013601dc727807d1dca0154040803d0b6e4a1c2578f228b6f10942c58f0e86a7026c006803d0b8607a41a6807706ae01f41418081095e4f1c073835315f1162e2298582895f0d3404d807706ae01f4141803d0bfa1784328848b8cb2039a230cef304ce397a1f9c04907e5116e365831687e7170c12981e8852b035404d4209868a143c31986310b7e1bea019c0e501c200ca098c6530e1e04a62ef8650807b0824094803d1cce01dc0358130807b04a4104803d1d8201b403d8130807b00f4104808502b237f201ec0b9052a3bec22d8f530412003401e8f7706ae0d141a68f210506099c071825b235a12bc57042958252082403e806f02633da420b8dfc8253116c7a9820900aa003401e8f7706ae0d140b782951bfa118403a807d00f2399c7b48ec10792038c790825b1c6a00ac967808d0e761ce490583f303fe04c44458a8902521c9a1f9cae3235a12ba098c3c900aa07fc0fd81310e4e162c96988ee826304c40998bdd01760fca230c03d1eee235477d82951bfa08242308ec100f63da42ee803d1eee038c7908e3524362062230cefb052a37f41048055007a3ddc0718f211c6a099c01592cf011a162439c445b8412118403e8f6908b617447c1445b8412118403e8f6908b601bc6fe803100aa020c39c920b00f23efc76044619e42116c10480551df60a546fe803109163da42ee8461007a3ddc09280df00fd122e7908efb052a37f4018845b0412015401e8f7700ee01ec7338ec104ce020c39c80e30b12023471a44619d8201cc733873f1031116e14a84231bf90a5601e85b6841300f47bb80dd81c6026a01ec03d01ba038471a403d9bfa10a40b980dd1c6a00f4025816d06ae08241a28257016e10e47708f2108c2399c02b802f0796373c0b3834d01061cec39c873d238619543cb87bb08b63da424584871df60a0c94782670afe07c414a8293039a0a6c1b1838f047227543d7852d0eaa05fa243c17102e6070403e802688b70824770802f08c2399c02b80830e7a1eec0b980dd1c6a00f4025816d06ae0d1412b80b7087211b4243403d84123b847a985bd007a1204287852108b6118473380dd1c6a05b40b9879d1bfa107c02b80830e6e1cec11b87c9016e011c8738e9a8f3b0d5c1a2816d02e600fc12b80b68e6f16f401e8585a4464822104c0dd1c6a05c40b981bf0092082477d85850e6e47340138f53079a3da403485dd0f3a03546fe803111b91e7606e8e3502e601240b887371e4206fc01383cd1ed2082477d8357069a399c14191d48e6f1cdc7b4858504123bec2308e671e42))))) (q (q (q (ReplayFast.packedGroup 6 0x115c0b8816d02e6009c05b81bf046e1cdc766413384124f1c099805701060ae639c92690caa202c90087e68267392c099829180b620c2104c081017204cc06c85cd1de6016c2fd4151801603041e684870092011c03e85b1026200f40a8815f1cf23a4c97984571d3e17f444086591c82015c39b8237041104ce29085170a1e14748e480d91ef104c6060800b026204cc006804b008e012414882bb110200e42d885f702a300340b7880710161f248e1926907b6020c02c81511ce6437c86641518572205201cc16f1da23a2c2d98f550b9a17c440391c30072054487442bb8096012402383cd007a0d4c7688e8b1cae16cc02b80830e7649a48e1880b039a17c415d85cf0b9a3d647ae83011ea90d4e024804706a605bc3e787c90e82201c04191fd00ae01642e78e451cde0c2c92d4353a1a616c41ed91c30bee202c934808300ae392415c8e40860317f433785bf244d0ae608381cc8523002c099804702620a44041805b02be39ea148c00b02660124023804b002604c4060926910160a4415c805b0f090ae6934880b0e761f241e6803d1dd61f9c73d85fd0bc21f448fe8f010b9e16fc782866f0b510a467688ecb0b6206e62e985f0826704c406083cd001600f40b88173090e06e421c845905220ae4041873b0e721f2432a8301240e3b4477581bf1036009c03b8132857305c40b9805500b6009c0df8eca8523002c09881b901820f342438291007a116421c873b24d21f24405920720ea3baa0dcc0c1079a121c098800b02da05cc05b823703721fd43ba92690523020c02d805701ae392a0dcc03d02e605b405b8253079a121c7668ecb00b6174c041873924d21954405881b240247f40dc413181820f340058081007a05b40b98029006200bc0168131090e03bc22c80b7046e094c765874d235206e6099825f0e6103be7688e8b0b860fcc12981ed059e088a060c00b007a03bc0008029006200bc01680c10ba206e4148845911ae3a2c12993af1eb2035c72b903b08da49f2148c16d02e602dc12988291da106e6040803d02da05cc0f380b704a60f2400140ef81de0ae401e835300ba020c39d87c9037210e414881e683730174041873b23861f2401e809902da05cc05b823704a61fd40dc82110793118c7684353807a05b40b98f6108ae036405b8e5b046e094c02b8ed501061dbc3fa40ef857203bc39d808300ba015c06b8e5a81df026401e852102da145c287851d02e61f248e183bb06a6481c21c80b7046e094c3fa81b901dd0eee414803c86a700f446b8f47038e174490b80d708da04ca15cc049008e012c04c816f05721cec041805d00b601647478eef1d6a057486f8f328573235c3e481b90f7a3a3a0dcc5b1078e059c02e85d10106485c39c92692416202c1fb82b90dc21b8c6e581b90e490c0621c845708b23c649038f0e826305b40b981308573156c2e885b124c20f6421792c683cf115c22c8f4a818314840b685170a1e14740b980ef01823d1a099c16d02e6395c0608e48826300a4018802f1e1e3b34060c45904a602da05fc05b001a00a446e400b807a026c006805506a6002c03a80bf018204c470e8eef1dfa00ac93d80831de649a440584630fcd04c604d800b00ea02fc01e8353018204c403981e7005638847158e17026638dc3ca81570b5e38943678e3a83cf174c04d8055001a00f4041873924d21954405920103ce09a478a921708ce118c8fe8f0e83cf026c03984ce8263026c02a8f1d1c623bdc7c3802b2069030604d800d087a03043c88f648183106409840bf8016037c05f803d0bfa026c005807300ea0d4c0f3877101823d9477b8ebd0ffe04a47c740c186a6002c0f3809b00e60154060878124d21f5c041802b1c56385c2e88fbe81830d4c00580bf0ee200f42fe809b00e601d409480c11dde3ad49338f6e8183026c005807300ea015400680c083cf1bc47b984191ec1030601e8133005603043c88ef71d7a1ffc7c741339c62385c70e8e3d08321ffa05fc09b001601cc00680bf0056385c0ab83011c4902fe04d805506a6002c03a8073007a196405f800d02661e4477b8ebd0106177439c86552416428409783f68267026c02a80c188324c6205fcf651c563d84015842b2631002e1a9809b00aa020401e800b017e3d9478a8e5b1c56023409892cf0e721954972920d1dde079c060825f04d63dac2f1813283cf396c78a8e2b007a04c496787390caa4834777873d0f2e170c04d800d0102079c2fe85e30792039a098c42b02623d820f3ce2b1cb600f42208f6120e604c6212858b1e8d02fe01e800b06a6026c02a800d017e10642e8813100f20ae40158083242e1ce439e926924161e5c405843b03ce0eec73484631745079e02a80791c8a1fec73785d1007a170c00e86390bfa079c91385b724c110ee04d8079007a170c006846d08ee079c7558eb91d8617f42f183c98cb2194412f81fb03d20a4e11b829283cf015401e85c300361fec0f383c903de10ec01e8f4b1ef23dfc2fe880f25e23df21e4c1ef0876003400e803d08c63d547ae85fd0cb2193c35892268573174420c803d02ce372470682b90e761ce43e4920b07ea0fdc239847508da38bc2318f2f25de38a215cce17095e055c71241318832026c006803d02623cbc0158e211c1a38747f684631c5d04c6040809b00fe174420c805502de) (ReplayFast.packedGroup 6 0x1e7611583b30c920a443ce85e722fd2356103917e91a7141c9a548cb8dd608bc1ae41df86fe077c45cc69505b909d60b591590f1609d43d748b18d46416a3b0c7610de522a60e8821e84df0cec13782f4914705c4150916291174e64440c7890eb5217e03c820e90a7042c08880269063158c8fa482d870248ea40dc391072629ca03ac213105a01d40a848158f7e456434c8d929027163c96245f58bea20b403c81a28f770d441a183570f7520261a8834305b9200666a812d15191fee15186788ff30b7416f804d03d11fd60fc8b4a8fcf263c4c685a88fb30a8c34391ea8fa314d429c8a1a8f9f1ae48f347cb8542009a3dec6950da51e3e1bf916322ee0a8c2d442ed8d320e743c7427584ea0bb40c746c98c921982362c6c90d891e76142879d05111eee8bb90c706b91ee61c9838f15191e661c887988f3b01d43e64799871e2f923cbc1df04b11e468ad83be8f0b012c1f5477d803e052a3b8c06f04151dbe2b883b50e251d3609281648e7f04540c5473d8c9a16a2362c6c50b511cde1c981948e631efc1df472f8c92196a393c3ad06b91c96100821e8de31dac15d46e3826a157c0c946e183b20892339c5a90c9e081c187464f8d6a1afc2d4463f83b2087a31ec29f21b118ae0e882248c1b08ac12b45fb8c86191c2d440ff881603fa2f6c0610f7116f62e992848b730dbc9de45b7882e3caa2d9c36926d5160620e90468aff12149b3452186d64b7a267c37f2659132e02d92f6853b018494741bd837a0a72257c36f08ad0ae61c182b8852b0dcc14a448b80d217b2243c423253100ee01d87d088eb01b491f42cb86e24dba033c0670ff504ce2e18132817f0b2c05f40558b8a0152239c051235911a62a693a088cf01448034461876619340fe917e88af14dc9df44438a6e45c49df44418b0620a412a443d8226062a21dc531020a0dcc0be43f383f249021ecc6b50d7e18421e4c569075e1c3a1ddc53d091a15f21a9c697097d0c06095914e85f719243c142f98abe04b40c942c7875643ba15dc42f0a5e141215cc6910df10a5629c817e852718ac09142918766192438642718ac61c3c385838d0c7246d40ca42098d6e4aa20f3c3b50ae21e0c387864525510576056838503a20ccc8b7822506a2021404382db021648c20a8c3b508d104ce024825303d904c62df812681ff17442d892490062201c40287c924160f6c27582fe81df0bec19c82f881d717e431e40c18ac646dc0c840bf81e619ca02cc05b24010156027909e808f01b48e7403d801a46fa001c055000601646fa80471ba603fc01e8df9084e02fc6f8846d00c6174441483f5116237b205fc00300aa01646fa8df9084e37940238dd301fe00f40b68173079a02fc2438de104ce03ac9068ded0efa11643cb8293016d02fe6fa8df9084e379407f800d009637b407591ab1bc1016602a8058808f000c023805580aa01ac14a4055817e00cc037808500da01c407285170a3a137c1a68357050603047b080551d72132c57a40c1881e109c7b240bf80660d5c28b834d0a3a05bc038806f00da021414184df15de29447558ea704ce391203ec069058d016600180e301fd01562308f18808f035c07f403982e205cc45088a3004d00a606b809a801705142704003800610b4001800b007a20a47a7841f01c63dca001c00b00063c741dd8f4f006200e477b80471eca00a42ee805b010602fc73f87388053000c01c8ef700b6002c1dd8f4f0062020401e802901063b7c39d85c307e6094c0f687c904460b3c1688e970fa23e2a023c00300723bdc02d800b1e3a0eec7a78031007a05b40b98047001a01dc0148e6301063b7c39d873904a61f2432a80b7251e10e47694047879a000c005817102e6011c76f81bf0092009a023c00b0072000c77b805b07763d3c01880830e76470c3e485bd00520f6c0e68047020e3a5a01cc003001605bc02a83cd090e011c74b815d00723cec02c90df1d7900e6001800b07763d3c02a83cd090e012476f85bd008e00e474b405587763d3c018803d02da05cc7b2805d00aa3b7c1298049016e10e422b80831ee61cec3e483d901ae15fc731846d242d015602e83bb1e9e00a40238e970b7a017401cc03101061cec3e4924280530eec7a785bd006205b40b980830e6e1cec11b87c90c7e02da001c00b010200f40b6817301820f340988039005200c4017802d090e079c07780b702a2094c001403982620304005803d0266015401c82bb00aa0f341f6848700962e8201cc00b018204cc1e6807d090e012c0238049007101f600580c1026204cc02a803d02e205cc03e91cd02a208447bc8f191de616cc148407d9dd6082402d807d010505462e0844c80fb3c3c9e382b880ab00f40f3809902ce05b40b9800d00aa01f403b80b70602094c2318ed10106373477582711cad04ce09880c1001600f41ab816d069a05cc1e981510266003402a807705060c0422b87d9016e08dc12980830e6e3b3439782b886033c641a98ef28267054409880c1001600f409982bb86023bcc02d82ba86030d5c1a687d901b20a0a15dc3010ba60aec46e83539cbe1cfc40d42bb807a0d5c1a682ba860300f41ab834d1dca3c6402d85d305771f6446e8282826705442d883d3026203041e6800b01020d5c1a6828502663b9478c8f2300b60aec02482211ca61e7457742bb807a)) (q (ReplayFast.packedGroup 6 0x181277ecefd191d23de19988f69f6f151c25e4e1b876a05b437383891c3519de1da8af50516052a183c3070ced3a3e1c78e8e855719f40848fb683d707ac00c85930555437e0e280230036051c18b50dd8c521a3437c4af182de1b9c8bb8af08cef03dc33b50d998fe13ac64246778cee0aaa765c29b1ce70e6473942af82d205ac4d3424b8a8a12ea0c0c169055e092c0c0443d82563b2a059c547070a02cc21e4e35873638d286bc67b1ddd3c060818f00a1a711a451f4e019c02064a866c6c1028d431e1be8ef387463bca861c29b1ddd428e1be83dca13f0d841605075820e3dda839c04d04a9413633d903a8b1b0a941f941bb837616340f9504797a60c6c5f2503da3063dfa81dc6a30da13e7e3598f9ea06f1acc24f84dca0433f1420a8fc2a00f19ec3684fc98d661af49ae4fbf820e0b027cfc6bd0c213e5e13082f28ceb179433a4f8f8e0a1a8c75c4f8b8eca1eac5774f8787320e846704f8384520da43914aef85360c745774f7f86da1bca7bec58f0b8637c27bcc59b25010fce19683f29eef1d8c3d082c09ee70c741604f6f801e007c08f42b38f0e1c8c159824c9ed71b0436a4b89870e2e227b4c31b0f213d961c3835c9ec30cb41874f5d83aa0962747c31b1d1d3d6612a85fd0b8618b2777c36b1dde3a2a7aac6b924e93d4e35785209e9f0c7417b4f4b8eae1482227c5430a46113c2614f478132095279fc39725491e961b581690f3e1e943d787351e7713fc29047b182060dac0b48f2f057a13fc3d84f37a3121482799c521072e1d7614d875c9e5f0dac0818e790a413cae1d48ede9d270dac74591891d25399e3118e670df13c9e153830e857f0a6c15f4f238e2e2b5a251c4a30cf13c861cd8e350d4e04bc4234f198dd20aa41ae4f158aba15846c54f0f863a0af271ac55d1c6909be13787049e131824782c67b0de53c060838a309dfb0c6c66f4efb8d4615bc93a4293870e0a4a77bc1bf0382087a71dce3b13213bce19583c487bb15141ee4eb986760a6475c4eef821239b2775c6210ded3b961c7839519c1189e2a486269d7b087c75e82229dc7157c6db4ee1874a3b7e19a83c48c4f189c76ec68d0ded1b2e1d786ca9dab152409186fb0c2a189c86b4ed387460ca41e24de184020c4a3f5c34106210ad634786f685630eb46f0424b856a0ac43f5824a855f0da41574ed185361d7422b47b18f461ec24c7c3a10aca0e940fc83291da21da442583c506820d0c187898f05093b4619483a10aca1d1c0c980b9024a3b1e76382c69d9f0e8c35d91549d9b18e432d4ecb87321e9c8ac82f3031e07bc05c82829d8f0d441f94ec38eaa1d643d787a327013b0611c87ae855f1d543ad87af0f120aba75ec043273d3ae618781ef04ed0abe19d82af04953ad611c833c9d630e4c1df4eab8cf61b4a74dc2550b863a6a181c30305053a9e152835c9d4b0a9c74fc68509353a6e02181ea9d2f040c5d04e8f9d1e1f12749c109270d1a4e34986850e793a3e9db83be9d170dac299810902f939fe02081188dc70e643714e7b80a2487273cc7590f460af2739c1350abe0bdc99e81929cdf1e8c3b24e6da3120b02734c6930b512fee29c837317f60a52733c25b04ae01249224e638d460bda39ec64b0e79397e16f804d05b9396e2b283a103251d1e1d087469caf0f8408b919e9ca7011422f41e983d2010c16d4e4f8d2e4c9a26cc12509b12b965728b189c9714440d14e49871e0efa722c4f11a313906097812b159938f60f7812505e5044608881e305c138ee49e8717132507a616d8e1103d138de0fe82869c6b1a9c3824e31853e1a5434386728d571bac355413d827a04dc0134e2f9c4a01e41414e2b86ee46e2714c54322b9389614482830f9b178c3e64e2187064d9270ec5432395386e8bb88dd8a9a05b49b688dd0bfa1e0a578c5490246185446e496d875a2bc24b5c96b12da009a416c6971059045634b8547022917d633d85f49c2f0ebc9ba4e1185b6171c16f4e0d875a0c3a57dc3ad15f51c9e14f87269c132f0438b8bc2822b04548ae4e058ed20cf2700c7650ea605926fec6391bf3212c3824df5931e1b4a6f8c21f044a01bc8d34881a09a092481b424f9102093a6f6c56f034537a635d83109bc315bc0a081a29bbf22041254bfb8ebe2fea6edc3a90789375e1ce839f15b1374e0b4875c9ba319143864dcd8a6637326e7c53306ca3736082817c91bb1b9482d87830ae2177c46e4dcb87d64c6c02582549b931e9c179469b86fe1a6c31486f89b8f188c32d4d2d86e645823fdc49f0d661a1c3fd4c09853e0c325fdc83f0de52e967e486ef1f8d2e8e1a8825497430dcc89a916085930b241ae4b878f4e1d525b2c29f0d760c3a5acc6a30e092d5e99c820d0e192c8603787cc95ff089410f806f24712bf603790e295f704f49a2478f87661e3a57ac6bb20b52bc6360814106212bbe09582f68e7f151c39f4ae98aca47d2573c20d0ef2082c03c84e295cb0c7c58647738ee61a0203ac571076a01d2365c6cb0e252b8e092819295c30e0c46d4a6586ca0d8c4e54a098c460ae24ebc5df0d99263e35186390e0926360e882588f1f1934325878e920b1aec0a686fa91f31a4423448f78d2a076417048f58c4a09620f3c7830c82079a477c62326d923768b5811c8beb071c16e407580ea17d43b748db8c42048a46bc1c50f95) (q (ReplayFast.packedGroup 6 0x197460e407d8dd61b9c032925d05d249e42e581f10d5a3e2201dc0d50caa086c10b86eb069e1b9c1aa807d00760c3405e85d3241a0b3437485150dce146c7578e4700d60fdc76487ef1d6e137c03486cd24f2177c76247ef8bca40fa1fbc5150a361a8c17592b909c207cc75b826923f63b12166c06524ba499c0fa92791e863d1412f83c6817b00ec10b8ea90436056c774403b842e17dc40387c9017a172c2e9803b263102f610b821b01aa01f432a86e90dce0b3405e920d080a0b9c0fb83f70f8f17943c9c4db0d990fde905865524f21014173920d0a3e1ba428a850d0dce146c1fb86cd0bbe036c8e443f7898e0fdc06d8e5c83ef086c0fb80db1ca907de06a8655245e036c73840bd859a085c10d80d500fa02f43e387930dd60d641a786e70bbe07dc32b47c7a1961f1a3c9c2171de2035490585d91e0d02f610b821b1dd20b3406a807d0bee201c3e492e500860d3c1aa81bf23d20c3c01d80bd02c239f205ec5e11dfe0f340368047234a4ec40c6808b018a393413580bc8077085c1e680430dd61ba4286851b037e06ec2d48eed0b8e0764781803b1cfa03c482042cd859a47a410b821b01aa01f432a87ef01b61e4a3f7c2171de2018c3e3c0db1c991e4e90680691cb917e62f08656859b086c36c407d8caa0d3c1aa8ee71e1a174c03e830f1e5a0bac91790a103e6018478b8e510dce1f4c65a8f250c7632a203ec6551e1a0b34756920b00fa47a478b407d8dce122c850882104be0b9c26392831e4a01f406d8e5081ab201406a85f71e3d035640287c70436085c1a783550bee3cf477c80d51ece01a42fc86a30ffe0bac917830f1d7e47dc3c087d71042131c0a481991cca11b43bfc0e51ee9199e37586e9037e06ec2d48f510b8e00ec7c645f9843620142fb85f91e7a1e4c94945f99f22085c77c86eb0dce097c1348f89078f177c32b41bb8dd61ba40df83cb0b9216a206ac2171df2086c37583590a3e0d6c28a834f0a1a146c0df83cd263e3d440dd8f910cea171c25d8f8d0956483c01b8e3301aa0a0c732826717f906ee10b821b263e3d441e383cd1df23cf437586e9069e1b9c1aa81bf0d46176c175830f263616a42d585c30b8e3e147c6866703763e242fc86ad84be195a2fccef905d6176c03881f30efe1fbc95786ac837709a42fc81baa6373be41758359069e178498d531f879a3be479e86eb06b2147c374835b0a2a0d3c2868355037e172433a85a91f220c3c2f082eb26370a147c4826917b94c662e885d31de11e568658e5d1c9a1e5473550cba41619549068eff21963bc298bcf671ea210346fd4f5b8b6216bc7ad53158b8a4aa2989c33123714c262f18220a60b0e4c1b0829b077e43bc3df4df98aca0e7c34c863b0ed237e2181c35106051e3e373878ea6070e0c29f9364a5f30ea4387516386fe458c4658650a5b701b496d44d789ae4bea97bc8ab115e0c6c45252f3805e020a977c05b010520862ee8820a5c749dc14152e1a5c21b0435d8d52a5c332b435c8cb4a5bf1c5c6ae52d383562aa2965c71919294b1e07e84c0a58b2ec43058d68a57f159c99552b58a763b5c25d52b38a8612ea107c06f041d4ac61d4837707894aa629d915ca54b34b43578192a53f148435782f8a533188415a529586fa236a948c3b30e194a3e30a9290a50f02ec8da528586d605f20cbc3a1032d490e9218425083243fa46ec38911b92d961938b6491530ccc454437580c60dd2911c365244543761c390dc9e2b155c78a47d18a561f42251c36b27650aa615484a2a5030d5c0018609068a096a2c4c05f0b11110e1b78442a33701ec8cd527f89f213d4675527d87362f6a78cc1711e3149ee27c84f51a8549be1ca8391071e2faa931c36f02fd498619f8310a4470dbc911497792ee2564274895492ef13b42798976a4ab155c2ac855315a5492e2e283eaa4930e4c17c47858bd216a222cc4590f093f3640684dc9f973f2c2058fcca487440c2069108a4834474206911e9f833f147e0840b1f8548ee1b7817ca4570d2419f82dca44b03d408d521b837e486a911c37317051cfe1c0873ea08b12748224fff85463ffa393c16f0e4d48761b2817ea437070c12b4c0b8a52149c60552179f32117a90ac4f51a5d406e1218241203528d627a8a34a41313d42778d0ea40f13d42778da2a40313d468b51fd8a5a14a42938a16a3f30f9c00985a8a3cf1b8c49d40ab8156009a822c2a1208926ee295852d137547562cb85a50c69072e2c781caa3530b3c8d451cb8d3e0b728e2c52b0a5a14a450f445786e2115a8dbc5c107c51e162e087849497292c52751ad86ca0d8c1b389cea3570d441a182e2a353160c16884c0a33f45648fa47cba2ee1f2c1ae519989f23012526c38f05e9292e526828f14951df600b877ca27f182c1b8913ea32f3a2c35786e2a1df0e740b590ee9cd31a147344af1876a2bc215ac545056946561ca839315b13b0e0b481091d863a2a8c6c6e3190946261ce82f8860f05bc18381a2a30711a49b1936ca2c316fc31847b185361ec28aac47326ee492c22f51478a8a1a2437d4e79821239e4745513585360dac0818ae91cde0af2877d1590f4e1ebc0c7826d05e543a614d8f82a1cf16fc3694e418402088a400ce4110013e2e1cc8f8a84bb0cb40fc825d058d43962e386a0a1c7170c0f64307860e0d72302c01f054a) (ReplayFast.packedGroup 6 0x1a493c8e030916097c00385df1c16482c20585d8800f1bac37386568003016401d81010122201432a85d30dd61ba40df83cd03b600042f081f1037616a412f8def0b8e07d400384ab1c0d000601d81010ba601646f38091100a19540dc82e70dd21b9c701927900ca377400087c71c15000602c803b1c06030c6f38091100a195493c800104d204041ac834f050a076c40b85d30dce1a8c38186d101d630cc06c8dff0cc2162c6f741db80b200ec061810106660d641a38421084e37bc6fb85c9089a10fc23341b983e6428412f82691be607c47014091820217dc02c803b012237bc08085d30bde16b46ff858b084e37da048d2030201016602c8655100a024408041538b62109494e4091885a20ba02cc05b0202030c02c842b084a106419980911e2204cc78d4091a41a49e404881331e92054c7ab413380e6119a048cf7b1ec61f4c730407380a20d641a381da80b30404061807301220164417409180620362039c101012206e4405926904a6016602d8101012204cc4059269100a482c93c920d0ba61014173805904be3d5c72c81f724ce3acc03981f11e92208426391cf010600b474641f79eae1bac37383c71ebd06e67ad81b88267174c02d93211e2103662d886e90dca0b442e386a1094e0f6c8c381b88123040406181bb0122036409985e123be3c92099c0d91e2e4bc479485c90dd21b9416886a10972057c74140d98376174c02d840505ce2014405920b24d2036479285e10bbe3c5c796921924ce3ab40fb8e5108da4b3c78d92d91c4503662658e51101649a402d80830056035c711409180b604042e980c324f2036404882d1059e3e7475085af005a17c440192ee8123016c93c920d1cd617241e585d3080a1bac28f835b0a2a14340df829d1f4219d47b69257261638e40998f950b7a20149058821025e3b140398090853b016c93c920d1cd606ec35192670bd63b1403b80911c72495c985409180b604cc0488f95239a16f4078880b1d4249a497640d9820217dc08080c30ba6016c202920d01b206ec2ef829d00b2097c92b83f724ce4c2c17386e7100a482c41084c70ca60ccc272814f07f2383a272ce1907f304cc33143f780b64c2c1738e711c7e020c0168ea3059e04cc0f285bd100a482c41084c7025e3b2403991ce853b06ec2ef85e1241a39747b892671d6e495c039805b2616020c716802d01221cac74840d98202483402d9279053a202c934930b01b2016412f80c306b20d1c37386530cb24b64166c25b0666119a06cce6b01b238e214ec5f70201094e01892ee82a71bac1ac834f0dce17843e982830cad040608081531d7d076e96c846304b5054e01d81591bf50406061832d06663be401d8dfb1e3e04047a8803102a6108c97783cd007637ec02d86eb0dd206fc39d87390f92195493c8f890bc216a433385ab03b63a6494e80f12459054e6fd8f5100623be47b3931702a61774018805b0dce4bbc39c8655241607d4410825f098e4a0c1848f9082a73be402d8f1f206a3e22080cef900b63c7c0dd8467046e054c2ef810082a73be406a8f670376014402d8f1f06b20d1c2f581531c66096c2318f7508264c2c7f687391cca07de9058821098e4aaa0a9c0d51ece06ec2e58051079606fc12980e300b63c7c3738f7508263fb473280730122009c0788e99005a020c39c86550cc649940fa410182ee3e2206ac1bb0bc23e2411b805b02ee3c7a061c03b044502f68f6882080fb16b42f7403b842e086c01d807d018603548a68355069e0c3402183590dd21454373851b09be02f436685c907ce177c1428101082a3c5c7788eb71eda0ba4134842717ce2f8c7b1848d09da2f92080c4151e690356061807d0076086c06a80bd082a3e6479a8eb702a63a4425c86d681ab030c28a851b0201030e061803b00fa108421380e51e99030e10b80c30376178401d80430b920f9c272821b23d201f421380e506b20d3c1428355061e3e0478d8ef51e723dec175826917ce463c8ec81ec818701f401d80e5082a109c7b140bd882a10847a4407d8076086c10b8f3d1df23c7c03e8f6700d2177405e80d505ce0bac7c881f70b1e177c7c492790f021f5c14e804706b20d1c286851b0812103c7a88f751f32030c22684bf04b61a5c233429d898e0fe4235877e83ef06ec2048f5081ab3d9c1a7835501aa0c3c35f81bb1ea2101c3bf40d59ece3c7c77c8359069e03947ba80db05063994133846d17bd02f678f821b1e7a0ef410b8ef904363cf475f82e9069e0d641aa830d01b60a0c78f8e6504ce0d1c1e28bda80fb3c7c10b8ef9043602f403e80db1df23cf475f82e906aa0d3c1868359050607c407280d483e31bac37385f8817b085c77c821b1e7a1bac1ac834f0dce0d548f48f91061e0bac05e80db050603942fc80d59eea39947c4847117bd02f678f82171df201f613482671f121f4c732403b807602f403e8f66817b00ec06a8655042e3be478f920b0dce01a42ee848b2142208493c829d04be0b9c0fb84c725063e2203ec03b01aa195410d8f3d042e3be478f807d1d7e1ba437380bd1cca099c030829d03e248bc2e582e70f263e4205ec217043600ec78f931f079a035432a8f3d1df21bac1ac851f06b614541a7850d037e1f4c1428f8901ca175c13481f3017a0bac33a8f90817b3d44286851b0b86171c7c684bb0956)))) (q (q (ReplayFast.packedGroup 6 0x2622333c4f90e36258c1ee897689cb0ecc27241b9870e4642080c101029e06e22fbc3b5051506e649b80e50bee22d2080c101075206e41be8edf0ccd06e608081b9066a199e0a788b4837304041d4828b035e009400e8ddb06ee06a40a385f10cce16740dc83350cc219246f8466790fa26ec42c88ad117a0e6494f88a68bf30d0c6ed45f7866a06e411245f1875e0cac35d85ef8fd63bca2eec39d253d17661bb85d1875216d22e7c3770b69171e14d8f2e8b7b0c8c95845b586620f122d8c699085e02ec24291b48b5f151c25d45ad8c424db22cac7f30232130a2c5c3870c461be22c2c387261d0fc61f892411f9d1506147851f84520bb605d82ec8a3702bc39f450d8fe6046a276c6232709139632482888997188c30644b987520a2a255c12b20c1121e2b1816b092e1bc49244473878a0d2401844718a9602bc0c5446d87960f447db446b8a9a038c22ac38903151136071873e887f0c8c3f644138a8e130a1e7c377079d0fe62a48e2087ef1a441c182de87eb0a7c1d78de887e33f2c20c842522310f6e0a7895c879f0a7c19182de878f0e8c186435b8666074417043098172064217fc7e30ea90b3e8ac819082ef0ebc5b24101829e24da06ec75f0575027e0a7809f036a24da04fc14f02ee007406e857b0202027c37289670e2e258a0bbc14f12a2257c0a782cf12ce0e5438b89630a7e4c0c0bb857d121e25542b3856b12b2223c17f81b110d10bfe299929e859f053c2b483bb0afa2534292853f0a8214ec217896310d2255436e8169018625642ad84970f6a1d5421d42cd8a7e0a3214ec56709bd094e88590cf04924022125c7151285080e1d29210829f053c1e682030812108420d9136848b442421090fe84070f341e58203224e109c8924203882a103c89541fd8ace15f20a7c0e507960f340a781f7882e10b4211912683e715b429141778d1e05da0a7c3cb029e07c620484151fa9053e1e683cb029d076e1bc91b883770cbc95841b98b2a005406c8f2b06ee07b20bbc3cb07a2092a0abc37d1e55054e046909a818715b4061414f9fa204ce2108fdc82030f3c1e8857b0af2148a07fc0ff1fa2103c7e940ff883610247ed40eb853e0dfc9ab40d986f23caa06ac3772625030e1e683d12519027e373856922d502462b483ba810717f4300828880e7163c2cc863080d7041c08189b280d32c0408289ae80af015c215808280bb0174017858480cf490c7e0405588b201540c540598b76090446c925e80a346449b6853f036d00ee35e84dc80631a5c16f402b82ea06da003c02b25cd000600380010dca1b9c5958b2d0e2a1c5c588402da4a22c7c58c8715163900ae02692ac800f00b40158007262e37ec7b3841300a23dd2016c0070056484c0168419081601646f7402d800e00ac9098df31ec610940288f488057001c072802b01ca00ec003800108e6160c11b834f06b201ac0378283068e1b9c9808653005a3d8c72e8ef11e2e3db42388066805b0d3c1ac82830dce194c016803080cf099c60b4031869e0d641418f1f0dce194c0188ef51c9a3bfc236826b182d00c6373865300623984735826908d6305a018c6e70ca63e24133847715e500b62088f1b1cc23bd40188f7a805700ac20d84091ec500ae7a4840f1e99001e01580670002001a015c02b085a3d440df85c9005a3be400080d508e5019e0158def1bf6109c02ccdf700a30004039847280770004836403180c205da015c4210002108c6fd800780e241b2000c00124ee00ac0038001042a058c79a402d8dd61ba41e687848057001c000803b24ee37ca003c001042a001c2e386da800f00ec0038001042a00ac0df8deb1bce1bac3748347069e0f141de893723c216a2015c03b000e10546fd40078002001c10a81631e79001e20c85f70062000400381bb0bce080c10081fd0dd61ba42e483cb244e10642e8880524160bfc263880b24d200ac20c85d100ba201490583f505fe131c235846d02ae39ac0a78ec480570174041802b005a0164092814b00a203c496c8e9480b3016471f80671c31016602c806725b23e0202cd2d91d75014670a91cf1c3100c600080070dd61ba42e483cb244e014420c85d100ba08547a185f7100a482c1fa846b1e724b642318e27048a3d02003c4190ba20174000821502c64c8479840018002040401d8de3000e3bb4061803101fe3bc2018c3cd084a1bac28f835b0a2a14340df80311e0e19d42e38f03218a121a018c4250b6200c437486e50b9e16d426688071cfa1f241678153241e129c8728f02800f00ec0008de3018604041ac83470b92001c77880591dea162c22682cc80b310ac0dd85e11dfe01448ef88070e8a05640af8ea91cfa03c403d82cf0232473423381750306022c11b8e1f0056027a003c1bb00a200ec0008de30202017420c80071dea41bc2358eff0bbe3c1c8008308800f00040808ee70076378c20c83ed0376001c015802d1c3e39f422a80551e0616bc412880524160c2478385df01be1e52003c001020200ec6f1841900ba06ec2db80831e0e49a42ef880b23be3bfa000c101018600ec02c8333000203646f78007242604cc6fb400780b200ec0808091100a19546f380011be601a493c8e030916097c00385df1c16499c6ee85d3241a37540dc82e724160fc441040d980b200ec6f381010122201432a80011be6) (ReplayFast.packedGroup 6 0x23fa6f1c89b0762240a0d0c36b02061484745817b0a4a14dc11f81a107ba46444b488df0c4a25ea0d0c89b132225bc4ca81a1077537762b68f549bab1ae484442e980463284588801b05d2051417583a722ee1b9437382eb063a247c48e81ad0e2a2462175c31d063e242a174c0230026328408c8b110382070c0e2816105d20d741c6831d063e242c1d283a7075223a4442891f02561594574905d0ed20bac425905f04d21c12174ce7d05d239da588c16d19422c4477b8023002605b408c8857114a22ac081831d1d092c461a6816f0382006c01181c5162132860098023038a06fc16e82db0d2e046a5efc1c5037e4dec4844bb582da1b941c4917696cb46fc2714b3d8ad24e4a590c717118d2c7e2ac85650ac6365a58ec7190e2e2642588c30d160343341874af3923a0c844a04a8f85363d3a303c6b70d62205c15a451386363b2a285c60f0a1646c4283851323220d0c303450b867e0d2c8c8850b0c0d27de36291e28d8f1b1c4cd49bb8636430a014c17102e6009c01493b493670a24093828281ff07dc07f497783e23f424aec29f26c124be10b8b20830f328438d8cdd030e25dc66b41878d7215a44cd818711bb1264200916909c1061e2b486b925f232840c389f720b62a3c14583b317ce33446e78cc70f23258c3aa44e984664a3a0c4c395136633920c3ccc7030e06c466e81af19421c6438d88dd19ca338c54788f907120e4c620836109d2121465d89bb05262f9c5ba83210d320a3c3c84187835e32840d88cdd030e02bc65d871b19c6038c0c1818908d21a3c7108cd11882041c663848520f9061e0c381b119ba06bc65087190e363394671846907ba4db42df8cd1015e32ec0568b750c620a3c2fe8be712ba4e2a46ec1b119ba06bc650892f0e321c6c67288dd19c526ee0d88cdd035e3284497871b19c621f435b864d2521112e29783d508951b0e36386c30b5126ce4bb905b0d72335a4afc2b31efd13a64af8b750e323394497871b19c62374547838907ba3344234868326da16fc2a686e502da062c4d98cbb10fa1adc2748cd7133618e4326854117cd26ce668843912ba18c42fe85ff0e16148c35c930c92bf1c64672892f0e36338c46e8a8f07120f74668936d08d216fc30b895f052608241d98cbb17ce10bc05d895d04e10f6e11583da935f08ac8d083db850645d41ed82548e5b12fc39684ba933715b438549898a9a4db4234890f22c125764c48a8f0ad615bc4ae8cdc9313331c4cd8cdd0ace262466b499b933633942b6895c933715d40c687010ae6159c27a8cdc931315a40da8ce519421b7c24349858a7e159c2be82b50d1e4aa496e804f08c525de2788cb092cf2f9c4b1d1590d31257e1c3892f12b233741ee828b19a225762748cd692b315a429f870f023a46c24aad2870d311dc617e877092a314ec95a857d0a221cb425f494d96362d4c38b8b508a1f1bec283850f0e1e45dc10449479696250e58d871b16a124de2cc8327053e166c2c78672921f0e1c5c490dd2322185c2d4411d8bbe46442fe811c91b31aec1e448d780ee4702461c3dd056a0d0419f91eb0e1a191440b44018ace100237fc5c50dfd02562ff8095086d005600a91f8917b005446b47cb802a1f2a45ac015228d214e00a8852915b0054734413d802a04f2453c0151f3d223e00a8fc890fb005476a4869802a38c239ec0150e791a4e00a86928f1f00543c747bb802a1eea0f3c01503cd1b1600a86c490b300549af4209802a08221ecc01507b1049e00a812682630054098415d802a0572417c01526b919ce00a86728bf700542fd464f802a193a412c0152761208600a93b8902f00549d54611802a1842345c0150d15204600a91a2901700549aa4807802a48c2401c015244d1a2600a86888dfb005437e411d802a04722d4c0150b51009e00a80268fff15b435c870a8fdf470c98e47ed808a0f9202dc05b25e51fae7c187c08fd3469419286368faf3634612863b1b751f261b9809d22f119d61a8834305b502ae120881080d7005405380aa80d301ac03445a38b462cfc2778b3c8b4713d42758b4288db482406143db802a170c093424b802249620c2c0cd036d030e68884eb1a31007627a8bb4802b168c00e81ab034a00541ed409f819a0ec48d0401d813e007433a409f8b46030c04f83db036e11b40c283dd0495168e04f85a28f8f041491d479587621fa23c2c6c107a1005600e80c3002a092a395c5690e1517be1d18784804b0ea401243cd815a09520a7c0fd02f9030e0da83db0e56030c2f7814f079917be0da85ef07b5168e2d183da8f270dbc6e6478586464a2a3c0c3a105f11dfe1be8ede8e8b0ea4386472b829e257a378c249048244421e6c3cd07b519d604f83da8bdf428c2d1c14f09ea25522cec54d0d1e165608f818a89cf1e44924443f86ee10fa1e6c9630e2a259a125c24b13361c6c4a3424b8e32092a012c37d0789007600e83b50bdd007600e802509ce05141e680c30b29139e06185a30b3a009400e83af0d760a2c38681470ca2230c1e8c32d27290f361e683d10ada1ae4273466791f206da2f7c0c305161656277898482030cac2f740c3818604044bb43cb877206da080c1010cce19d400ac025002a0f2c1e885450d1e165233ac14f0e36258a333c0c30cce0e2433a46678cce0402356c3ef08f119d608084ef0e36)) (q (ReplayFast.packedGroup 6 0x225c49688ff07862462090c5390a41042633d846900260084014833f0df6152405b85250046428c09083a507460ea41d3838d043a16d448f8933113a241c4b8887912fe0da414d816b045249cc04e81090eaa384c3d745b58046004c09085b5110a24244888861013a00cc93145b58dbe0da42da88911126221c441885524e60a6c1148dd28b6b0da436f816b0b6a21bc47d892912d208a476845b582d60da436f81bf0b6a23ac4928863045249cc04e81090eaa4a9c7f945b582d60da436f81bf05360f0c42e88f31d16042404e87551fe63b047fa43c3853605ac36f8f8305d31d8c574421d80520e8c1d483a711ce233443f88cf11be216c01cce8b00671d548ac8ae8805300a401c83350066002c37286e7118a059e46381238e2a22fa01cc029068e0f12019c029068e16d2014c0130386006c0e2802100520df45da835d0006026c3048123016d00a601c80290386006c0e283c3006500e601480390386006c0e2803380660d7201ccef705d100a610e80130386006c0e2835d078a026c014809902ce05b40b7801300360cd4195833110f6215c462889f007222ac452836f0dba0a54114839d0eb92256066828286f713e44b0421d838206fc10e82e9918a0dec42b853906ee22941e181a9036a21ec45f85210ab21d548ac91f505d222aa10ec3c30439019e0e081bf0442019c4594867874e0df48bb448d8382006c01181c5028e38340a542e98382006c01181c507462c0417443c78d4e39ca174c1c1038a0f1a155c59f003646fa137c6a7151d068629a8f0481d30a6c749400b8362002c174800b036206d40d0826f02062454485891d0a7603a42b482aa84df0684437886510ee14ec38b887910ea15a4047c4930af9002e0d881b50356023c01180130232002c437889510e213c4433400b836206d40d5808f0046004c08c81a1091a002c4a08939111234b43aa9159112a09bc49d88d905f20e844a2400b8356002c449889b0a761c5c44e85690afa124c44c400b801625f444a898709e2258244ac53b0b4a167c2cb85a70ace12642be84bd091e0052005c3930356167c00d87170a724a7c0058493237e25ec4cb89830d721002005c00b131625d42b484ab8a7615f2005c01b0046159c2be85090a7625fc46c86b9001512360d089151216221448e853b1a5a1d548ac9249122e159c155c57d0926246a047c1a10046004c08c859f0036023c432887709d61c5c438887911b21ae40a28b64811f023c48588851b9e1d548ac82ab121247d42b189128557068448e88d901d31c5c48f408f8b2e169c0d084a70d420dac74587550eae1cd48ac87a70f820aac33e8af31282226c1c99249077e261c04786c10daa0cb4462408f91360e4c1b581690382006c0118145126204ac14d91f50f8a39d482e818f067a158c2ed808f01d10aae745875f107e14cc2cb85a70342129c350801b00460aac0a2906b091a04ac4dd8888891b0dac0d0892112621c5c37989330c12061c249866285573a2c275875522b2004c00d88d9091a250449d8889128a1b0472d86d502b20cb404482aa891b0c84843832d08c72c8446242e9820a041c43041a183620684009802302321234255889506d60ba408181b51272118c04c817b0eaa456492480e311f9118e2558463095622ea231c3930a7e15f42b38975253e25ec29b846312d122ee0e081bf01ca088445d42e989ee13ac1b58dcd0eaa45640da88fd05d2037c33d894f126a26ec34c8923121a23c247ec53f0afa0b342a88567131647d449589730e8e1a6405c88fd121b0eac9da48958046004c08c84ab112a21ba255c53f0955225627b8866891b008c0098119035614fc246889309571a3c25f82e91dad123627b888c88c714fc1dd848d0c424d2a137d1e71241068629f80130046118c2be85110342245434793a5246506860d0826e88c7068448b82e90d1e13ac48a41a18a7e004c01185670afa0ba40d0868f023d0ba629f85a50b2e1bdc9a18493091e18c2137c4eb122d068600981a1122a13dc48641a18a7e0ad434784c1097e118c76b419f9942067c77b88a4833f067c77b8856833f070c58881c50046004c650811905d2040c744835d038241e41b581690536006c0d0826f033e0514830812b025e0bc444e8dd51129067e1c681c120f23a1c1d883b5033e241c812826d04ce0f5e39183d684df09bc1d383b5128909be00d8023028a4184095889d075222220d0c1030046004c650811905d2070c58881c51d120d741c681c120f206fc8388e8706d605a414d859f0b4e1c040d0826f09563a4c69687150eaa1d648ac87af0f462ba4160867b1bc6224c44b92a90d9a1b526f1c1c11bd241e2137c2e90046004c650811902063a1c0df9071038241e40e18b11038a3a241ae81a1071a0dac0b4829b07ba378c33d86fb0a4a14fc290875522b221043d387af15d209bc6f4c3a70762067c476826d204909be1c681c120f2006c01181451112225c83083a50aae0bc413788829bc70dac081829b05823bbc3cf893922b20e9c57488928957006c0118941074e0514255889a83430e341b581030536070c0df87170e3206843aa879f0f7e14840bd909f077e149404c867b04821bec12a88e483431c5c1dc838d06d6040c0b4829b22b21ebc57481a10eb21d5c3d187c1213e0efc33d82611bc61bec29f81b70762) (q (ReplayFast.packedGroup 6 0x117a433c3ab04560a0c10286e5070e219c40581711d4d219e1c386e5075608ac94091dd135d181e303868f118521861d58351054e26ca378c6f120151f2619388608b9b14dc3e441f1882e07c2181c349060501f62e6807c83fb14ec0fe45a58a764b721fac32707e9065e2b2819688a30d2c2d2409588a20252432c36f1d850ace1b482b283030dbc0c04275872e09d2431c3391d7119ce1d586728c0b05c43024861875621a242ac31d22691eee1b08e8e8d430e6457745a786563b3a2d2c3590f75167e2b686c30e1d16761c084708b2f070486f4463870e118a293c0b111e907160e181c50dce0ea41ae44cb8dca3d92252c3b306b90f361c283cc891b0e4c7b486e288fb0c6c14d909e88c7188c90d40218382070c010445b870e132a1e0c1c5037e4b42186c719118d0aae2529148836719641434109a606002a05bc16f0dca219a033c3650a6e05f2010c3b30b39005603380150ace06cc00981bf0042002c650833f06fe042418688e5132a0eec4b780b723aa02741558931063e4034221824320050aae0e081c50d820c3a084c00b00ce328419f80150e2e0a2c1e0406780ce0054084800b064e0ccc590801b004617dc0a282ab09c50c361c98395071e226c4cc845b12610426246800a81234e0c2be4067802a002c19986b908c500561868569012200548d885270b4a167c0e081c30a7611f42be401587660cfc1dc85690b4a167c2cb81c30036169c0df86a101ca123c071919d04aa005408480668d4315f429d8527930613ac4bd4091861a06ac00585270dba1a841bf84930122475433146a18926002c2b4859f0b2e004c00d8ca1066602442be853b246a467404480ff12ae22344a78953090e252a293c00b130e0c340d981c10a4e0dfc175889b0d4221543aa91590dc605dc498485592de14dc1b281c3037e3d1c0bf46a18a4e0dfc0e181bf01620952176c63905d9149e18688e50d42261c00d802311b2052c498831f025e149a350c28f132a2cf44814527a156123619988c4861b0c3418c848d1dee2312246c717061a0c641e0cef7118d0c36005859f0382006c01185a7038a0f04366832719420cfc18681ab028d0f0600583c10666118a1e0c0230036002c1e0814b19420dfc24689870e2e262a246c48d0246231a246c71712621a9c09790b687830704193848d06250dee8ab8e5a836721dc43a837b092606cc29e8717051a21e20d9c49310d606ac42a86dd0036008c38b81b310f205142b4857d0a1214ec437886d090e4e6c438437b8e3621ca0d9c71b0e2e21cc46c88788247165c0e085a7037e3bdc29383c1034a06c4199832d0442038409186a103660dec01484f9126906ce011801b028a00a449e895b163a264c6ee81b282470e24091485d8ab247d23aec28f077d0f061e085270cf63bdc18c802906660cb4347875d10ca242c49090c312711d7601485271dee0ccc367800b036e416c42e875d09ee256a42ecef70a4e1b3c0148333001606dc82d83c10d1e1d744bc43c19dee0ccc0148ef70a4e19ec42e838b001606dc17583c090bb0c64468886512820ccc196836f0a72242c490852102060a6c73642eb82de0baa22dc3ad038207140a0845a90b7152477547c7851e110a2cec6490509149e77b802906660cb4005852711a2242c490893d06d20a6c3e38889034a21940b484a30e6a1f9c4768229072e0cf436f859d12891f9e0e081c3076222523e3c921053624f40c6816b073215640db91f50ec61d943d58aef0d4611a44a086dd0e2a3e0c49f8945052223b2293c0291dee0ccc0058527036e0cb418c85a50b3e165c0e085a7037e11a458e837b123224b44c888e11326225c36e812b0fce088407286610c9223fc147930486f71c6c1bd45279dee0ccc005852711c216743ae452780463bdc0098333034a046400585a50b3e165c0e0801b0b4e06fc01085270b3a1d7448c887302061f9c11080e101ca256c3318621002a25ac04e8ff91fee10747fd475d8e3213e44b2459d8382006c01181bf0cee054406d82208a4f3bdc19981a502de002c014838b05d60f0222ac71512810f0e38d871913310f0658e89930e362662175c6e7076a45da174c54d08a906ce27c84f11301067e175890906422482091c01300461672084c90111c60a3c49f402982120cc40918029067e0e8c0cf4123805204241d183a912660ab419f833117be24c438a892d03663282084c21d00520ea4463800b043a048c084421d866a3bda084c029078200a41d381091dee21ea084c10900520ea41d18933067e0f040cfc1af033d04260848029074a087446483a3074a23ac47486df02d60e9c00d8023028a04ac17487631cb50ba61d183a511d60c7414d8369071a1e8439185b3078242aa10ec2e90eae1b7c0b5802907460e343ae821d11ca43a448e421d80161d5c85181af043a24644398e8b12f108763ab86df02d600a41c6821d078643a448a43c38a4e0f0c3e388608ebb24c448490a312523a2c0d7886285d300a41d187630d320ba449345b58c7602ec9be410980520e941d183a9074e0e3408485b511ca266448e889b12620f0c48145b58b6a00a41d283a307520e3436e875d02d6156442d891f11ce24cc483836d04520a6c391876323e9216e38a85b48ebb16d401483a9074e1c5444e45b5801600a41d283a307520e9c1c688e11326) (ReplayFast.packedGroup 6 0x25ce022907681d30c6c074497189ea2b1a4b7c22f04b51296373822b094904a609491b092d7050c09d802092d31c6c6be4857864e215a3eac5090fa9259636882d30db10b2600082c892c3025c9d48435116d16561ca839f24f9128628484a10b29256e27c84f51a95256624c85fb116e0f7c9594679a4ee1f4c8bf449f893e19e24abc01f094245224a9c00f023e0ba24a7c62322e9252e5508715153d1f3e32487ce928b2b744a0c71515b50c36186829083070064006811e81e705b4115818301e6132a49fc4f51b4124f600f80f3262124ee083847c92730e1c1ee4937918e0a0a417c6230b164374341882e8a17192428593930a0e0a4435b86b11266067c76e4935a1ba0822499c20925210a961528020926343743458b8907861adc948492d8d620f0a495c6290c2e008a494cd1b0e3236ea230c4610c920ecc397870d0d620712493c5e70d9924960e2865a888f0f5422349238d323412490c5590aaa2ae248fc6e923b9247638b8bbc92371c5c6144919845a04f248bc7171b75245606d822291c3198c304821d11c1244e1bc8ef29223040c0828c7c921f14c433e8f7e921b0ec40d1490b873224260958907820a4a92481c397151d240638d8d1a91ff321c2518a3891fb1c5451e48fb8a5a28ea47ac7150e36347a479cd1d0e3236f2478c6af094523b64f98521187923ae2b18d8a91d31c546dc48e78d6e1caa472c7630eca1c8c3d58f96904b209436c48e38c16220a239c33108e5238675586f291bf182416e81c704a123462ab8485119f10bc466c699017618ec8da48c99f1647d2463c0f700f2052a462c5df25360ae2460c5e511810d162b6833f068a46c4301859e8bdf1b042f740298a8a00a437b43cf8d2e0f3a461c131062523068ce91e900ee054245fc5fb0da50a9e35d8e170a220a9c0a6924d0c8a19040cf8edd00450a9e15391bc917b1b9471082b907061a4428485070c36183c2878209069219e43858645033d22ee15a88730c36183c45bc6bd0d66008a45ac231027922ce30482b486470c8c71548af80e64a6a456c6410a1522ae1c280ad031506b62b781ad0345229e117822d229122961c487ff08c6069c2fe86889143038c33040c98c8a1ffa062c0c9018a008213cc22904f1227e29d808e913b123c2be489b8862008a44cc56724e9225e32f88958d060702449c7e308f1224607e8066911f0ff48e0858f001a0f9a446c3e70b49222e249857d0a121ffc35c864509c21374444c07b237d221e29d857d0a221a3c15a92b521fa12fa442c39110f521f61f191b70b8a1bda43dc365064245c4290486b876619da433c12f0f75216629f857c90af0a7c4b648538ade4caa0c1c18320e6047a1ebc3950dbe08a41b183d6905f070432d482583a22bfa410c3791dbd205e2908b87151d20461c280ad22e91bc680d86f088a7114c8db473187560ca49c8427586ce1b741c9831f04ea1cc2407caad025a354a405c21b08051dce8f187728fcf06ac55647c9819a0a1a3b9c76f1336052239ec73d0206041c505473d93ce041462c40cf8ee60732005c00b019d181e00586068dfb002c43346c5801621aa2cfc00b0b3d1b0e00589f68d27002c361411d80160472345c00b121d1a2600589888cef002c4ac4673801624da035c00b00d5193e00588b48c23002c42945fb801622b209ec00b027916a600588a68b2f002c4474463801621f21ecc00b0f910f0e005873c8783002c34941e78016079a186c00b0d890bae00588588413002c104421d80160f620e2c00b105d070e00586728383002c2fd41bf8016193a0d6c00b1049069e0058820833f002c40b416780161842091c00b0d1504260058810816f002c40540658016203a014c00b0d11009e00586fc8047002c2d440218016009a00dc065252d005631d851e802705540af8fb88017004c0e181230046008400a81bf04aa0e1c00581c10442036c00d83c28047004c0e081bf01c20882010c0130246070c0df83cc8017002c0098123038222a200ac21d0027008445780150026008c01488c503560694186885705d60e1c1c18af50cee229419b819f0232040c83d4029804222bc00a86ed0e36069c45f4021802a00a405b8379118a0bac0d68166802b005401088af0052118c46040218fce04243f38857117e0c344608021075e165a010c01508c6227c01088a1051e0d9443d8393077207143b191590eae1efc8a883bf01fa0c641e041c58042071445047e790f60e4c1dc8015038606fc5da83cd113e0d8c0d8830d07660ebc45088f9051e4bdc1df87bf22b2071634c88b6802b23140e288af002a1c6c0d888be802b071445788c5002a1c6c45f41c5918a070c0df802906f2095c3048003038a06d40b34677913e22bc14787e711410f061e092f68213042400a401b8036008c33b81b68b2f1fdc35d8af50b2d12361b0848c861b0c3445f4883813a222c257487f8ace0eea33bc67702a10f0e1e18e3a834f069c00a487985361c8a22ac3b109950f0e1e18455128918360ea860c8b1b4b347e6420da672083438541dd8cc217f4331408f8ace023a068c1dd1179033e06880cf004e04f42c648778446010c10f476d8b121db243ac6b5054e0c42439c68f0da121c629a842f0a0921be10c808890db0b44922421b802200340a540078e52086c003486b82e2202c94048699cf6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xde425c8a87135a0db4549829b063a1b740b484a31e5e1d543ad8759038e1ebc3ef87a3044e0b5412a86ef013215fc56049f98aee1fc42ac84b913f22e648fa876309f21d5c25781af14292e661ce89f9173212e46224b998ab212e41d186c106563bcc0d78341062204940c984f90ec61d5c2578a1493f312e4713839d0ab212e45cc8bab06f227e419885cf035e0d241a58c4523ea04ac3b184f90eae20d450a8373254a0a5407e809905be3c2412d4c4589f232d25d5c4f9172927e625c81af13f213e450a855923ea1d8c3ab84f90946318a4fccc4513f214843aa91590d32332a5ccc4b90746244c360832b1de610fc0d7834116de27445c3c311020604949524ae7810e08822d8c5590b612afe27a8b98945735f485184f51ad11fc63f885771456428c5734a2b8e2a1fc45154101824a04ac65e83a30d820402515c4f91a6926be3aa8e8a8fe315dc0d785770fe2428c0d4882589f213d455188d11a7113b61be862309da0d2c694825a89db162c34184ed0a0e142486e8a0906fa3b7c1e28e67135e08bc26e8dc70bc2008a3f8cb870aee1c544128557145626ac55f8a6b085e121431d809d095e1d543ad87e30fbe11e43f88409155528ae1cf86df02d623445d58a2b045212bc1b7875522b21ebc5748e5b0532332409283a30d820cac1884825904a31e627c8aaa904b244c4688a2b19922ba43b187570a4231e41988825167537ee1cf86df21d135ae6b591c49b13471445d91fc9ad7428c8fe4ab783522ada556c4f915591e5e30f8796935b06bc4d64d2981c6198a42fc5e310bd2c8604380e6938b13e44e2480789f22c820f0c0b71256096c12c822f100e078401144df89be13725c3c1a90aed2b9e27c9214935f0e1c5c348718dba21c21ffc3ff15cd1556242855485ab0dac4d742c985aa0b22137c39b04dd33de4c891ee93e70d844f9494f870e253a660c22b058d1dc610c87708ce70eac3394c0b86364c12137c12f04dd1a260d3868897c30a3c43d497587220e4c53a4189871e06222bbc57712e9276608192a482470e0c09186fa92eb25d466087190e36276461a8981145b13d460f49d999821c644ba8e2312ea28b43fb828b067e0f746058cf70ab234a406488bd034e13d45f089d91c662f3a694c4f5183933de145833f07ba13d45384cc192ea37ec5fb871517f226046fb4975945a33dc4ba8e2b12ea1c6c2b68cc10d72260427a8d6b04e23622660c98109ea2b22511cdd506661b4a4bac9750e32288c638c8bb12b5288e6bf8e190d1e24e415a8469178e18244418a4692eb15b43fb89750ab21ae4145833f07ba34a406488bd034e47f427a8e03198231c45118e339ea647d2701c69904e21d8c50b8f4b18c934a6145833f07ba1ae42b684f51ad209c46c3497585160cfc1ee84f912e933de5168d2919ee252c681899909f2234467a4d0b994a1c546514d039a1a1c546854cf7945a15b435c8e031a0609c427a898119ed340e27a89811a05380e4c08e389a5334a47038cfc9a5338ec7018d291c660e241ee88d11be534a669488bb2401380e71d828b067e0f7470186b90ada09c4145833f07ba37ca71dca2d153a22ec71cc4f5152d38ce51690429c6302b439f4e2d845a08bc21b4deb81ce02b40db4a2d9bd628b42fb8e2b8e321c6c713c4f91abd28b66f585f70e3228b4711cc33117613d46104a2d9bd61c642fb8a2d175b35fc45d84f51ad928b66f585f7034a14a438c8e1f1c460e445168bad051e220c43d8609057231ea711c8b3117628d42948391003a16e4147860910f613d415c8c829167291c5e388b31c31387e38c893912b5386627a8dae9c1f383c5fb4e1589ea382a707c71517f137ae6f584f90bee3836679871519e9382e68b87151a2937fe1cf863b0e0a11e4351935a8b3f08bc2cf4deb834a37ac6ff8e079176380e27a8cf69bff37ac67e4dfb97ea22ec6fbc4f517dd37ae6f78dea9be713d46814def917649fa459c8b30b7137ae5018d091bd62e042dc860909ea0ad46894deb870e0f744c54de9820a312a6f1d22b1bab1fec34a802289c707b4026804905d107ae0f58e2487ff0ffc93882fd09c5374e02283ea88831af42f542578b06110412b4dc58a860f7c25e4d1fa672196a2aac555265134062df82e299ff1a8c26e44a189c6137492d8499094107ce37381f281f70d4407d88068ca34a6c32846cb8ada1b2a4b7c22d012d19464b7865089bf084c26f4ca184b627dc3164c5584424c248d341d583aa0882629c4f514652e1e3598b86987b184c2cb8bdf8bf61b425dacd5b0e2a35725c3c6bd0d9e2e1a5c4c04524952e1e49586f896cb163c84e4b2189ea351a58ec6c10fa92c46891825896030744404916e95ff19840ee865695e713d427c8d4b0e2a352253cca790e2a29da577cc1f0e2a3082550cb2d0e2a2caa54fc1250bdd27de12d85c304a913161028143098927ce1b6836b140926be14d81031ee5266667f87151a01265e62a871518a5265621684211fa513ce2798d5e93270ccc4124271885e02ec138499193221c6438d8dc4932334a438a8d26931713d468943f78d220fdc72f91fe9313126426e807b24e9261e24c93ba930714ac2968a04930312642b686b91bba25fe4cd897da2d213724acc6bd12b102d61f080b508bd25ee7cc825888ab08ac22a49798c460ad24bac4f51545) (ReplayFast.packedGroup 6 0x234648c801d09de23424ccc769109638d2468d2550a52347451d8dbd15a2244c66c91f50ec61d5c2908c8901aa309c4688d8e9233007438a84ef09f2354a077c31f01dd0c36456830d0c364642488c325269d1c2e341870b1207191401148b583ce06da459c1e70c3e198c07187968f3b0ee482144618c921184926879c901304bc48147f1a58a36b2393c91113d2041c51746ef86561aec36c450f86fe1b9c34882b921ba185c28746738dce0ecc451822b06fe139499b80c70d8a02dc25687ca8c7b28942908c728aff0d8c1b08b6e83ff02b419281d122de19d41168611010a07fc9a945578b723642262c35106860b7a25dc9190c7911ce39383270c0246cc404400b865a07e443b800b058e22d476343dba146306209dc2b510e6186c30781be82231b041d5816d07020c9c339829f0ff615fc26286ab004604ec1ec8e110222008416e82310591040611883430a8e062c4d680cb0211007600e8473273a040438c871b175a3602080c473273a00740808cfd1c0e2662080c101003a12e46bf801d02021c54515410188e6007408087cf0fe104060d481af08e6007406a87150202431c1d2877f214636242ab84bb14a62afc45983db0dde1d548cf8c38916713d450b4101943e2ad40808c6d11e2396a25dc3a5105e208459943db8a421e4c63243398bee33da00ec33908e60ec40668ded027e04e40d28a49003a15d49ce8cf707b612ec53688b31b3529b638c898a87b7468405b838722fa0f6a524c1a90671136e26d86d08f0b18e43218784940f281c5c2871b1791281e38c871517051e1638285fb2075007619c8473034a06a43e7801d0f0a281c38d8a491c4d29864ce819e94931f3c6384a079a1a281c2dc84f50c12182c68b82b51a551e163c287191bdd1e1638a871909f233ca00ec3b1019a37b409f8139034a06a415887cf0a521e14524871b14c22f2445d801c94c31c6c3e78e1f1c4d29263e78b85194a281c11591a1016e292471286471a5645bc4cb831d05363cbc74981c71a2e30f412c4785876203346f6813f027204940d281a905621f3c38c87150f0a2e0c45d8a5589ea2dea3c2c7150e3208ac05b8a491c4a0a0c2e68ca322de07bc1cd899709460c7414d8dc90ea917fe0a0878483af075c11244bb8dca15bc0b784990a8a1a3c291872d0976464c2e085ff0c6107862f18ded027204fc1c3917d03c1292605b894e946b2f1c38c8b809443173438d8a48933b191c71b430994d2182c56d430383f24e54187812506120c0a19cc473273a267419c8a210e321c6c71393a512b5288651093a524fd288627c8e0c940b1b041e88b528c5b0e1405691750c5a0e1411580ad13ed235611583cc8ffb069c3238207050e037c33044cb875605b41c2822b015a45d44fb891f038a070446a410d82260434152c0c701960082079c2a507121b941d5816d015a1ff407982e8854b0eac0b6822b0dfa132c05980c701960a924d6c3ab050e4eb41028108935702b44a7499d8672410a4a5ca9d0e322b724a0c94b0e321c6c56f45cd940a1c54503457f864e487a19cc1af08e60ce425c857f0b9a250485189709283250456f45cd8b9a29148518c528b9b0e942e785cd2146431c4ce84f5190126762ac84a30eaa45648fa84f519a1173625c84f9176915fe23983a5067217342bf89ab0efe26722bfc5cd08e60e942e7833918f20df485190c70efe14a4239882f0afe1d643d189ad09ea29fa4d6c473105e26b416a867b0df2182451085b914a9288627a8a62935b13d454545cd88e612e419c85cd135a29248518a34935b15641d285cf097214a4510882f2146431c55b875522b247d44d64a218ab20e942e784b9192e128c3aa915923ea339c360832b1de60d0418781f916a9173619c85cd1442428c27c84f51415288627c8a128b9b11cc1d285cf0b9a20bc85190c70dde288457487630eae12bc27a8b66944313d461d46ef8ab2128c3aa915923ea13e427a8caa8b9b14a419c8473074a173c2ac85cd09f21bbc3b187570a423182377d1f51965173648986c106563bcc1a08311024a396c3b187570a4212bc5b6457f8a4212bc53044858dfa035c4a7433988e60e9425c83390e2a2b742e78c95148e156408184a30eaa45648fa8ce50656076c5e385cd0cf63daa19cc4730e2a12e419c84f914290ce638a84b914420ce4536860b0b722b0219cc0d509721c545108a8709461d643d1875b0fbe14a41bc822b1226076c2bf8a9306320ce456082d51e5e10bc24286ef038e3d1c2244a2181aa12e4294855914422adc3aa9159170e47d45bb860b0b72332a5c3c55909720e94360832b1de60d041a1830f0622081c092819101720a2432188bf12b52ade29084af16dd28862ac80d50972244c27c8cb502560e64952810318c515de095839913b111ce2bb84b90aee2884851847313892ab66198715186128862398a2109f2301a510c715233211ce2398577035e35aa3f8c4f91a6d11ce2bb84b90aee11cc3f890a312b526b627a8cd288e726b43f88577097236040d78a21156e0e742ac8aad197e47d40958763254a1d5c081847306ee31ba556c3a30d820cac779843f06822e1c6374473894610ec6968c6f1ada03f4239424f895e027412749f986e2182c36e84af013a1d543ad8bfb0f5e1e2494449ad93f215dc3f884b903522ab22bfc9130352)) (q (ReplayFast.packedGroup 6 0x1f043aa915915aa0e4c17c8db30fea370456e8ae91cb6337409286c107a22d2a3fac7f7273a33744808c2a850b0a14344c1a515a90a161c4854d114a37041428cdd15d21d8c2348e2107ba1e8433d8c8d1276369a142c43926da460c03986890c022f8c61583ab0fea0a125f1c8a51b822efc5bd8bc9802a364a452c38908720f749b68da700e622942758db2975b1efc280c501233d2eae190916d13592e6e4f58a3710ce27d25cccacd09d62b125c3cb8522b21efc1df89ad23c92e1617c8cd51062362a5c1d2c1062d138e1c4854d26e2138a5bdc28f177d23362b088cc96ef0d4415189b291bf0a6419d838311be1be25b3c6390f292d56217852e91e323c434c4adf8a6e027493187590f461cd418d829b057a3ad42214add872a1b7c5df8a3f185608a414788830302182415c8c8c85db2bd492682ed15a924c61d989310a0e4e2c387864b12692b066d387f319191ab65bf809d140109e631d80bb04f114be2ad9396888f14bc2178483088d19de1c18676892f156c21784830d5903760b49273092e037255fc00f04692ae611489f8956f381434c4ab5875607e419681bf1e4d2abe29d84be9333266437143c98c3e198a175c3c905d6198a549c6871005286650c83fc94db0a6c1e348e78c8a239a529cf0b0fd5231604e8ddf095d1fae1c8831b05361fac3ae41818a6e02740c084428f1f1e44257469b8f06416c0b7869b0f1e2312524c28f002928f629b921c84ff08ac0fd827f1e3202da517d12b08463f8a306c3870c5218324bbc1f712ed28662f092e9050e032c8e049698bc249dc14348ff801a034a43cc36d10f114a658883511a010c3635c872a82470f6c31e88ff003a13bc1c483dd0a51024e9b6861b11de1534456838902da1b9c1d78123061a024a49fc547115523fe00e83db11fe24660d7863d87b6007431e84ef1ae11eee4b48cfc8c7b18f42aa83db003a246449f8a19117a416c35182fb0e16079c30d880f024a13bc67c8cb7181a319c5cd828f0f75286648c8af50aa924fe00e863d07b623fe27788fe923318f482148ff9ae61c6c67c463d923206a400e83db0aaa13bc1d48d7314322abc2ac8d710b9e18f4633924d0be2040c3248125254a0e7460648cb85f601d4454463d9ae632dc50c8aaf0c7a319a091c8ad02461e762c786450d8517e632485f888e71a4423982b8879f03f41e745558aaa0f6c00e871909de35d22dcc23100411556277801d07b635d467c87151ae6428c294c4f51ac90f6e1ed85b9003a14a438d84ef1b720e241ee893e8a5313bc00e83db0b72232c3ce905b0d461e0c31c871b1b722bd466b81890a521fcc49f4529947214a447f8c870eaa205c3f1812502a202e42aa8d8c8f3b1e741ed48cb877213bc49445b9803a232c2dc860709de49ea4d6c32106c20efa385c8ad0b0a162c86e89350a0e1c2a407c15101be198a2dcc5b9034a203a2dcc01d07b6232c2778719147a387c5de8d910b7213d430482b51b49203e46583db0e32007440784ef274a26b2515c3210eb9203e00e83db0e3228ac2778a3d15a62ef4257875522b2453c27c880e9457232c70f83da92030c7c3ae48f1a2b61d761b183910eb9232e1ed871b003a232a1edc8f107b624024a9c01d11d1247e2dc8d8c91e306a422bc45711e206bc00e8a2a920300742778d1a91e3115c1ed801d035e23a627788ec88af23a41ed857508ae06dc00e88f109de2b3a478c4ef003a24041d490a3123e173c478491f86fa385c482924d0a0e1a34950938492032404277893909ea2b0a480c4ef0752143c49c891311e323c427a8a2e91e313d46668c7d11e2217222bc3db11d2115c82148ed920234721fad24d02ee217c1fa4457803a13bc1d48acf123e23b46dc8a3908ae2ee2476c7550ebe456441f88ed0d760cac36a867b1b720b2c5dc491f959e244c2e788ed0d5e23fa476c55923ea335a474c01d07b623a427784f51252428c6d048e9803a13bc3274837948e1c54522464f91d236ea1edc3db003a06a425d461186e6182c114824e8c0b0de46ed45578c22062a1edc01d07b606bc25dc4ef0aad024e36186450c0a193c0cf891f0126254c11a43db897615d41ed85d9036d0f6e41b84bb0aea0f6c0db463d8ab215da1edc01d0c7a142c2778921214613e427a83db1b0623b4561463d803a13bc490863d05221a8c27c8cad18b62324552463d8a5218f449084f9154a23b44ed8bd117c615dc61348ed8a521a642d887630c721d5c3a288ed0d46232462d463d9b1e289431e8cc3157231cc60986dd06e61d54095831d053643ba41bc4bb003a20da468c6bb064e1b6241bc6ef0d764934148863909de2a6468285b117e117e627288370bf112ee25d81af003a13bc4688a2ba74a482225dc4ef0975287e19686610cc6077430d81bf0da61a0c0988ebc8977007425d81a90aaf13e467644bb8976155c8214a178d220ae4193861b0c1e27a60df86d28aaf24642ab49ad89ea369248cc01d09de24624adc69106621b6a48cd0a324f5155e00e891909de36f45de8a3d0c16155a48cc715119713bc2a2c4f91aa112ee2a2801d097624e40d49208897700742a281a909de2342164c37f02de0eb4193829f269e397c16e88cb03be0b240df84ba91a323d468e4825825e205a2a2c8d10b0a151441789c5104a256a468c01d1232234427781af1a39) (q (ReplayFast.packedGroup 6 0x327c04180571176181c94c8d191a4a33ec353812f0736037629b881680af020c08f80551402040c0b48015193e0a6c18e82a706d21bb40508d111d1639e47778755039219ec0c080dd1a4a0e6c43287af20fe08a411f872117e63fd442880cd01c603843a0902320fa015c7d640dd8bee18546838d1919f6156c06e41818dbe3a04692824303ce186c74e411f854e015400a808306420edc45d860725320f7415a868f1dca0d0419f83430c36047c14d83f102d2040c124828f0302033414189b303de126c3518a4d0f521d5c79d81a6830305a47728c2f0dbe06021f8ca3714861a9c7908b9b0c720a3c3ca89dc823f3b944fa8cd519c232e42ae86df095e047c3aa80cd0f2a21044d9863916b2126a1dbc083002a0154153832106d21bb40508f0105820e3c14d83b702d2092414783f10a16024c06683cb0eaa1d6c3ac87df0f460af40e48239048609043d78e130dbe140c72180e11b561c746bd8dd910a2112c3a0914a87e30da460d8e7910ca090c36f8e9d185e186c0f343b780aa0bfe51884f7141d0b0666784f7195d0a9e02a81b6834f0da43d093810e45060608f84730fd6303a08fcbe5197208a4147818080ab005404181a708d24e9433d805516fe2da45b98baf06c20c8414d810705821e7c8ac84eb176e06940648a6715d22f0a02ad3a500aa02fe63f84f718b901569d2864d010602fc0d386470cc211a49d283890b5a15349b68055002a0c8407280df133a25a419b83f1164d02fe0d28083034e005405f8c4f187e2f4c540831f0eba04ac3df9159050a396c0648c90817f020c0d3936d0c1e4e9423484e3071215340b680150dca11ac1db80bf03160384450811f26122c6208fc1a706420a9c9848336817f02fc49e835d157e047a153c2a705fe296a153c225054e087a235c4690cf6069c9b6860f0b7e4e9410480c90c8a2004386838d0cc211ac36c80fd03060c648e085eb03de11b41b485ff05364e2423e45ff97ca2a341478b8685ff05ac58c849715ee294c58642ed95d239bc23e42a795fa03943304015a18e0052049c5490c42124431388970ded00560418093002a0a9c06682b10b460eac15a83dd0c1e186c4308343037e3a7c4d942a7836e020c3fe8015802a024c58c401581262bac00a809305fe125c04182a70e4a211c17685fe908f188440ac4910cc51c966488bd313d60e543ae84430f8231a43ab92990f2631fa2ffc9ad0eba17fa176c7c10eae0bb224bc28f15ed005604981a500290bfe1908b04802b020c1538aeb169e2bdc52d828f002a2cda049c09303f20cb475e86da82af159446740938126020c0ab8319143e124407280df044a071c27181b705621c945bf8bf31402341c67d8cef1a3218ec25782ff092d1c96532832116d22f4c4f58c6904520a3c46241578126020c0ab832d143e124407282250446119c93b83f119de2e3c5078c01230a1f1c69841578106138c1968725034d024e04182a71a4a30bc5e18c9107220a3c1908093143e2b6424881a51af6110c5214093810606340db8093185e2f0c69288f11b2d020e42381571b822efc0418d21102a211c041843f1a41205666e81af035228fc56a8ae90ec61d5c3c98814908f020c6908d93177e32340ab8dc11696428c6d386df06fa1dfc7708ed3071a0e9c0d78c2b19ba2b5451f831d0536219400a41579696020c0ab8d208feb2c1414d8b0c8f930e8409a86a7108e38d23bec49903e508d63be82348c9b344427b8cee8c63126439646158a92416c31386f70c2a08221e5c793095e359a176cb2f095e26da041c0831aee2efc176864d079618c456a85490f92337418f81a5147e0ec40668dc1072a1b7c14d824910ca369c31383dd056a0d0c4d9917d0f2918c61e58cdd0c9a020c6bb8549177e37042b2816b072a1b7c1b1831f23ea38843b19159191a1e843df829b135a1c8c11c85b310aa19ec86943cb8c9a0bb41e5863116950f2e1e580831aee152471082ed09c62d2c0fc832d043d09261c78363077e09243e0464d810635dc17b82ed85da33745df8c2b16f60e441b180831aee15243fa864d15aa069451f875d0f821d5c1248793158120563f98da68c9b152432687f586361f22176cbbf18562dec0418d770a92205456a83ad05da364c0d28a3f02d237042b0863b0dbe08a41c883630fea1efc420878b0e0a09dc35181ef0f5e0a647b08b4a902b2efc6158b7b05da2f246e047f5935a1f267108c8c8c9b20543ae42ed98562dec5df822905da364a124c169049118c606681f9058e09743e4823323010926081829b049117fe1ca8c2e8567159477142498f421d5c0be817b057a0b0427f8249047e0aca274c55f11d50bde1d9862705ee118c1a085ff078613a401145ff8d0647aa17bc5990c9a24ca142d18d187d06261d786bb120a21d492688c32321020e21c8bbf06c60a1451f84af013a1d543ad87570f4e1e243e088a50312370436f839505ee337418f875d169630ac06683b108e632343488e2105720ccc283808311be068c31881251cc6439a239c16906c6040c56f42f7977e0a1451f8439114a1b9417b8c8d070611ca17bc4af0eae1f04190875d169630ac2ff8d5509e236ca0c4c4af0eae1f043ad87890eaa1e9c04e836315ea1fd482d8cdd031236cc351831f025e0bdc5478c8d16961a4419988de914b2efc51f84af0eae) (ReplayFast.packedGroup 6 0x21dc01042c395ea33da160c29b072e3e0c23242a78a7221ea150c39d26650a5e248832d0cc6087436942858d76493436986410c8a17ea13fc49122a909961b686dd106a257a127c45f23b60f7c44d42499fc23f9c2058fd8847f3c1436842378682436a0f5c1eb132a28ba0f5c41b084e10a47ea41e19fc610547ed4189809e0f9a01cc00f11fd005600a829300710616078922881eb282434d40138026417c0ac8fac817f391467740398072005405f8a09169503ce1a5859e817f00e400a869106660d6c2678b01054202b4054850c8093177c0114039809200e41d2877f160a00e402480150352076c18c83a50efe431c851822b035e2c344db8a5b053610f44d78b3e8073005402481af0772428c86380a1035200e438584ed0292200405f8f010e4e2f4c61f8a8118ea16d464840bf846e1bb482f872110a21e6c14b4039a146028464690c719ba428c78080bf0ca6370407989dd14e600e460d40f3855e28fc1b58ad507360a6c18e86df0256159457488c911ca1c0c84140bfa1463c0415790c7004a12e406c83a9063205244008b57147e39d482f905d06d6337414d80bf181e29cc611853707324a7a05fc80104ca23945c28a5a817b003408c4049802a02f41158049189e33ec05f8a010a6e20bc4988d2501e61bf464f831d053603d43ca83b10c720a0c79081e11a3103d65008a9b1ea62ba2079ca010172033454d8f530e8d02fe00a822b034a02b417480f3079a2a6c07e8c9f038e0c7414d89311a4a2ba43b184690f4219ec1614049802a02f405f89ab036e253c22d8049090a08ac1c3816f0f2a03341d884550c860a0c0f5827f0c1a200a05fc0bf002a02f449880f5045606dc0b78795019a0ec422a82830bc6078446381a30a0e1a2a07ac015030a1bf205fc0bd002a03cc05f831f064230fa05fc01501e633746468015070e02b48ba861704560f340e382e901fa15340d2816d0dca0d8414d82bd0f3e456449c84690eee007c07a84370a4615448fa8ad4817b005405e80bf0c460ad432640bf9a4202f600a80bd191a188c15a80be817b02f400a83870312188c477897923221be4292867b05fe14843ac87a305aa0b020c4c189017a1e6400a823f15aa09243298dc118561b7c1b083871aee33746c98a3f0a6e0a6c2b0842f0c7605a408185210eaa1d6449c90dd0f5e1ed43d180a11b4e089c16a84a91b964242124c3870dca0ed42b8905b126a185c117830701ae096a11fc0c3031302f400a81a5015a0ba407e84690cf62b540c48be5182a11f42b1919f0f3d0626190836119ba0a6c23e812b0f3e140487740bd802a02f44bc864d017a00544bc80bf002a02f44bc88ef05fe00544bc88ef1e020c841b086230b16161429285070cf606dc1d685210eb21e8c16281c704b2029405480d7027a068a061c18d036d02f669080bd01861c0400a8689191a30ac51f8321020624e40508b4b065a194c6c9863b210902f669080c3031a06dc1d085650dbe0b9c00a80ad05d203f46bb8c8d1856364c190842f0c7602ec34c89550ec61d9c49c846909061e843c687331b4e19ec84f847f090e0cec05e827a8187030c00a83871b820f7457a87f71731030e00a8387031234941ee87f70185062600a83871b820f743fb8db324921d8c3ab8189147e0d946e68da683131aec0a68015015a0ba407e838707ba0ebc35d87f7120a385c3458183249a36cc33d926b0bc649240c483170ec60c6414c87a1213e4362041ce410045005604180150706236c11f80150706020c34882b907ba183c30d8baf09d62edc45b86d306662baa11fc01512b6020c00a838307ba23e450b82b9047e092467d8cb91ace286c6e7831f0eae1f04275875d1ade303c3fd80cd14c22cba124c23f010600547108507057218241c183dd11f209241428d111106306c1278b3e850b13ac04180150572186c3078691050a22dc3684285810600547108507057218241c183dd11f234644418c231686093e06683b1066626740d183f70546067a124c083002a0e0c1ee88f914620ae430d860f0d2213ac51b88b70da60ccc4db423f8cce00520e4c3330db5047e58f91f481bb152431086f70d06236c19f8627115a08246e8802280af25a48df405586de093a00ac055002a428c5d784f7171d00560418055252a06a400a90a300ae047c06e89eb1502324401983ca83031abc72d40dd810601540d4801500ae047c94a90a306fa060406e81c907961d548ac8ae914e63b8452d41c986fa277477089b6830336ac27b8d58823f428c1be8f2b097243644db8a5b167e465c5a140dd85360da41cd86df055e08a46fd833d0ec61cd457483cb134d00560418055252a005465c90a3199e015c4fa84af013a1d6c3ef8cc5088e32ba02bc1af00ab0054041805500ae2dfc5b48b7313960e3c08f88bb0c0e4a645db8bc3173a1a9c09780dc823f015c5b4805513962dfc0b4801516e60a6c1c7832106c22ebc2998e8b0eaa1e9c0db811f17861b7c27587af176e089c0c080cd07620a0c71e8dec83032da41b089cb1d161d540b4838f05361b7c3d787a7064214cc43d89bb0cf62d6c130903b05e9047e2fb905b176e1a8c412405780aa00540418057189e30fc4f580bf1176181c94c83dd056a32146488c690686182425788830eaa2f4c8ac8841050a38d45b38a8080af015408f8a01002a)))) (q (q (ReplayFast.packedGroup 6 0xcf6156833c87b710e41ed44558ac237fa227c39711c905c60b88956819f16ec06743d7851e0f5a219c6f1042101f6402807c87ef182c69343e192462fc21e5c50114e90bfe23489de85cb192432f42c38396196a10dc3b30a1d07de37383b311460dfc05881f7250212920fbc37f045602c405384ad04b627dc0fb8020808f048c02382ad08ae2b8427c80d5018e086a0f1ce0b0e36078a063c64909221982023c12305fe0ab422b8047018e264428d939d240e1c6c4c540c7835e011e1568457008e035482140a78462031c21980a7012d07de0658b76821f154c4904047855a115c0fb8697019a011c17d85550b1612441618333133a198c172816707fa1ba408742c383ee1fcc15684570796011a10dce0d0e361c646af4047855a115c0d480cd03ee1fcc34b83b10aea0ce4161899102460f843c187d907861fcc4c884a90aea0b0c19c821b066623dc02386e084371fcc4a141f788aa0ab422b81f70922086c0e482ad08ae07dc1fc83cb83520bec170c5750059086e34a8687042f070433041f7834a0fe40d480cd076215d416183cb067205443c187d90786086c8ff88f7128d07c651087190b99078e38c8db08297340c38d87191b39045e08b81e32355043e08790450b3e02140fd807e821f03344ce800b0d2e0ec42e881f1050601e40a5849d021e12440b782e1042e039c0ce844e83e31a5c1a183f705be3a7c0238827044504ce4bb81f703e204ca1f0c54307c2045c10d8e4b0985167e2cf80208b17162c0d645ef925e039a0d6c0cd076237b409f8139035a167e035859e83af021c0eb45b98b7238921fbc35107ee11421b7c36f0a5a05f22e8c351126d12b6115837f0959167e11881788b17126472b45458b26163c36644f399c61c54672445789de0cf619e84f308ae173c2c581228a072b4438a8ad288af13cc22b833d06ee053c07a85030a8a142c2cf8559073a10fc2ec85b50ba21c5466d83310b9e04ac4848349254a393c6d245d186ee2eec66c836f10ba0cc42e7876306921d5c3c9817d1c9e368a2dac8fd1475167e2818ad10e2a17645694545835e0cf2281d295024513ce19e845705fe0ddc6dc87150ba236ea22bc33d08ae12e4279801d252a2bca279c33108cb1a5c36d4457803a12e427c84570fe62ed222bc3f90a061c5470c433d867a0f6c07a8465067a13cc22b85450e3635ca2a2c8bd0e3235d222bc45719f113ce19e801c88e71de426f433d867a0fe425d871b0a890cf62cf8465029e0cf457085851c550cf62398ae1130616d468182e90b9a1a6491187630eae05f407e833d1b9a382a177c2ef04f511ce08a84730bde1c6438d8ae10bfe13cc6d845ff8d7203243ff86390c82288c2ff860789ea2eca2ffc28f0a3e2cea2f7c11515c238542dac7fb0192059c40a4473822a11ca2cfc46501ea2b842cf8a990e362b422cfcae112821ae406487ff0c82288c527871b14bd162e1a5833f2601161635c80c90ffe19046ea86d088cb119468d871b05fe36e2232c465003915362d88d9888cb0f2c1fc86e70d7215b414587ff069a11942a6871b0a0515361e5828b069a1b9c35c856d0ffe11944c5452b953a1c6c56d450d89ea3452285c52b11f5140e27a8dac8a032a741478a6889db1824331414f829e13b42808bd70e2a2f6425c84ef17a114060a784ed214613d45e744ed829e2f2c38c871b17aa2f645eb84e781ba048a0a7c4e706620ddc07a82ff0a0215640a787150bb213b4614812d035e173c4f18349071a4a9407e810505be1a5c57744ed8a02176438a89190ab20bfc21f81af0b9e2fac4f1838d02564a9407e8105067a2bba0a7c4e701ea13b4280891905fe176461a814f184e10fc2488be913320cee31c8660829f30d41bb85031cb61d8c3ab81af0b9e27841a5852d26022d7c19d836f029e0cf2281c125025617bc5f4450185fe0cc41bb8ddb14f113b617f85d91559139e07a8575036e048c28d89c488e71244239433b93c2307c3c98b5e81eb06a419d80f518a203d419d84e707b63122273c44b03520cec07a8c5103520cec07a8555092212144cb445b8d823782223cc950e2a324a1c1c21f10ee438a19dc33b01ea069431e83831166111a1c1c1a9070615d422d833911d112a60a89045018911ae0728e5287ef07648e543cb93221524235433b81ea0cec0d4855507960fda218c67b08610f2e38a84ef079634721fbc1a907ed10c619386d287ef34ac27788f5079738542b7816f07ee1bac2188e1c85931a5c16443a7874e173a07ac0f509521c6c1e583db18d912a625483b501ea139c06e828b09de321a273c4a901ea1c6c2258c9289c716b464b44a98aaa03d438c871b192a211c64b44858c42198a239c0b10c4a485c293446b9c422642223c0b106fe416c3c185df0ca103d6223846b01ea11ac1c1c8bd07061a4437c878315e222ba235c45b077215d438d833909de36e2234c28f1399119670e898921d64b0a22dc44b08ab069431e444b8922079c30e8662888f0cec71543f78d2e256436843f1866607646f843cb8c7a386c2aa43b78d6a3a921b4c7190e36325a1adc71b19250cf634b8e2886770fe42aa42ff8d22388423485490c79098e0b5812b11ca063c133826326e50ba624886250cc50b1624880b10c4a21a4293425d8726139a07bc1f907560cb435d825d272a3d8406380cb01ee) (ReplayFast.packedGroup 6 0x152451c86fb094619ec3ac87a305aa335c7698b4481eb032404980f5252a155207ac093019213bc2aa81af092216d4285804705d2068c251836b029e1d543af9159107e043c92a850323ea048c19580f50cc60e0c47081f9184d03d627780c901e9068e64587151911053e06484ef012615540d785b50922128c3aa9159021e495428191f5073a064c092812307460cac779834106220874331412399b61c5466c410f8352024a07acb490e2a2d1a064c0c9012606bc25c84ef1472011c64384a30eaa456407a8c250352043c56791f519ae03dc5a240f589de024c25c80c9035e28e4251875522b206a456786991b1903260498123035e0ea425c84ef01ba12440d480c70b9e043c37782e903da2c0c4da8b4714b215dc5854093812607c40a780c9008e4b2a064c1e303e2024c0a78321019209fc1498a350a921c6407a869f09461d543ab91590f821d7461981a31296453c1808125140a33920d1c4a30eb21e8c156856f0762033415881a319ca0b5433d86311c31078e0f88093029e032438c838907ba38620a7c1f101ea032404984ef273a1ffc2fb833d0c72078c0a78a8318ee16c463582930d11078e06480f505160cfc1ee87ff0c7217dc3fb939d03e2024c13f82930a921bec33d81e30a5a1a4415c8e8b13761d544b38cc68573199c60e41e3812603240f880f50bee09fc3ff828b067e118c2f0863909de4e7419e86b90ada1fdc0f1864c84ff007407a41f1812613e467841e3815e128207ac0c9012613bc49480f5190e0cf447c82b907f2086c51c86091ae2247c5dc40f589de024c49480c909760f6c6b882f7052630946c68bb907220a3c4d687bf0f8245643ab86990946173451c40c9812613bc2ba8cf701924e7407a833d06b503d6049857509de032419c852b0ab233dc145833f0fee18f435c856d01ea1c6c0f891f509ea1d8c0f18dac83e315d40498cf709de03249ce80f50e3630c419c852b0ffe18e42a687ba81eb024c2ba84ef01920ce4295855919ee0a2c19f87f70c7a1ae42b680f523ea13d43b18d1303c71d5c6ee898909464694238862681eb024c4a940c991da1c6c6dc4093819203d40f180930aa9078e06484ef04fe007424886630b521b4427780f5019209fc00e84910cc6187433081c10d0a13d40f1414b8b0604ca07ac0c907c2007424882e10e321c6c07a8485186903d606484ef067a0f8400e82e905c21c642bf814b03e203d4543836916de27bc45d828f0a5a185463d87911b9907c60a582e107c200741748491019212141c88a07089607c20a5c2e107220324277833d07c2007417485ad09c6281c14789ad0f7e45640d2814b12810b861f0836f09de0cf400e82e9092215d427382e111b6287c0db83410d8205044b683ff046d0b861f0836f09de0cf400e82e90922032427680c905c1139e1b784ef067a0f8400e82e90922032427384ed865a198c33083830bc62bfa273c57501920f8400e85ad00590dbe1f0801d01920dbc0a78e0f17b622ec2d6885b05360c745f790d713a50dbe277833d07c2007417480c909ce1434276836914f6279461b8b611176217430686af06dd13b627380c909120f8400e82e9092213b2286c4e7019212241f0801d05d2124407a84ed890a342c50381f113e60a6c114816909461d543d786df0dba34aa273c0c9091213bc19e83e1003a0ba42d683691a16281c0d2894102d621742ca876282971a640a5444b8a5a2f821f0c4ef07c21244064848504fd0f86064855484ff23d447940c98aa6139c277833d0192053c2e886a70ab200743fb87ff05d218e413f871b18862db418f84ec84ff260427a8c4a819309fc00e85f70d7203243fb87ff05161244174863906920e344c083e10e36112c2ac83210c0e28b4276c28f0eba147c3df919f1991112e1b0871b003a0ba42488a6b14ee2a44564828f0536041c5d5867b093e188a1f0ce3902d637cc52a850d0dba37dc34c8763106a3e0c14d8c9b09da243a13fc4ef07b609fc38d8321184e35cc1748bbb1b1e1d743df87c122b21d5c34c84a315a2069451d427f87b6347467c82e916fa09fc4ff84a30eaa45641f0844b153109fe24886dd17e206940578a9902d60e741f08763106a3e0c14d8c9d1c2e09fc4698d0f0c12243a353cc4d0e36322234fca470e32280a1adc35b18a11a6e1ce812d13b11a464ba83cb10f51a262a08b6a8ccf361c2a08bb08c9b277c51489a90b62287414982ff0a3e2732321c34124c118f62ba8cf7030e338a313ca030e3629120f6c3350cc619841c185e303d9188e0b3866283db37c41c18f7d03da00348d3461599062214610460d8c1a37a21b4c369132d1836081810713f904d6371813502d60d84246831b0536113a2ffc1670cbd174607a85d08bdf230482d45d194f61c6c54245cd9c364e944b8459f8c8a19822cac5951a562fdc6fd8ca28b2b1b7438a8bf921d232922c5c6b71ba1154e063812289c71c6c38c84e3259509fe9268e170d7611a432088d30bf643240b3409f819a0ec4248809f045602c4293827f1982191c2f782828a370f240f344898b2a2fe41cb8ca484ff1894293827f01621222287c3ab271d140657a88ca89d3158c4aa44ada532221a235c03f08d509fe162827e8953164c55a41178d3e045a252c0a909590ace2ac82b2893b156427444698b321e7222bc14f17a5)) (q (ReplayFast.packedGroup 6 0x2724096924909261d9414687ab13a224f49818873027626fc35187c5138125064a0882713860e4c392808f0a7e273c8d686dd0e2e27443e787f70b0a26f44e089bf02560a6c18f82631815250627589c8927b1c5c4e74827836a1c9240dcb5d0c1630423e5c7cb02c605847d547cb9f76057c830430986122aca1aac9cd25aa2872000c35500020b6a39dc31d053619f481e45ff8536040c78742cf802a02ec48481af0c4e158c090875522b247d4377819083db07b42bf4025863206d40d48ddb06ee0d0c2ff8025017213940c8831d03db220c05d84568323221405d88f8804b0c646ed8377036a17fc0d48025035e064418e88f511d2221425c81210ac62004167875483230c646ed8377036a17fc0d48605035e23cc385885b1106158c09581910f2a1d8c3ab84af10a2124406381ec8bff193c18e857e8b2712442ff435d8b82198a068c37f06ba1f2c06880a90e7102de696859280a702dc010825908a6014a39cc3411745188e38b85488b6f4ba4111459380ce2402282c60d0d321a2a273c8f10d21122e39087170e350b0635881cd8d0e1b4a02ec5d10d32193202dc5930c4500be20b802f00b616ec2db805d0e761ce48e18655039a122c16090a089c7209c1a281ab150512ee2af812d120d0d1641384bb18a2139c4f6816b068a32042998dcf0eaa1d7c8ac9249190e159c2718c950dbe159472d8ae9024a310436084e10faa12542be8505091e4bd463544e38976314427389ed068a32046e7875522b2492464387f71882138c8fa4345904e12ec62884e713da14ec40d8c8703fa126424780e318d631dc2b1893d192a1fdc62091f50ec61d5c257806716d603f494084bd097e07cc2e28e2d068a095a49ec8271036321c0fe848f0932209c29d84bb18a21c5c18d8c92903713c462f401d803a206a49dc01d1e0102fe00e80be8feb00743fa4497803a125a00ac01d00291ab600e86ac900300744004937803a436249ac01d23290abe00e82ae926300747c3492f803a3b92496c01d208d24a600e8ae4924700746eb47b9803a1ee23ccc01d0f310dd600e83749243007466a491f803a2d6a48cc01d14e5242600e8c2c920b00746df4901803a35e247fc01d148123f600e8d608e3b007438e471f803a1c7a47dc01d1b3d23e600e8be491eb00744fa48f3803a30fa477c01d197123b600e8cae91d7007464f48e9803a337a472c01d19c1238600e8d4491bf00746b348db803a2b12467c01d199d232e00e8d10918f007460d48c5803a36a2461c01d1b55230600e8bb6917b00746c548bb803a3532459c01d159922be00e8a36915b007468c48a5803a36ca450c01d1b69227600e8db6913700745534897803a269a443c01d1561221600e8a8c91070074540487b803a2a6a43ac01d15a921a600e8d2290cb007467d4861803a33ba42ec01d1a41216e00e8b6890a300746344847803a31fa41bc01d190920be00e8c4e904f00746464825803a323a40ac01d1921201e00e8b72900b00745e047fd803a299a3f9c01d174d1eee00e8b9c8f6b00745bf479f803a2efa3cec01d175d1e6e00e8b428f2b0074582477f803a2bda3bbc01d15d51d1e00e8b0c8e8300745a64725803a272a390c01d14011c6e00e8a428e3300745074715803a286a385c01d13d51be600e8a308de300745a746eb803a2cfa374c01d136d1b3600e8b2e8d4f00745a5469f803a2c9a348c01d1b291a2e00e8d928d1300745134667803a3612327c01d1989193600e8d068c7b007459b4631803a303a313c01d13b9185600e8c228c1b00746154607803a30522e8c01d17e5173600e8d768b6b007451f45b1803a369a2d6c01d19b9165600e8aba8aff007463a4575803a2b5a2acc01d1aad155600e8d248aa7007456c454d803a37022a4c01d1af514b600e8dc28a570074617450d803a2f0a285c01d1aa9140e00e8d5889f3007469e44f5803a34c2279c01d18b913be00e8c0089db00745c744e7803a06c464644e38ac631da25dc01d036a3232251c3330c55102e84690970816424a250c61f1eb912166ad92df19e1118e1158f5922e9116e67984f108963472228c53d1139112e00e8d230896345429d808f1a4d112e27b8cf2888f07042288288880b242c60e43ff86ca45c46e743db87b60f821fcc53f0d150f861d98f9a87b724b49c64389867e471a1b7c01d1b86290c6708c9101d236aa1b4c01d17ca33144788b7286b7007400a8b4c85c3007464782e114da337a19ec01d249d0c6e347911705690ae600e82b8860700747044301803a2c6217bc01d14b50b8600e8efc85733c8c56c427f803a365a0f8c42f08f1078e97e8404821f1aec08741a3934a276c51288f11391048e1d78874821f0ebc92681770fb219043de880281eb0cb40a0845a8193080435f831281270cb44f4404786360d84724401d8126032400e804701ea043c22340f58126007407a810fa146201a07ac093021e06bc0d48335003a03d40648945106e1564251875522b2217427986c107463b4c1818341155a0c441ce8ae2821f00740878047160d043e049810f06fa3bcc0d481af003a26e452e852d02064a143aa915910ba2c3a00ec0f5012600742488123066a198c2d486d8829f37149738685042d048e04980f5003a4a54087c0c909f22a8207ac0c9012613bc07a864f06fa011c6438555035e) (q (ReplayFast.packedGroup 6 0x1a8c80382ec81ef139c4024031920a03dc2d6823910ea04ac1cc8177006208f4345424d873205ac3d78227087908f62b189d9055108e60d48177865205dc3068239019a241407b85ad10ba0e3c0188151034a04942da85391162205a11cc9050dba00c4156801502ee183442e836101ee16b41c7831d053621d40b5812b06520ecc34585631192064c4ec86a3273a1d8c3b285b525221c3c45281490e461eac2888507091a13ac11382f30b6207bc1e08283021a22ac261879f0c5e119c11c823d214905de42e824d10ea05dc194424d80620d8407b85ad071e0c7414d804704c61b74482417781ee16b442e838f00620054482833920b622940d286a3025e16d429c88168063138c0bb86a701ee16b40d48875073206bc2da824d06ee241419783c506920ea42a68565254a242c07e80310b61093607b85ad0256127a0bbc4e302ee0932188c6950db5093612688a509e2142a126c85d01ee16b418f8015065209349ce86a705161ffc306834906961d743cf81df03a245bc8a980b121a9093607b85ad0f7e4564188824d10e90c4600a8338849b0c8c8fa417789c60ccc353414d906a1e1c1b886f30bea093207bc01501ee2bd40d48cf681ef05dc482801509c621d407b850519ed03de43a8177120a138c3fb88a50abe03dc10381af0c1a1a6c2da40f78fee21d40bb885d0d7649340a683c30d1621d40bb84e306220df419086a701ee1834478879f015a0e14455865108ea39021e1c85d0726229448284e30b6a14e494f417786220a7c00a83cf10ba33dc57a924d1c2e1b9c1d781770d761a2c43a86390bc6145c8b187d90f3e150430687bd07850f3e2de89050a9a06a40d788750b6a143c3b18757087634b41e785b08a1f1e0472d8a9f1149127e0d4887486fb2414271837d10ea127c282c1af040e16d4090875522b2141224fc37d10ea138c00a831110ba0c8467b87f70d161aec4528313025a4ba485a83ef0a150df60d4885d120a1c5c57a854c8653005467b43238ac61a2a188c32d0d4d0aa60d785b4850319342ad8561115a17dc2aa4207836a051e0a386a306460c4419481af03521ad435f86c11226081c4418815106e216c15983a1025a1e040c087691bfa164a103c147035e06a418882a9040e1ba417b86f10d820a02194c2a90d4d0c4635d814685530ca40fc83a5078a0d0c48a82c685031e6c29c8826840f00543a081f9035215d44c785a70a59076e29f8014828f0cac0a381b505021cc43534147836a00540d482810a1e081c1028731075606bc19181db0e1a0f141a0835f06860c4495b812501be197c304837d0b26051c33d82a9104a220c38588150a721d8472d42a9802a0aa21bec49f03020aa63a086e905ee1bc40818b1f07424a92140c3ab035e0c8c1e281a9036a0d041be830f062207e414082a88303220c3858851102a0604257449f900a1c943fe885b0a1a46ec1d089d8855304943a086e90f2a0bdc090875522b2396c37885f90d4d051e24f82a9028d25c61e88aed0c162d424b4c3ab266922361d58b828e9717f40e58656809f013c44645d78bae1d2a027c5a5009e4aa24a1c4e30206250a4b3c9672116108484a4967882a102484746ff87c646dc37f495f996228446788d47071e0ffa4adc31f064223ca4acc9590ba20e7c2aa4959872a0e442954957820a211a4aac6df0dba14b2181c3030f69122e24588fe92a7254c88d84272239254e210841b2241253e38b85028a530dfc12c852904a903ae19280ea90b3159c42c468799da27ec2af812d25490b764a78b3885470dfc151868705b9253e84c8a5c83c307842148427081e3f720f0c1e1085a105c89b494b92ea0d941df87bf0f8245643ab8dcf158e307434c8d86928f2be459c863b16a5229e12584028f733ec47d9841d1f6917363dc85d1073a21ea1abc0bb236a0a82116c357114d029611680a5012e10d465043d18b9a0c6c0da8cfc863717344a9894b1afe358c2b08395129e35c418d8d69128e28746e7875522b21a648fa8193182232ec09286c107a22cc24a3c1b10b990c6e4a58d7f0b9a253c6b884990a760c6c4a3495383562aca4a5c5cd12a6252c6b488dd8ad20c3435c88dc929717344aa894b1566254c9ce8c111b9e1d548ac86991ac525560d88a1c92a735c44a7c4f11a65252e0d585cc928f1c5c6be41298ad20d2c115822f02523e6a4a2c3fd25f61784395494389c6041c5194905802a24120e1c32d038525061318046927b1a5c954441997ce03a44ef440d86661b62124c249127a10642069132927b44f421291289133408420b842d221121ce8db897a897f00544024465869a21cc534434d97721e7c0b5855f11321c942328b81072604b4924834d0ec6138c3ab93031b9e2f145d886dd0a724a9429d869701fa12fc24a85110f6615f42478b9f085e2ea2232c79f11320d342718377066211941c683c488cb1e7c44c834d09c64c0c5e2833117721c9425d8465176122660d8879e90e706ac3cf434d869a1cb65d884f717210d363928103055a21cc5dc834d178e0e842b2872d254a26145e2472d824a04ac44c86c116e90d3624c85670a761ae4186828b1bba10042f0834d0e5a180c2fd487389e22e42413c3a1253d1f162498b808e4b04ec4cf81ab0e4904ee09d89cc808f04ac0238bad181504ee41389c30e4a25044e3853b011e) (ReplayFast.packedGroup 6 0x3bc3d6876900b229f417c8c5a827706cc4d082cf14261c641708a150ad2009c4fd82ed14224cec09d9393051e2752176c71905c2285446c80dd059e284c01389fb0366268498189e7008e12344ea939d14190b8617080dd14220b3c509871926064cec2498a1f13610b861678a130e324c0c4f382e113f60c840d989a10a7e29b4506808f14210b860da8718859f1c6416781b513f50b3e167871714290b3e38c8a1109261c642b484ab141613ac4458a0c836706ac38c40dd996223b406e8cad0ace124c1678c990366023c9708cb50a121cac10cc97d0fa9037647681b113e2124c1678c9904322a241c980dd196612ec655853b03660a3465a4219835623b206ec21919620b8406e8ca685c323b410c8cb1167a2f7499d8b7103562a240d889f10f1e32a210cc2cf1932086465a42cf836a23b215bc42f09d108e63469038843306cc658849311d906ce4768717196232cc2568859195613ac65640f987ce4c541f24079843208e40d982fd00f207bc2f485e70bc6078407c856f09ba14242be86610a1503e60928319028a03e426e85510ace226c28188ed126247d43b287ab05e60a6c2798331002a2184154c7170ab108660d982fd04320aa42c6856f24b6100a154c2fd00f208643e6831503664bfc96182b70ee2142407c8145055206a419b42a9811200fc02284a50356117400a81cb047b1974018423983660bf42fb856d00f2051407c939d08e506ce97481b284371b8c44d41b3843608e40d9823d0062353c2b484ab049313ac6a3423d85fa01e411e82150cc21b2462a423d80f21f34406929126f106ce11c82fd00f2092401781b3066a1f3411e424985fa4baa11ec6610061086e17e821a84730bf40f0821b8432202a0fbc409082a440a0c3d33107110346489802e80ef01dc8fd40a58ce607dc10d83b3094a1b9c45182a52342192c316822b05060dfc05280d103f626e40c384a50dce0ecc45182a504560a0c10d81f706fe19cc05280d103f62cec0c384a50dce0ecc45182a504560a0c10d81f706fe19cc05280d100f205444b491a108c602646638abd052a1d548ac939d0dc636320c3c239036a129437383b311460a94115821b03ee0dfc33980a501a225a48d08463013208f42b18249052a1d548ac91f5030d092625286e70766228c152822b0506086c0fb837f0ce6029406881fb166608f410d8239036a116c2b183b30456129437388a3054a07dc1bf8673014a03444b491a108c6026451e875522b247d4671423d8ce607dc1bf821b0766129437388a3054a08ac14180a501a201e40a881fb14b908e6339803081a31b1406842178d5a21920d9c94f10c1066e1b383710f6906660cc882f06ca1c2a0ccc36106d61c820b2c88310a215fc1388456829708ac06f80e303660e2414141158792085a017c015005d00ee0838baa805f00bc45084f10ab100be0178575034a00bc2ba856f022a21a4474803111fe17dc0b2819b027e066409c803b029607bc3a0825f024a00c40bd8059104905ee4ce87fb06660c44223405986ca0c7c1c7810305360bcc3d487ab0eae1e843e1817b08fa17fc02c83be829721a418f838f0506089c1188021005a21dc5738333038e1ec4412403b8d2214b443488e9121218ec11c8741121225540a5803b09321354462840d0da214cc412867b01ed052e0b491e909b6103433d88250fd603dc402853705d2240201dc03b15fe124407285590296088211cc779234e178c32d8661092203942ac8249236e126426f41658ade23a40b280cd12190596348852d12aa21a42b7831f071e242411c88c510a649d41f68164847318ec2b081691b9e0ffc3aa875f051e2104402870505d21a8c48084e1092a0aea0b2c52d0d22242431d85610d461af43828aff10921204248873308f210bc4804115805e00540d4857481ef3cdc16a402f806203dc00a88e9022a209418e829b02560e64017852d15d21d943d582f303de1d0400a8335043e06bc0e3885511fd00be00a8825063a0a6c095839902d606340d788ff0d22040c1b585631c0247d446487630ece1d9435187570f421ccc3d582910e8a148416a85ff05e60b3c31c84fd09fe00bc23f4115802a1d041bb801511d20e6419781bb078a06bc296834b11fe159457487630ed21d5c4258015022a201431580e122dd045600a84af0f26240446284910d2e37d433040f7831a00c400a845b11d20c7c0958165022a0d6c1998239121205dc07b4239802a1f3c9c982910d2222840a484d70ab20fbc85a4115802a116c474852d063e06340168333036e045445084eb078e231414c882c822b005408a88c509ee15620bbc15d036d059600a845b104a23a401881770e0208e40b2871c84730c7c00a80fd0206041c47f88c50a8e260445588a1100a1234765828f0d460a444844165909a1954427881f002a20941b0829b02560c7c1c782390ea21d8c3d487c102ca063c35082f30bb620647584239802a20941b0829b02560c7c3ab87a108fa0af40e385bb047a22843e7823912121a443df9159054108f618f84eb1d961a9433f4239802a1f3c145898112120d2c462875d1b9e20141e688fe82ef005422d882506c223a414d831f071e05ac296895515d20b843b1915911421e8439187bf1d6205dc00a80fd0206041c24588c50a8e4574455867b0b6620120bbc5651192))))) (q (q (q (ReplayFast.packedGroup 6 0x146c09a88d90ad212ac15d828d05da149419c83451a862a8c59185dd132631621a2c4eb1b9e1d548ac8d3b0d322a9219cc6b912fe1382191c135036204d40c98d5d0576300c0d5805883670aec0c9813501524c0c6018d5d09c60a3c46c8b9103620a4c06e9343036604ea18dc1350926064c6ae81b10576300c96981350926063402c42bb826a06c41918135167a34fc09d8339064604d459e82bb091e0c6c04e83d0863704d419c848f02760c8c59e831b0a6e0f4218dc13b0636158c15d92630eaa456439b80b90eb61f7c09a8339091e0d14240832307662cf42b48d5b07a214fc4358677085e11248d8870f0686138c30485df0c961bdc0148b290cf6351c16389bb01b90d1619c8481026a0c8c59e82bb0a72123c1e88d3f0c1612bc04e926c867304d41918b3d0ad24e7425582491a9d0c8e19181931ab90c8e0c983230152357a191c1931aba0c8c09a819310fe04b2191c1931a6e0aec191813b095e1d6c3ef860b013a2fec3af81930636357429c8135025a159c0b584930956352c6a08563085e4e8c4384323836204d218dc19306361f9c09a431b826a06ac09a8b3d15510aee0c982bb172a04d40c9812d0ace3574249811505da166c35990371112138215dc2bb026a2cf45548b91076604d42b4870f0d462cf4052939d11b2317c6a7851301b90aee0d58134855314c429a8d2e83270aa405481350576159409a831b0ace0aa424983950e2e07f46a4857d036204ec8b28dcd0eaa45640c991f5024a2c7406e431b85520e5409a831b0aca1c5c6a887810ed22cac42583230c72266438280dd0d460cb436c431b826a0aee0d5871715550aa638082a9026a0c6c24782ba86371c0409a83b9090a21646a7802704910aa61dc8484826b00542ac83670dba0aa42818031063603741c7831f026a22ec2fb89810f9e1ffc44d84f911c213bc31c812b0542158c2a0890b22b213b409d87bf1d62098c34f829b02ba13ca09ac0150ab20aa428180310636037418f86dd026a13bc063939308c20bec14884f50aa213b444d821b09f21a8c24388c90ec639cc47084f30eae0a6434f84af066620b409d4135802a15641b382a90a0600c418d80dd063e097c09a889b076a416c3c181e700ea162c3518641067213cc14d88090f521eac3d087c309d623842fd869f068a088407283c90eba13b21a2c1c70b924b1c15e43398552140c01881e7076a162c12f831b07e21a7a09ac0150ab20d9c154850300620c6c06e831f0dba0ee40c6825d026a0a3c279869f02ee13b218dc7f708d21aec92688bb0c8213ac470869f065a22fa154c01505510aee05483b9004e06c419c82bb09d6353a15dc3b90ace009c05486df027606ac19c816915520c6c6e785650eaa1d7c69f91590576396c5748495024a4d4406e43398152351a197c1b5065302a46784027a60602a427180a919e24e940138985025a04ec1ee835f06824d34347930301520e541908d4f08ca06ac554929f04ba29b429b8b29051e037418d8c03091e25441f943238926198217ccb9101522e4a096c12d05f204ea096c12d1abe02a46ae412d8a0604b40da8cf4825b04b46a9431596aa1d52096c5031aba124c3f385390a060e4c2af812d09764a7c9528d4b18c603f417ec53b05da0d4a17cc1b10a050bb62848ed68123159c04842ab8a7e1b9411c81eb026615e41fe859b0b320aaa11cc3e3236e08e2170c7b905c24234215908e85c3109420f909685ab0b542168423211d0b567da84211f610aae8e0801700320aaa167c2d5081502a600a849301521982122c1ab002902a60548014839f0c041908794833f24ec4ab870a815314fc176819f0dea047436c861b048a02a406d8621036215f42b58859260612b486883e3014201b40e7873d09e21c9a0e7c967039e0b82036c149049601b41968088839f1d3c1968a50833f091405480db059a14fc37d86d10db60cfc1a185df25fe0a0c57f40a985da188412281b10c1e186c29f857d0ad6216498186ed095a43441f180a103c21cf405486d10bbe06fc0cf81490e9e19948359063039e3eaa054d303048a06c425688590a7e43440f0873d01420bb430d857d0ad64cec34180a9024e0b3c50f822102921d3c871803905c10bb6122866285ab0b5484a8407211d0b5620882d485c3419c834906506ea407a16ac41d21150b3e59284eb16450916249801483ef07dc12240efa0720052054c68d1129016646c80dd0722097c2b4813b004e4594077831f00b20a3c6ad8aa916522e4436e812b04c60a6414d8345066607441bf84cf03be0b6c34b8b1101fa351c0548ba1097648940408d4f08e64d4a02cc02701de459409d88d901ba0e442b480590f821d5c16784ab11ba03940a483d11122004a167c0dd063e0ee44af40ef8a7a123c1464059863e0efa013c13b059a0164077848f004e236406e839726060c7c1678b630f8e315a167c53f11b203740d990390df60cfc3888f9b051619643518d4f08ca0a3c43341b38cf61a3c07b89bb0a6e34ba077c13b004e236406e930326764d349a1867b09c626ec6a34027804e03bc5bc933b19e103be46c80dd004e4c0c623829b072e14fc11487a505aa19ec81c86fb0e2219646784059804e01645f68b3d19e1016609d9303059a236406e838f0356124c06f8c03076621ac9ce83e106861d3c351828303de) (ReplayFast.packedGroup 6 0xa64199837f03a20b6c07e92a50ac6361a0a2caf9273a2d142758b40827f03ec09582e7031a30c409f8c31006215a425588dd091e30940a486331036009c4a28c1707de42fa09fc4050ac6305a07dc03101f60a3c23288dd0e5904ce27b802681f70d9418f8399008e3ac412e83ff09c61efc3e091590eae47d434c84fb02fa03f46c38031127a363204ac72110d2219432688ad11961b743e883150529021e434887b052a1abc02e401f810e03941c383dd003d014e1528286803f0054043857903b60e1c37d81db002a021c1c3848f00a6007c0d886e52322182430b81ab0006025403493030141025625b8437002e474a034c13f02b61f2a029c01f03b60e1c8c886170c5222dc36c401f83b60e1c37d8015010e15e402990dd00d21a7400a8087091e06c40ed83870dca08b412b84bd01f6182430b80030a4610dc007801f023101a600a80870af2076c00a8087070e123c37f8053004e1b9411680690a46464430b80950356037c21b8255001e005c00f886d026647044b0832d028901a604380e32501014e0ed83872322146404380150a22076c07180df12de123c338892b0c2e147401381b10dca24e4981823901420aac09982d502e20fec029802103a601a2008c0110032022209fc7cb02aa05647d740fb83b606e2043c1db002a0e1c86e893926860a4c8c881ab010e492c22c8dd3035a372a043c015070e04fc17681ab26864c0c49c81b1014221640f480e10e5205ec12a832d010e02140a480fa83d307ac013417b802a4cec0d889392606028409f81b5066e06ac1fc85cb01c2036c37e817b03d20b7481441e985ba409c7f58581205505ee00a9303127206c4034413f802a4c0c49c81b10526076c1c3919110b24d0c86e933b02f606c409f924b08b2374c6e581ab035b003c006934901cd04fe050813f004e11bc03482e0827f028409f417b802a076c0bd413f827e009a0bdc8592606028401386ff027e11bc2db413f92860b3a09cc149100242c208bc837019b13c40134079840e01e205fc3ef004d027e24e857680f349342d3885f0be1015e1298057200a090c80b40578482091c870400b876203340d580310352002c1588ded027e04e402b8491013e01ac0d680e716424b6c022846b004e18740188e2f06860d4407380bf0ff607a422381c100f20a1a05fc929066e254a02bc027034a06ac066800b056200bc3e883b11bda04fc09280310bee15bc0d4801500ae122c05f8717022e05ec016411791ca24bc40a836f102e126467f40bf876203340d580310352002c1588ded034a00bc3e880150bee122c12481250aaa193414088eb10ca0e6c2178483017e20bc0908e97102e1d5420b8703112502fe0d5800b03520ec40668015006237b409f82b1017e04e40bd87fb1c5e16e422384f7022e232a154c0f7209a205a124c319125205ec36d895b0cf623ac07b882e817f191c8d082c2801706ac01882fb035606a400a800b035206ac0178027017e1c5c278889c84370cf418041e183c2009a0d9c3830cc5064e00a800b801600b20a3c015005903fe07f8026827704cc013413587aa009a096c29b07260c841b0894081bb0e042ab4059866642aa013c059026a21840138cf5028e33b446e8059026a21840138cf5028e33b42fb8a9511b20374675812d0276086c679890b0ac633a20a3c059026a009c67a886111b2037409a8059028e2a5410d8cf30732064a013c059026a0924676802709d633aa013c13500b2051c54a824919da06cc06e839b004e33cc0c9c19319e1092602c813510c209240d58a948493016409a8861049214ec0478cf0849304d402c8ceb0aca06cc06e812d0276086c4858cf2843704d402c8328836704d402c886103660cbc679402780b204d40138860836704d402c8147152a0e842b28861025a04ec6788493032633b4360809103fa04944838cea8327131c096813b0a72016409a886109261a1c94f84bb01fa311c17e8cea828f016409a81ab10c104d60da812d0276064c27980150ab204843aa9159026a051c06e84b9117606a410d4147826a064c279812d027600542ac81210eaa45640a381a90fee13bc44d9189117504d60c984f3025a04ec00a855902421d548ac85390a0604d406e83a3065606a40a38ef3113629bc1a0929f1cb6136445d4135802a1564281819309e604b409d81210eaa45645748134832704b409d8377087e06a406e802f113604ac1cc85d90a06159419885cf12164a941a48e4f11c104d60d4889a825b06bc02c81b110c101660c9813503660164096889f1ab9016609a81b30a760aec1468493035606c402c8c02836706cc15d813505520c6c60182491a9e17dc0d88058849306cc154824906370aec09a88d922be03740548493036204ec8b2831b026a0c7c1ff8d4304ba06ac551431b8ad20be61768338855306cc15d8193026a04b46038d5d1a96131c1c880a90362357c09d82a707fe318c18f8b2d25c2103211fc6130c82197a0d9c1b306360aec0c9813506460be40968c071abe159c0fe828f06ce0eec0d88d4b172a0aa409d8dcf0cc61d7c3048597107e08fa17cc135064606cc18d82bb0ad206c446c84ab0276037417c8c0517fa03a42758bcd0b0a2ffa17cc13511b2037419181b102760c6c2b484ab051e0d1417c8b8b01d213ac5b1858517190d1609a81b10276)) (q (ReplayFast.packedGroup 6 0x20040e881df04d6099c85441dfa05e09a481941d1a14e42cc1399030817b02f468d40d186ba45ea019c0d512260e9c0da899305ee0cc406a85cf035e0de41a593011226264c01981b501a20e3430283a704ae0a8c47288f50aca077c0e8829501fa095495293251002165c36a41df8b9e184c198834903be0b6a151c33101aa173c0d783790696244c4c980330c2606d4068834903be0e3430283a705460b6e07280498db61b64024866085474c0409582571326074407e829504aa4c9436a859705664a94374429581c607a2019c1b501a21814489838901321d1c37486f100660a5208fc3730de620cc41e91590e6a10ec02c811f119d074603481490b2e1b6202ccac703a22a5c0548ac900b21c5c56541d1836a236a02cc8db036206d454b8a571346236c02c8a6326762b2429c8b3d14e20e4424982eb03a20ccc5458a7f003a2b0c09782a883a3236c1758a8b063e4cec5648539167a074453f829b1e5e239c0e38df083a3236c0e888e70cc60a8c0e2405991b62cf4538828f072206c44d188d9003a02a45458ac302922b2409782a7063e29fc02c8a5681ff0fb407f42d586e60dc439242cf859e0c02169c89d0aa64624295425d9196236c12e88fa85a322f412e8594859f1e6c12e82f6859b246412e86148577230c38b88ca855721043c58f8f0f5d0a963da88650c221742149c09d0c161122032d02d00ca2aba024c66f009101962ef80648517443c121910885030d2c74d838881f3011407c4279a22a092488642758866090c02b418786960cfc0c340278846009a138c421004d098e214802684a7105c0134249882a009a123c411004d090e207802684731024013422d885a009a10cc427004d08360b48ab882e3158c0b842058ac60d5a0fbc7c50f6907ae19986e083cb4c8c43941d3803a25120dcc0610bad06b69378488831f16842544001868e00020bdc6470f0905d61cb826282e30e7c13c416582d227e209fc1a5036222ca05ec9171b71029648d8c268033006405e4091802239fa047c899004d007600e81b1003a15b417c84b9003a4e742fb8493011e0a2c1a580e3067e04fc186848f1026435412d83cb0902237446c80910ada1ae405284e307a209c460e8c3108322fd2052c4b9003a4e742fb8493011e0a2c1a580e3067e04fc186848f1026435412d83cb11b228a468480a5198d04fe00e828b067e0c3429f82cd23224d04346801f091e4e9a047c01d0ada05942be8981273a0c3404880a1011e123c409813e82cb0074186856d0d72142410c41078836009a00ed39d003903ee43d882f0c9a23ac39085630aed032e0a180cb040a223200ec56d003a385c01740478a6214e437c401d803a17dc4c0813311b5007602383670122007422b86070642158c3fb898111f2231c14d91f50cfa41d200ec5f7003a011c36e80910ada1ae401887f70516260417481070d321d8c3ab883501f621440b281458906009a07dc6dd025a048446788f5121e02b407d41078afe04b432740478972011c2e8405da2b2017443d404789720244417836d0bee21ec2b68e17130223ac32688cb0cfa00ee14d831d0256041c7bb82a0803b17dc00a80910ada12e400e886910f617443da882f0dba066c0b582291c2e260447588cb05363cfc33e8107063a1aa200ec5f7012205c400e84bf10b61ff436e812d0fee201a00ec1710122005492985f7003a05140ba817b04520a3c2fb801d0122260401d888303da09d201dc29b051e011c46d867d007505ee2fb80910fee2214479832106d105d6114828f0bee005404886b90aea20940b5804706423ac447487bf0f820ebc365832d0f1618e478588630e4505c6048801524a617dc00e89191212247c22b86dd0fee260449688f90c0e231c2b1867d053605ac8fa81070ec6069c5d541458bee1fdc04884b90f2a0c0417b87470efe04a402340918b0a0242094c4970eed0246048803081f718241c440918d7225942b684510d7212e49ce858505160d2c2fb830d260604a40a286d10db21a5407d90d522a6292c04881b105fe280a0a2c6b9081904a649e828b06960cfc1a48585273a0c3498188d90ada1ae409482e305b61a5419990d5041a454c0a28b8912e242040f290f1222644142ed84cc828b25c4840815f1f8d04fe01383e303ee17848df91d100f6004a094c6b90db203ee16886d081231ae42c2818d11ba1b4434a82d105a64e74981832706660c642b680fb025215f4048853d024a496c92581e901020384294813f1682338c0828ba08253123c072802707c60b540828b4081f706340ba84b9036e4c0c19383330972112c46e84b916122c54485856316250296018856902560b9c0c6817101f6097c9ce83e102921a8c09484e3260602940a2834d0956038c24783d10c6602744b88ffc825304ac1cc81ac81f705c4018856902f6373c57c8b4101f612ac00f812916a20484271417b82560e640c6875522b20b740c74129806204a40bd802709ee2d020bdc37f0d2e123c07186db235209520b8c0310ad205ec0b884ab0902123c07188dd07a206e4271930306661a5c580813e837314dc018856902560e6440b929f0d4630941388d8c82f700c4095839907c20f6c351817b09c606b615484fb119105ee199831082e30c7c0c6894b06ca0c7c09583990266307407d801f1b5a1b74096826309c6) (q (ReplayFast.packedGroup 6 0x20e0df817501520d44190810324a202dc196808304021d6404083130ea61d3205ac0010062025c0d281750016256416480a9130e02d424080c506220d4408180b70eaa1f8c32d8639019222742a4855b017e07c2064c103016e1d543f188411e2a1c5c38288a1120213240f840c5915a155441788690ba21934432855b017e048431d842f11261d5205ac6630061025e16483b70922150c31280b1058a02d496b824f065a04f4064406b86422052000c0310352000409988ca800300040d2817501b2025438b821b1186205419683211d2613ac14c896d1139000604a80d90352086c42b83ad00020c9460481d725d201ac07284910dc20fac09d406b812a002c1d68001064a30241008afe80030c9414f8afb034a036437683ad02de050409b81d7018a067419281d7023623dc010800101c6038403583eb03d1000647b80eb064a075c14f919b07d204ec072800102f2117c33a821d2442475a000c54f000210d40df86350dae475c549823c8003000425b84c5012d036612281a5012a06a4462800b0e8213ac45082b101ea2bfa069c825018f205438b882e812b007404a409f87fa434416140958266033447d403b8cc6027c4688095013e0b0405085d900750286364866103ba3df4481403b808e24a401d81b6812b027c0238331036e027c199832706620c6401dc6c9007602540cd801d008e02842e881290599028602385cd007602540cd801d060204a412e409f807600940d7801d008e027c9b4924d0c7211b405080590f3a211c33388c7064223c2050c0a109d622ca050c0c7064213ac05088c111e222f2063c85b0afe115c1ab851e813f00940d782ff0076025400e8047013e11b40638457018e220c42d88f10afd027e00e809e818f1b7405080c7116613ac02c40c7825a0da2050c61509d6231a04fc72f018e0a4436491b725f603a2012c01d008e027c18d819f01420cd4012409f808e06dc377801d012a011c0ba89370e8e18f4069809f1165034e2ad857705ed0096377880102920094830403b808e034c23080d905d2007404a86dd08da0d9c18d835b0b4605dc49b803b00b204b4467403b89d619f409f88bd0076248212ec25d077e0b4427587bf12c604fa1adc615118e246431884870c0d0c6e02381b681b3007406c85a2830708fc091c9030cc1034e069801d122611b2069c3b904da132c0878e170a0e22ac0c180471ede034c00e923f08d24674926864105d202b40f280e90792039c011804101120cb409140e981ca04ea04ac01d002a228427588c4808f00540d481a50bee05d40b4805b06b6011c10b8094808f0d6c0d4800b0bee06940ba826d002a00bc0f387830c8a1e640238dcf0eae1f04074831b07e224a409483fe86371e6417f8357063503a627580e912410d6e2fb805b0bde146c07281e502750d5e22b828f10b50d4e1f887970251011e0d481a504da002c3cc85f702ea00bc023805b11f6231c46788df025e238c15486eb0f3a1404423435185da209217cc36106da21a2178c2f911d506e6879912f0372414200dc5db0035078e17881e2869b2a640958c9c83c7161c2ed81e310550d1e09d9077067d03b697d90d1203a03b21a2d0d125f61c4a19fc33f049208b47ef433f9fca094c89d4027804e3f5c1388fe4804f009c1169130867b0f446cc860b17510ce62c883df086d0ca65c083f707a10c768588219215d0ac60db80df05610bbe0a282b6855f232c09a8864855b04a4180427b817e11ea136caf5036d05d600a80ff0916007406688ae821f0c9c08740ff82ea189c07f80d50e1503fe34481750c4e002c44b856304f623d414d82ad02ea189c005889707320abc1d2801511fe03fc16a86dd00620c7409591f50ec61d9439187ab044e0bcc0f782830dd20cd406f81b2840705ac55b417584f623d40ba870b053603fc3928397002a23fc36e81a9055e225c7c18763067105d62e781a9112e0abc07f8725045209ec47a8397002a23fc16a86dd07521c6c57487630ece1c8c3c68689017618ec1778df881ff03fc019803081ff09ec0d48329112e0abc00a88ff0dba23d4385829b06da0c7407f8627072e080c38d817515d21ba43b18765066a1c8c3d582f303de09b448a904881ff03fc38d820381b21ba207fc27b11ea002c44b839906521c2c18e829b06f2159457488c90ece1d9439987ab05e607bc10180310e0602e41748ee102961a2406b871501b6208c2178e7b01fe11fa13dc27b00610ce634c868884f70e8c2e78913065606a410388970c4e1a24374839d01761a643b18767106a1e3413d86630cb612042488639056e1c5213dc72504521c2c05488ff0c120e0c48781ef0df209ec142863b0e350a4e29a87210c9a10bc149432f8a6e12bc91e8292865323d4095889680b70ed401881e70b16124402d4323867e4af218dc9ad077e0d9c41243158e2e09fa188c27f0e2e1a42186c60b0c450bfe4ad88eb063a20ba17ec70d0b161ac449242fb863a1d1a17cc71711c90bb638b881485d7208c19f91a085c70b8c82c824320ad0b8e10c824920a90b86170904f04e2415a170c2390492414a16dc253045a415a151d05904e2414214acfef04e23fc2021d00f04e2406201fc03f00861ce2139c7170a5509a600f8b648037006c17892a284ab221c005863083bf1b4c2a287f883a31dbc3b9899b23c6) (ReplayFast.packedGroup 6 0x237a076c0cb02260404076411383521652086c1090182015424984910902044c0938607021a18c2093c10900aa124c248848100fe06bc477864f020203fa08dc919000223e2089c11302360954086c42f0219046e303800b0b29044e58f811b022610bc30381af01aa03fc2bb857e82370434089c631035e035407f857710a1043619780ca8213030402a8493092202a424087bb0fe6143421785610212233448f807f035e035440380ff0aee216a060c493035e03fc0698055092202a424080c1123e181c3188101885e0cba060c6ef0922124c0548481021a044c3dd87f3100e10bc05d82b7025618e406091f10201044e24981af01fe1244086839d0dde01543e880a905aa1b7424082290226046c197820d085e15fa08dc16910a23ccc4774113892606bc07f8055092212040dd86cd065e10bc31e410d892604340dd81a905ed0436249810d0352220a086c6ef0922124c0d780ff02d201543e880a905aa1b7424081a9110a221c3fe8595072e0a6c04e860b045210bc3d787db08910156249801509221204480802f000201fc2ba890900aa21a421f81af104a03fc29b85dd11421fdc07a40558152124c00a8805005e01fc48480010aea1a4405d8491120210bc240805502e214b43fb88a1013e02fc06f904a821306a43fe4101817e2302076c1a9110d032e0d7817480ff081c249801501a602a41818493002a1204248800b01a6081c03f80a912aa032c07688c50d2224042ba848711421b0436c832d005903b6186862301da1c5c04140ed85760c5429a8955267e1f843ef875f1076373c4878175018e0ae438b8111090e2272065c48103ee19344328869055e232c43d85350c1610bc222816b0fb61f7c297883b115a243c16586c1086220ba03fc07f040e002c5cb407f81be01fc10382c70926034c0a3407f81c612441188233086e0d641a1854702da034c005849303160404084810d022609f4072807f01da15cc25980e880ff032c4b584d100fd034e32484930152005424880df01ca1394143823324ee1cbc31a85c1027502a6069927701ca124407180a904b2160c09d40a981be038c08d80d30152124c00a86590c3e184c016809526b21e0c3618b57041600340c38e31036d046e06980a90922038c06f80e50236462c32c92368237244c93b820b1a3e0034304834681eb14b4480869102ae2422079c00110a215fc0f68883085e0e742b1819509d21d9c31d8733102a11ec3fb80bf106d034e248849301521b3431e842f02961dfc24080d30922124c05486cd0c7a10bc0a5877f0902037c07982f70ac613a405d86990c721d9c32d81d10e66187c309869308f602fc3cd40f3892617dc06cc0cd0f35034e00a87410de218ec27482f70352086a062c22b0cf20a0a059c931126a21ea054c4910152196407182590b061284062838504b602cc07990d101d102ce07180a90cb203141c2825b045e069440880b30922263425080e5092600542408f79019e200c111832d12aa00bc15c80d305e204b413940c581661244054865901c609640e3898d092605d40db8001005e0bfc3e880b501c612840f340b3815219640718389104102a607280c5015212442498481094602cc04a801d249a1e0c23082fd005e173432d83490696187c30982091d3e071417f88010bd6046c06c88ef0c9e2214490842f032203d208dc8510afe20dc0f68883085e03d605f80c081b307bc00a82f905360bcc3d487a101b20f340ba87d1055103660e382151d560afa059c0a909220364059813a81d719f448788390f463efa06cc0a90276124c25180c50922160c06c8221065a00bc1788491092600bc3e8865b20ee0034414858302ea037c17592390da219ec07b80c68167079405680b309420f9a06cc58304490316054849106f23b7c072834b04ae04ea054d27701ca088c072927709260c6419a88a9065a196c11081d50c26031400e8209126602a40e880c9819a1852062d2770296071c249802f09220fb42408015018a069406780c905e1033e2e885550c9a21940ab887a81931c5c15c854904fe14ac05d812b085e0302062c1750fa202d617885c7018d02a681f86c711ad025e095887a8107230c09a8548800b00140838271221d00168808219220500060d48001034a09b2000c1a9006202a404180050326000402a8303051e09ca02ac805051e2422000c031015202d42968001130e22842ae808303262424002809712b20eb40d280a9100a08a41b189010a5a25540ba8169095e110c02a87550632182476682aa816b064c04b8005010600c405481a502ea0c0c38b852b11c61522035c06b0e2e0c844124097810600c40548001076e124401686610cc60cb414b861d024e1a5c75e40058602069404b882f001600c400082e7094e02a44aa808310d225640028697052d00163da85d1045205d429c81690336085c43292630c161d543ad8bfb0f5e1e2433582510b76033c3408005037a207204bc083006202a4434819b0aaa00044c388ad0aba1ed44aa83b7075a05d40b481210eaa210404b800b12b2174411487af0532193431d87050d460c042488661052e198c0988f60812f00c4054886902ea020c3da88650016256410685d0810700c40548001076e0b240d28175012e02d43048613038a187c041882f10d21f44090875f107e3dfc33d80930601)))) (q (q (ReplayFast.packedGroup 6 0xc0c0b58b1f02561d8c3b5828f0de214ac0ee866100b6152431a887101a216fc24a8085018e23dc0f580fd01023802042c0150056255414d80eb034e0aec07e841280b7015400a86610c8e20d458f816b00560bc4304807512aa059c02d881501820a6c48786a3034e0aec07e8e9f068211c202dc0a70a9602bc2ce80dd0666042c042805a816f18240188625016e00ac00a895500020bc438b82b90a5604b4378815d018d02de056803100aa00ac1b38083019e23540e380b50ec61e8441a82f1077a1c5c08a8549016e205414d890f057a0aec07e893e816f000400a82b900561c5c4aa87fb0e7e227424382ba8107033c04180b6819f033c32640b7816e00c433186db0b7e012205bc319028e01d4015801512aa0004199803105e2031c33182f90c12198431c80b70aaa21ec07d80970ac205ac07687050d4603cc0cb87630ece1e8441a88790f1a243c11382bb0da205ec33d85d1057e491c07ac1c7079a0c0a079c0310cc215542b0800110f6198c304802b017617445748763106a243c0bd82ba81db000443d837b0aa9025e000809711d5033e18a802a816f00ac1b38075077e1efc8ac80b58056000400a82f10e2e0ae4418827e81670c9c35a81cc805702cc0158175002a1a4429680010aea116c018802f00aa0c9c3a081ff097e0774524890907b21b6a059c02f002a1a4429680010aea116c05989090c761504018880505d224040a280f4816700ac0ba80150e820cb40fc803100aa132c0d9402b800200aa054c1f9070501d600080b280b7088c0eb80a8808f19340a2886480171a5c46540018352011c0008147066601d2000c03100aa0004005805b0ef203b40f0405b80ea016c10f81d900620154024405b8352051c023c001005e01d40188047034a05d41b983b50352015400580150d2e146c2c581e700b60d741f88929055a0a943cc83bf0f821d5c96380b680eb00c402a80010016033c0d280b501e6011c03a83b50b16079c1108ae70cc607742fd85c101b6130431b815081e702d4000802f034a05d429c8169006206a40cc86dd001603cc2e888eb105e155407b8f33024219f4114875511961ed442087e30f4e149c1378865115a15bc24c864d085e051422a40f3800200bc17681a900162564000802f034a05d429c816903320bfc36e8015054e1c5c090836f11ca14ac3aa829b1e660aa43d38261024a04bc17a8efb113902d601880b500aa079c2e1866281db2bf433040b58352000401781a502ea14e417f81c70169034e02a8662819f033c0d4803100aa005428d802c819f1e54000802f034a05d429c837302d21b7400587770e8e1dfc1148f3281974cbc33140c9921e233a061c935000224ba060c81511922392054c1fb0041027e31d82ef00b10276121901481070154018407f866a1b6a035c5650aed01260ee804880ab020c249806b02ea030402a8015092202a4240807f092601ac0ba8169092201543e880a90182066c36e84810e020254069826d003a129c04e864d0f6a219410b88eb0e3e1744456887b085e182c149884f0452156c0f3913f0f6e1f6c40f8f3f0b5619a4340409d8922124c060806b04da034c0ba80550152027c04e811b024e238c403409f892601ac06081b70182124c00a806b01520e2c00e826d01a61b9c82d87830ae20ed432c864101be203c11a8306813b124418f849300d605d406980c104da1e6404a80550fa202a40cd8697013a05f43ab87c1077e0724094409d89261244035817501a603041368799015201543e8819b01fa02740bf87570f820efc09488f71169027624980950d2e124405480c100d609b4069817500aa026404e905b0f0603940f386b70cb20d4c0af8ba4813b1ff404e88868107124c03580c1018501fe181807f0e2e032a03fc549065e10bc13f406b8926015405480c103361b7400a8491034a033c38b807f0722020c18185530a9209fc114828f11e2182c29a869904060c64035876305320e040a64083819e01fc1c88491034a015424980150152025400e844d013e020c06486990ffa221c441813f01da08a4147860b0a6a02fc3e08f1304c903262ca91891179020e249849101521d9c8ac87330f7e032407680830fe628ac2bf4083885e020a076c7fd1456220a064c7bb14562142041c0bb0ac605ac00e80550dba124c054848109d211ec31c80bf249a230441b87eb124101fe249807f01a60074064407f80aa033c38b8491034a124c05480c103361b7400a8481126a0c0c2a98b1f0a9209fc295816b0a6a182c217807f05e20c7c8fa876322b21f743df8449267e3ac4041823b089a1c8c14d80c6819f12440d280c100aa1b7424980a9090219343da886510f614d4305842f02d6158c06785d101a601fc17891f50ec61f7441a87b3267e0b2c24a83d3055e19ec2d740cf8c9a21ec2b18865085e097c05d8699019e1d9c00e873304f622b2065c64d02022192060c493019603b408480550926124424080ff087e124424980ed0226049c084810d0452097c060805509020004079892302c9049e443800111dd044e24880ed02120434114825f00aa124c240839d01fe10fc079816502421e4447e40ff8c9e040447740ed821a0424060805509261244240839701da063458f812b035e03fc485857723ea4a940c0876301fa0ddc2e783310eae0d2425782df0d2e) (ReplayFast.packedGroup 6 0x2202000c451000101960328000810b03e40004083a57e000203fc29d000101e68168000809f013c000407783a6000203ac985000101ce1ed800080d70f8400040698e56000202ec28d0001016e200800080b3169400040498ace0002023c53b000100fe2b480008077123c00040398afa0002019c57b000100c62bc8000805f14f4000402d84d201ca015c1fd000100960da8000804706ac000401585060a248bd8802801706c40004003a3e6275a000c031002a035c0128001036e00b4011800300aa00e4005803b00661ac4718868500d2126a00ac015005a009402a80011bd5005602c80490d82000c011802d00aa016c330805d006600bc0128001002a00ac0238125007e0264056808702e900fe11b8281062e00fc034c0cb0e71011e001802d005e0b14012805500b600cc01588650c9a10bc000887b004617443308639008e081202ec06f21d9016e02d80550cc1016e02c83b7012a008c7bc4059805e00b4012800300aa01d401d823f079208240198685066e1b4a019c3c9030500be016802500aa00bc03a803b047e0f241048fff024500be087800b804a002a016c025001600b4001802500460ab4000801d07ea00bc494819b059d00b60018025002a00b40018025002a1d040cd8023055a007401280030002073c16740258046000c000802500f200740d783a9005e20040ba85cf05ee1e5424e89d90aee0e7447c402580aa1984001863900b6017401283190662000417b87470de21fd43e4879a804b016c02e81af02ea016401983770b9e0d2400180550cc6077c304802480b306bc0ba800300ba0164017405d80b6008c00183a3065610fc0d7817500ba3b64092800300020054034810305ee1bc41d082b3254a1d02034c0030f2901761d18ef30656017435f81af087e43b4107830b003201a202ec3410c86217c187405b8046000c02d83a31de60cac36083410c860c3c0a190ec80b7034c304805d035e16a402d817506620094369405d81a617f400a805b00660cc42e786350396170c6f1405b835e05d4017800300b1008e02a802305ca0004024805b01aa01d408881b680b7016c001830100aa008c172802b00b7008c001805505ca081c01781af02ea016600082f70e8e1bc403587948093000c06c40238046015400186c900ea01240008149100200bc0d7817501aa045c17d8e971432098c12990ba8093008c01780550d9201d40d781750c12016433081dd0c8e012202cc0550cc2016c18c80590046015400186c900ea06bc06a85fd0da222dc1ae84c1012207a202cc02300aa1b2403a80d5035e067c0ba802f0c1234b43aa875f22b220fc02e80c900460154364807501aa06bc0cf8175005e34b43aa91590c12017429c8373074a1b74000829b0e76093402c405b804601543648075035e05d401786090cc217f432386db009314e4000867b0bf6047a011c20726d2002e0a3800380060ee4015800b065a0154142803a8017000c1dc80550002016c00e86c90b3e19840ee800b00460d7402487070e1207a41a280db019a0b8404288b28093000c1dc805b00aa07742cf8bdf0075002e02a80030772016c0ee803b0b3e17ec35886d08007034c02a800300160ccc0248075007602843588ffe8093002c1998003005e034c3048055035e06ec1bb80d50b9e05d47be866103ba0d2431c80250da60b7c45b80fd1a5a1d5c4228763000220041698e5b110a38d44594025805e14e4000867b0d2e047a005c003005e034c304800b066a06bc0ba83730a72009402486d30cf61bcc419883d22b21cd4090805c809301540ee866101a6177c02480230b7e01fa02ec001102a23cc574888280930cd48f94025866a034c02a803b1e5602841a086b11d3d002e001802f0dba0154000887b105e01d447582ff02d6025c1b6801d0d920a6c33081490ba2193405d82a1089e40c4857813900ee091c856400380020054196804902ea000c005802508b621ec1368555105e14e41d0929f010622b2012c32d01a601541038913070619840ee820102621b4c35d86568017000c02480550b36063c1db802515fd000e059829f065a002c02e88b900050176024800106ee06da005c05503b2000c16b81dd0125000e14f804902ea034c304800300020054779845b014e002c696805d0ea9002e07e810500162442053c3ab0d56070a024c32d01a618240018049053e0e0405383ab031e07e4355863f0385029e00a8049065a0574468838101a601543308aff0e96080414b84711f26087a024c32d035e034c05388ad09d6232c14283b700aa02a42c7804881532bfc0e280a8814f0cb4041c6c10db100ae041802a810b22f405d8614805701d413f802b0a5600c402a86f103f20cb40c78663043e19842e181c0805700042a9802b06ce1a640188763106a1bc4042850d00aa01d4015866307920ba430486130a92068404940858d321d9c3c6803100aa02ec061828f0676491a041c717005501d60188055002a051c33086390cc61824000805b10f605ac06785550ac223ac03a802b12aa06dc57487630ed21e8442587050d46103436882ff105e19ec17c887901060afc11380f4810720d401880550cc2000443d816b0aaa00ac4878dfb057605ec2e8405b806201543318001036e1824018805500560d9c04180cf00ea000400a80b705e20ef438b82b9016a)) (q (ReplayFast.packedGroup 6 0xd3474b40038db2000c0008511007e003400780e111a600440028045268e170428b85150016009436d81bf0d1e1a5c30c860107160c141c14003800200fc006800f002a11bc06d80030122198436c91f3124e0a1c0544003802a000401f8002802300140078045268e002c00a80110112026403780270032000e00186d8803300641894027801e00542378005008a0034048866100a602a200cc5fd0bbe019432b895d00310086037886e803f003c00a846f001a096413a8464802b003c0248005002a0034015800f000a0114005802107d206142c7801e80431264912401fa3a201fa00ac0010109003e002800d002a039c025801f001e0fa42c781e107fa0124000401f807a0782007c0cd001d00761478013923a2eea007c00d000a0054073800f00ba004c4148023004a078401e90d1143202c432e87d708ca30946c68acf0a82346a00bcc2915a623c45de4015800a003400a803d0072235a00ac00d03c1004e006802a801f011c0179322800b001400681e9001e041c10c80db20a5003e00681e9000a036c1514005801a07a40078017001a025c002801300e205840aa80a1260e084400a8271003a47a48604015802a0034895920d01c21dec3f78042803b003400b809700e2003c009816101424c1c1088015000a099c0308271228a176c07081f500861dec8e18fe8801f005c00a800d0082025c0028071011200748f480f10042022c0078271228a176c421818d001647fc31b87e923b1003e020800d012e01c407880210116005405c800f1e9a44ac2e98843031a11d48e890eb0092134c03e8095005900760068017012e01c40028015003a42e4895815b241a02843bd80e1260e470c4a48042803b003400b809700e20054002826704e243040ad80a101c24c1c0218211011a00dc3b68fe8802f08640838015001a025c03880e1202202342f690eb2265005600a8017020e086487a4017801a43cc13890fa802b003493b8096802742341389096801f003404b81e900e2029a006c0e30076015400f80170b0609640728033001e0f8c1f2887d0b1e00348df833f02661fc2007c03301be00c400b801301c600ec02a801d0b8a12c41f3800f001a3b6c04d84b50c064814373834f06b20054329401d80aa002c01d80170b06007c00983d101c612040778027003a45ec027402784b211940668d8d147204046dc401781d2004c02a801700ee194a00bc055002600ec005802321a2459c93b87d307da007c00b8639004a038c240832300a245d401383d106aa0cf4184842f0ac611e43f287571b9e019c3f880fd00f1007e009803b00aa00b494d91af076601ac00f86330be6076c08e834301d21f4c971401f80760154009802d253646bc1d9801f21aa170407492770189005e026802500aa342401d83d1085e004c31c848100462a742748bf50052016403985c10b8a015c077801680b30134009803b00aa45ec1f18057005a46ba02bc03b009a160c02a80250016280c1e88d09085e038c2408259056a07dc197845a809b039409d8029804a0154684803b07a210bc00986390902008c54e84e917ea002c50180df0ac6038c1f692770bc201dc23c8323235e1f948ba8757095e07da00bc03b00aa07943f6845306520cfa009c1330016005c01d85830026039409d83fd237e00a406f9277050e01540118c1d00ee027a014c07900b20b6400c401780aa037c01180e500760f442408017027649dc1438028802f037c026828704be015401d80e3004a004c0728033002e008c066808f00ae016c1248fbd01563e8a02dc0931fba3e947d480630baa11dc0a9405782c6094c0af8159045a447c84a937f2179013602a803b004a004c07280df0066005c026808f00ae08b41248fe104d63e9a02bc09304d60b6c7d4404d8902015401d83d1004a039401180df002600cc00b8029026603340568c1d184a084c041402984422be411080cd14ba2ce45a282b7003a251a00bd27707fa46fc1438221002e00341f383e520ee164419c807b00522be49e3877d1299004e02a803b005a16642c7802501c6004c93b85e700620394019806902760cfc1f183e70b06016c007800d04b210dc04d804d017a0cf405f805708c9013637284b50ded004e072805500ea097c01d802d0b32163c01280e30062008c00580df006604cc066801302761794034809f009a021c15a80bc810f01e493a80f112ca0462026c13b001a470403c804d0442021a04fc03b00aa0f4404f8d8680270f8c0c483e70b06003c006822104b210dc04d8013009e12640f984b50dca2532009c24b1772346c147801280eb037c14380af0bca009402a8bf50266033460e8c2500d201d46198717186102be1438055019a110461240ad8266033460e805b1849027e04f8dae815303343eb407b808e02a478f8f1d1f8a094c03d91088153011c1168de71bca09247e1807ba37e223c03d804909a249d2053d0eb0cc100f601e802b111d00f61f187ed07ca163c01e81e08133008c45340978132086404b40998132090c08391268133026489540a1a23609c48904099847244da03ed12f225a44ac04b92770372195403e4097849209c48924095805e05cc8b94039809200e203cc49900f100e60178038812744f41298fe68123024410c82492271024689e82432281021e12c82dd16362be45768295051e) (q (ReplayFast.packedGroup 3 0x3c0068005008a036c00a80e10002234c9a385c10a22000c0038009004211bc1718023087201b436780110026027480c4013801e0054237800d0516023401a824101461d0c3a487750026090c87c90bd04ce1622009c00d2576450a008c00d0492086487b9013220e099c055400b819a00140078045001a038400088d3268e1b4434b868f2592036c00a851100060c6401f846f05c6002c0128023017a1984312814f0c72004459a8b17014a005c05d871715a10046007801500da0c642378081001a0cb40d68011014a004c0d182290eba00740b487bf063a09e43c5805f04ee006c0f1866d07ad004622d8c4d13fe) (ReplayFast.packedGroup 0 0x68005001e00042c1897301c2198c00f40018016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36068 : (runProg 6 (evenMask 217) (s36068,get4 s36068 0) p36068).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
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
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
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
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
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
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [60] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6215 := (m.poolC false [9, 53] [60] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [12] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h44 h56 h64 h72 h80 h88 h100 h103 h116 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u76 := (R u12 Z565 12)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36068 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3767,(R Z6947 u88 88),(R u1 Z3 1)⟩,⟨Z971,Z5143,Z971,Z971⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5546 u100 100),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2714 113),Z6014,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z141,Z4196,(R Z7233 u88 88),Z141⟩,⟨Z1193,Z5242,Z1193,Z1193⟩,⟨Z2030,(R Z5634 u56 56),Z2030,Z2030⟩,⟨(R Z2970 u60 60),(R Z6187 u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z466,(R Z4406 u56 56),(R Z7644 u88 88),Z466⟩,⟨Z1396,(R Z5345 u20 20),Z1396,Z1396⟩,⟨(R u45 Z2304 45),Z5724,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3211,Z6438,Z3211,Z3211⟩⟩,⟨⟨Z696,Z4674,Z696,Z696⟩,⟨(R u93 Z1532 93),(R Z5460 u56 56),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2491 49),Z5816,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3505,Z6624,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3847,Z7039,(R u65 Z29 65)⟩,⟨(R (R Z1038 u88 88) u116 116),Z5164,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u44 Z1832 44),Z5571,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2774,(R Z6054 u88 88),Z2774,Z2774⟩⟩,⟨⟨(R Z269 u8 8),(R Z4258 u20 20),Z7312,(R Z269 u8 8)⟩,⟨(R u93 Z1286 93),Z5267,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),(R Z5659 u56 56),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2997,Z6220,Z2997,Z2997⟩⟩,⟨⟨Z510,Z4470,(R Z7706 u116 116),Z510⟩,⟨(R u12 Z1425 12),(R (R (R Z5374 u20 20) u100 100) u103 103),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2326 109),(R Z5743 u56 56),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 (R (R Z3290 u56 56) u60 60) 64),(R Z6474 u88 88),(R u64 (R (R Z3290 u56 56) u60 60) 64),(R u64 (R (R Z3290 u56 56) u60 60) 64)⟩⟩,⟨⟨(R u80 Z760 80),(R Z5063 u100 100),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u29 Z1569 29),Z5479,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2515 113),(R Z5839 u56 56),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3564,Z6696,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R Z7089 u116 116),(R u65 Z63 65)⟩,⟨Z1107,Z5185,Z1107,Z1107⟩,⟨Z1940,(R Z5594 u56 56),Z1940,Z1940⟩,⟨Z2815,Z6102,Z2815,Z2815⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4298 u20 20) u56 56),(R Z7371 u116 116),(R Z323 u8 8)⟩,⟨Z1330,(R Z5291 u103 103),Z1330,Z1330⟩,⟨(R Z2186 u108 108),(R Z5680 u103 103),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3035 124),Z6274,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z557,Z4546,(R Z7804 u116 116),Z557⟩,⟨(R u93 Z1485 93),(R (R Z5399 u20 20) u56 56),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2359 109),(R (R Z5767 u100 100) u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3359,Z6516,Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5090,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u80 Z1638 80),Z5501,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2554 113),(R Z5865 u56 56),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3615,(R Z6819 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4138,Z7177,(R u1 Z100 1)⟩,⟨Z1149,Z5209,Z1149,Z1149⟩,⟨Z1974,(R Z5615 u100 100),Z1974,Z1974⟩,⟨(R (R (R Z2891 u88 88) u116 116) u128 128),Z6140,(R (R (R Z2891 u88 88) u116 116) u128 128),(R (R (R Z2891 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4350,Z7534,(R u80 (R u72 Z390 72) 80)⟩,⟨Z1357,(R Z5313 u20 20),Z1357,Z1357⟩,⟨(R Z2238 u108 108),Z5701,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6382,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R Z4582 u100 100),(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R u29 Z1501 29),Z5432,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2396 45),(R Z5791 u103 103),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3460,Z6570,Z3460,Z3460⟩⟩,⟨⟨Z928,Z5113,Z928,Z928⟩,⟨Z1756,Z5525,Z1756,Z1756⟩,⟨(R u113 Z2613 113),Z5978,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3679,Z6852,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3795,(R Z6973 u88 88),(R u1 Z12 1)⟩,⟨Z981,(R Z5148 u100 100),Z981,Z981⟩,⟨(R u44 Z1820 44),(R Z5551 u103 103),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2734,Z6022,Z2734,Z2734⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4210,Z7246,(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1198 u88 88),(R Z5248 u100 100),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R Z2055 u8 8) u56 56),Z5641,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z2978,Z6192,Z2978,Z2978⟩⟩,⟨⟨Z478,Z4422,(R (R Z7654 u88 88) u116 116),Z478⟩,⟨Z1404,(R Z5352 u20 20),Z1404,Z1404⟩,⟨(R u109 Z2314 109),(R (R Z5728 u56 56) u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3255,(R Z6450 u88 88),Z3255,Z3255⟩⟩,⟨⟨(R u80 Z712 80),Z4688,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1536 93),(R (R Z5465 u100 100) u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2497 49),(R Z5821 u103 103),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3531,(R Z6660 u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z35,Z3856,Z7045,Z35⟩,⟨(R u29 Z1044 29),(R (R Z5168 u56 56) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1836 44),Z5576,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2778,Z6062,Z2778,Z2778⟩⟩,⟨⟨(R u72 Z285 72),(R Z4265 u20 20),Z7328,(R u72 Z285 72)⟩,⟨(R u93 Z1299 93),(R (R Z5273 u56 56) u100 100),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2144,(R (R Z5664 u100 100) u103 103),Z2144,Z2144⟩,⟨(R Z3020 u60 60),Z6244,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u12 Z515 12),Z4486,Z7737,(R u12 Z515 12)⟩,⟨Z1444,(R (R (R Z5378 u20 20) u56 56) u100 100),Z1444,Z1444⟩,⟨(R u45 Z2331 45),(R Z5749 u56 56),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3320,(R Z6484 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z5069 u56 56),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1583 93),(R (R Z5484 u56 56) u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2521 113),Z5845,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3574,(R Z6742 u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3884,(R Z7107 u88 88),(R u65 Z67 65)⟩,⟨Z1114,Z5192,Z1114,Z1114⟩,⟨Z1948,Z5599,Z1948,Z1948⟩,⟨Z2822,Z6114,Z2822,Z2822⟩⟩,⟨⟨(R u72 Z331 72),Z4314,Z7492,(R u72 Z331 72)⟩,⟨Z1341,Z5296,Z1341,Z1341⟩,⟨(R u44 Z2197 44),(R Z5685 u103 103),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3043,Z6288,Z3043,Z3043⟩⟩,⟨⟨(R Z561 u76 76),(R Z4553 u100 100),(R Z7835 u116 116),(R Z561 u76 76)⟩,⟨(R u93 Z1489 93),(R Z5407 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2363 109),(R Z5772 u100 100),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3378,Z6536,Z3378,Z3378⟩⟩,⟨⟨Z900,Z5096,Z900,Z900⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5508,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2558 113),Z5879,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3633,(R Z6826 u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4152 u100 100),(R Z7182 u116 116),(R u1 Z104 1)⟩,⟨Z1155,(R Z5218 u56 56),Z1155,Z1155⟩,⟨Z1981,Z5620,Z1981,Z1981⟩,⟨(R u49 Z2901 49),Z6154,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z406,Z4370,Z7542,Z406⟩,⟨Z1368,(R Z5321 u20 20),Z1368,Z1368⟩,⟨(R u44 Z2243 44),(R (R Z5709 u100 100) u103 103),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6408,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4594,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1505 29),Z5438,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2411 109),(R Z5798 u56 56),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3465,Z6582,Z3465,Z3465⟩⟩,⟨⟨Z932,Z5121,Z932,Z932⟩,⟨(R Z1762 u100 100),Z5530,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2617 113),Z5986,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3688,Z6876,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3811,(R Z6995 u116 116),(R u65 Z21 65)⟩,⟨Z986,(R (R Z5153 u56 56) u100 100),Z986,Z986⟩,⟨Z1824,(R Z5555 u56 56),Z1824,Z1824⟩,⟨Z2763,Z6034,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z221 65),Z4218,Z7253,(R u65 Z221 65)⟩,⟨(R (R Z1222 u8 8) u20 20),Z5256,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u72 Z2072 72),Z5646,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R u124 Z2985 124),Z6200,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z502,Z4434,(R Z7662 u88 88),Z502⟩,⟨Z1409,(R (R Z5363 u20 20) u100 100),Z1409,Z1409⟩,⟨(R u109 Z2318 109),Z5733,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3261 u128 128),(R Z6456 u88 88),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z746 u16 16),Z4702,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z5469 u56 56) u100 100),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2507 113),(R Z5827 u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3543,(R Z6668 u116 116),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R Z7056 u88 88),(R u1 Z39 1)⟩,⟨(R u93 Z1082 93),Z5173,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1905 109),(R Z5582 u56 56),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2783,(R Z6078 u116 116),Z2783,Z2783⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4273 u20 20) u100 100),(R (R Z7337 u88 88) u116 116),(R u72 Z289 72)⟩,⟨Z1310,Z5280,Z1310,Z1310⟩,⟨Z2170,(R (R Z5668 u56 56) u100 100),Z2170,Z2170⟩,⟨(R u124 Z3026 124),Z6254,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z524,Z4506,(R Z7754 u116 116),Z524⟩,⟨(R u124 Z1452 124),(R (R Z5386 u20 20) u56 56),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2335 45),(R Z5756 u100 100),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3328,Z6496,Z3328,Z3328⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z5078 u20 20) u100 100),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u93 Z1593 93),(R Z5490 u56 56),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2525 49),Z5852,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3591,Z6754,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3892,Z7129,(R u65 Z71 65)⟩,⟨Z1120,(R (R Z5198 u20 20) u100 100),Z1120,Z1120⟩,⟨Z1960,(R Z5604 u56 56),Z1960,Z1960⟩,⟨(R Z2836 u103 103),(R Z6124 u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z343,Z4326,(R Z7504 u88 88),Z343⟩,⟨Z1348,Z5301,Z1348,Z1348⟩,⟨Z2229,(R Z5689 u56 56),Z2229,Z2229⟩,⟨(R (R u124 (R (R Z3099 u108 108) u116 116) 124) u128 128),Z6362,(R (R u124 (R (R Z3099 u108 108) u116 116) 124) u128 128),(R (R u124 (R (R Z3099 u108 108) u116 116) 124) u128 128)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4560 u100 100) u103 103),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1493 93),(R (R Z5413 u20 20) u56 56),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2382,(R Z5777 u100 100),Z2382,Z2382⟩,⟨Z3433,(R Z6548 u116 116),Z3433,Z3433⟩⟩,⟨⟨Z920,Z5101,Z920,Z920⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5515,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2578 49),Z5954,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3642,Z6839,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4166,Z7204,(R u65 Z118 65)⟩,⟨Z1165,Z5228,Z1165,Z1165⟩,⟨Z1987,(R Z5625 u103 103),Z1987,Z1987⟩,⟨(R u113 Z2927 113),Z6164,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4382 u100 100),(R Z7573 u88 88),(R u65 Z434 65)⟩,⟨Z1380,(R Z5331 u20 20),Z1380,Z1380⟩,⟨(R u44 (R u12 Z2251 12) 44),(R (R Z5713 u56 56) u100 100),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨(R u64 Z3171 64),Z6416,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4618,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1509 29),(R Z5444 u100 100),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2424 109),(R Z5803 u56 56),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3491,Z6596,Z3491,Z3491⟩⟩,⟨⟨(R Z957 u20 20),(R Z5128 u100 100),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1786,Z5536,Z1786,Z1786⟩,⟨(R (R Z2651 u20 20) u56 56),Z5994,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,⟨Z3733,(R Z6895 u116 116),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R Z7010 u116 116),(R u65 Z25 65)⟩,⟨Z1023,Z5159,Z1023,Z1023⟩,⟨Z1828,Z5566,Z1828,Z1828⟩,⟨Z2770,Z6040,Z2770,Z2770⟩⟩,⟨⟨Z247,(R Z4238 u56 56),Z7285,Z247⟩,⟨Z1254,Z5262,Z1254,Z1254⟩,⟨(R u109 Z2110 109),(R Z5653 u100 100),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2989,(R Z6212 u116 116),Z2989,Z2989⟩⟩,⟨⟨(R Z506 u76 76),Z4450,Z7688,(R Z506 u76 76)⟩,⟨Z1413,(R Z5368 u20 20),Z1413,Z1413⟩,⟨(R u109 Z2322 109),Z5738,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3274 64),(R Z6462 u88 88),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u80 Z755 80),Z4730,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1565 29),Z5474,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2511 113),(R (R Z5833 u56 56) u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3550,Z6682,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3876,Z7084,(R u1 Z43 1)⟩,⟨Z1096,(R Z5179 u56 56),Z1096,Z1096⟩,⟨Z1924,Z5589,Z1924,Z1924⟩,⟨Z2787,Z6088,Z2787,Z2787⟩⟩,⟨⟨Z300,(R (R Z4284 u20 20) u103 103),Z7354,Z300⟩,⟨Z1326,(R Z5286 u103 103),Z1326,Z1326⟩,⟨Z2182,Z5675,Z2182,Z2182⟩,⟨(R u124 Z3031 124),Z6262,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z551,Z4526,Z7772,Z551⟩,⟨(R u29 Z1473 29),(R (R (R Z5393 u20 20) u56 56) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2339 45),(R (R Z5761 u100 100) u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3351,Z6504,Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5084 u20 20) u56 56),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1606,(R Z5495 u56 56),Z1606,Z1606⟩,⟨(R u49 Z2530 49),(R Z5858 u56 56),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3596,(R Z6767 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4128 u20 20),(R Z7146 u116 116),(R u1 Z90 1)⟩,⟨(R Z1144 u88 88),(R Z5202 u20 20),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1969,(R Z5610 u100 100),Z1969,Z1969⟩,⟨Z2869,Z6132,Z2869,Z2869⟩⟩,⟨⟨(R u72 Z383 72),Z4336,Z7522,(R u72 Z383 72)⟩,⟨Z1353,Z5306,Z1353,Z1353⟩,⟨Z2233,Z5696,Z2233,Z2233⟩,⟨(R (R u124 (R (R Z3103 u108 108) u116 116) 124) u128 128),Z6368,(R (R u124 (R (R Z3103 u108 108) u116 116) 124) u128 128),(R (R u124 (R (R Z3103 u108 108) u116 116) 124) u128 128)⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R Z4568 u100 100),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u93 Z1497 93),(R Z5423 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2386 45),(R Z5782 u100 100),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3454,Z6558,Z3454,Z3454⟩⟩,⟨⟨Z924,Z5108,Z924,Z924⟩,⟨Z1735,Z5520,Z1735,Z1735⟩,⟨(R u49 Z2589 49),Z5963,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3651,Z6844,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4186,Z7216,(R u65 Z128 65)⟩,⟨Z1172,Z5234,Z1172,Z1172⟩,⟨Z1998,(R Z5630 u103 103),Z1998,Z1998⟩,⟨Z2942,Z6178,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z447 65),(R Z4392 u103 103),(R Z7599 u116 116),(R u65 Z447 65)⟩,⟨Z1384,(R (R Z5336 u20 20) u56 56),Z1384,Z1384⟩,⟨(R u44 (R u12 Z2260 12) 44),Z5719,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨(R Z3206 u128 128),(R Z6428 u116 116),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z689,Z4654,Z689,Z689⟩,⟨(R u93 Z1528 93),(R Z5454 u100 100),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u80 Z2470 80),Z5809,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3498,Z6614,Z3498,Z3498⟩⟩,⟨⟨Z967,Z5137,Z967,Z967⟩,⟨Z1791,Z5541,Z1791,Z1791⟩,⟨(R u49 Z2682 49),(R Z6006 u116 116),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3741,Z6909,Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3774,Z6948,(R u1 Z4 1)⟩,⟨Z972,(R Z5144 u56 56),Z972,Z972⟩,⟨(R Z1815 u100 100),(R (R Z5547 u56 56) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2719 113),Z6016,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z4198,(R Z7234 u88 88),(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1195 u88 88),(R Z5243 u56 56),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2031,Z5637,Z2031,Z2031⟩,⟨(R u124 Z2973 124),(R Z6188 u88 88),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u12 Z471 12),Z4414,(R (R Z7646 u88 88) u116 116),(R u12 Z471 12)⟩,⟨Z1400,(R Z5346 u20 20),Z1400,Z1400⟩,⟨(R u45 Z2309 45),(R Z5725 u103 103),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u64 Z3216 64),Z6440,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4678 u56 56),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1533 93),Z5462,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2492 49),(R Z5817 u103 103),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3506,(R Z6654 u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3848,(R Z7041 u88 88),(R u65 Z31 65)⟩,⟨(R (R Z1040 u88 88) u116 116),(R Z5165 u103 103),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u44 Z1833 44),Z5572,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2775,(R Z6056 u88 88),Z2775,Z2775⟩⟩,⟨⟨(R Z270 u8 8),(R Z4260 u20 20),(R Z7314 u116 116),(R Z270 u8 8)⟩,⟨(R u93 Z1287 93),(R Z5270 u100 100),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2128 109),Z5661,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2999,Z6228,Z2999,Z2999⟩⟩,⟨⟨(R Z511 u76 76),(R Z4474 u100 100),Z7725,(R Z511 u76 76)⟩,⟨Z1440,(R (R Z5375 u20 20) u100 100),Z1440,Z1440⟩,⟨(R u109 Z2328 109),Z5745,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3317,(R Z6478 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z776,Z5066,Z776,Z776⟩,⟨(R u93 Z1580 93),Z5480,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2516 113),Z5841,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3566,Z6722,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,Z7090,(R u65 Z64 65)⟩,⟨Z1108,Z5186,Z1108,Z1108⟩,⟨Z1943,Z5596,Z1943,Z1943⟩,⟨Z2817,Z6103,Z2817,Z2817⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z4300 u20 20) u56 56),Z7390,(R Z325 u8 8)⟩,⟨Z1331,Z5292,Z1331,Z1331⟩,⟨Z2187,(R Z5681 u103 103),Z2187,Z2187⟩,⟨Z3037,Z6278,Z3037,Z3037⟩⟩,⟨⟨Z558,Z4548,(R Z7805 u116 116),Z558⟩,⟨(R u93 Z1486 93),(R Z5403 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2360 109),(R Z5768 u100 100),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3372,Z6520,Z3372,Z3372⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5091,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u80 Z1644 80),Z5502,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2555 113),Z5868,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3616,(R Z6820 u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4142,Z7178,(R u1 Z101 1)⟩,⟨Z1151,Z5215,Z1151,Z1151⟩,⟨Z1975,(R Z5616 u100 100),Z1975,Z1975⟩,⟨(R (R (R Z2892 u88 88) u116 116) u128 128),(R Z6146 u116 116),(R (R (R Z2892 u88 88) u116 116) u128 128),(R (R (R Z2892 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z4354 u56 56),Z7537,(R u80 (R u72 Z394 72) 80)⟩,⟨Z1358,(R (R Z5317 u20 20) u100 100),Z1358,Z1358⟩,⟨(R Z2239 u108 108),(R Z5703 u56 56),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6386,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R Z4584 u100 100),(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u29 Z1502 29),(R Z5433 u100 100),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2397 45),(R (R Z5792 u56 56) u103 103),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3462,Z6572,Z3462,Z3462⟩⟩,⟨⟨Z929,Z5114,Z929,Z929⟩,⟨(R Z1759 u100 100),Z5526,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2614 113),Z5980,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3680,(R Z6857 u116 116),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R Z6974 u88 88),(R u1 Z18 1)⟩,⟨Z983,(R Z5150 u100 100),Z983,Z983⟩,⟨Z1821,Z5552,Z1821,Z1821⟩,⟨Z2754,Z6024,Z2754,Z2754⟩⟩,⟨⟨Z194,(R Z4213 u100 100),Z7248,Z194⟩,⟨(R Z1199 u88 88),Z5251,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2056 u8 8) u56 56),Z5642,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z2979,Z6194,Z2979,Z2979⟩⟩,⟨⟨Z491,Z4426,(R Z7655 u88 88),Z491⟩,⟨Z1406,(R Z5357 u20 20),Z1406,Z1406⟩,⟨(R u109 Z2315 109),(R Z5730 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3258 u128 128),(R Z6451 u88 88),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z722,Z4690,Z722,Z722⟩,⟨Z1552,(R Z5466 u100 100),Z1552,Z1552⟩,⟨(R u49 Z2498 49),(R Z5823 u103 103),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3536,(R Z6662 u116 116),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3857,(R Z7047 u116 116),(R u1 Z36 1)⟩,⟨(R u93 Z1070 93),(R Z5170 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1837,(R Z5577 u56 56),Z1837,Z1837⟩,⟨Z2780,Z6066,Z2780,Z2780⟩⟩,⟨⟨(R u72 Z286 72),(R Z4266 u20 20),(R Z7332 u88 88),(R u72 Z286 72)⟩,⟨Z1304,(R Z5275 u100 100),Z1304,Z1304⟩,⟨(R u44 Z2150 44),(R Z5665 u100 100),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z3022 u60 60),(R Z6246 u88 88),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u12 Z518 12),Z4490,(R Z7742 u116 116),(R u12 Z518 12)⟩,⟨(R u124 Z1446 124),(R (R Z5380 u20 20) u100 100),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2332 45),Z5752,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3325,(R Z6486 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5071,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1590 93),(R Z5486 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2522,Z5846,Z2522,Z2522⟩,⟨Z3575,Z6748,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,(R Z7109 u88 88),(R u65 Z68 65)⟩,⟨Z1116,(R Z5193 u20 20),Z1116,Z1116⟩,⟨Z1949,Z5601,Z1949,Z1949⟩,⟨Z2828,Z6118,Z2828,Z2828⟩⟩,⟨⟨(R u72 Z332 72),Z4316,Z7493,(R u72 Z332 72)⟩,⟨Z1343,Z5297,Z1343,Z1343⟩,⟨(R u44 Z2198 44),(R Z5686 u103 103),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3044,Z6350,Z3044,Z3044⟩⟩,⟨⟨(R Z562 u76 76),(R Z4554 u100 100),Z7844,(R Z562 u76 76)⟩,⟨(R u93 Z1490 93),(R (R Z5408 u20 20) u56 56),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2364 109),(R Z5773 u100 100),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3382,Z6538,Z3382,Z3382⟩⟩,⟨⟨(R Z906 u20 20),Z5097,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5510,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2575,Z5899,Z2575,Z2575⟩,⟨Z3635,Z6829,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4154,Z7185,(R u65 Z115 65)⟩,⟨Z1158,Z5220,Z1158,Z1158⟩,⟨Z1983,(R Z5621 u56 56),Z1983,Z1983⟩,⟨(R u49 Z2902 49),Z6156,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4374,Z7543,(R u1 Z408 1)⟩,⟨Z1369,(R Z5322 u20 20),Z1369,Z1369⟩,⟨(R u44 (R u12 Z2246 12) 44),(R Z5710 u100 100),(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6410,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4602,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1506 29),(R Z5439 u56 56),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2412 109),Z5800,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3467,Z6586,Z3467,Z3467⟩⟩,⟨⟨Z933,Z5122,Z933,Z933⟩,⟨Z1763,Z5531,Z1763,Z1763⟩,⟨(R Z2626 u116 116),Z5988,(R Z2626 u116 116),(R Z2626 u116 116)⟩,⟨Z3689,Z6884,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3813,Z7001,(R u65 Z22 65)⟩,⟨Z988,(R Z5155 u100 100),Z988,Z988⟩,⟨Z1825,(R Z5560 u103 103),Z1825,Z1825⟩,⟨Z2764,Z6035,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z226 65),Z4226,Z7257,(R u65 Z226 65)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),Z5257,(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R u72 Z2076 72),(R Z5648 u56 56),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u124 Z2986 124),Z6202,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z503,(R Z4438 u103 103),(R (R Z7673 u88 88) u116 116),Z503⟩,⟨Z1410,(R (R Z5365 u20 20) u103 103),Z1410,Z1410⟩,⟨(R u109 Z2319 109),(R Z5734 u56 56),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3263,(R Z6457 u88 88),Z3263,Z3263⟩⟩,⟨⟨(R Z747 u16 16),Z4706,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1556 29),(R Z5471 u100 100),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2508 113),(R (R Z5828 u56 56) u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3545,Z6674,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3873,Z7064,(R u1 Z40 1)⟩,⟨(R u93 Z1083 93),(R Z5174 u56 56),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1906 109),(R Z5583 u56 56),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2784,(R Z6080 u116 116),Z2784,Z2784⟩⟩,⟨⟨Z290,(R (R Z4274 u20 20) u100 100),(R Z7339 u88 88),Z290⟩,⟨Z1316,(R Z5281 u56 56),Z1316,Z1316⟩,⟨Z2171,(R Z5670 u100 100),Z2171,Z2171⟩,⟨(R u124 Z3028 124),Z6256,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z525,Z4510,(R Z7755 u116 116),Z525⟩,⟨(R u124 Z1454 124),(R Z5388 u20 20),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2336 45),(R (R Z5757 u56 56) u100 100),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3335,Z6498,Z3335,Z3335⟩⟩,⟨⟨(R u80 Z819 80),(R Z5081 u20 20),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1594 93),Z5492,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2526 49),(R Z5853 u56 56),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3593,Z6756,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z87,(R Z3935 u100 100),(R Z7131 u116 116),Z87⟩,⟨Z1140,(R Z5199 u20 20),Z1140,Z1140⟩,⟨Z1962,Z5606,Z1962,Z1962⟩,⟨(R Z2837 u103 103),Z6126,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4330 u100 100),Z7513,(R Z352 u103 103)⟩,⟨Z1349,Z5302,Z1349,Z1349⟩,⟨Z2230,Z5692,Z2230,Z2230⟩,⟨(R (R u124 (R Z3100 u116 116) 124) u128 128),Z6365,(R (R u124 (R Z3100 u116 116) 124) u128 128),(R (R u124 (R Z3100 u116 116) 124) u128 128)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4562 u100 100),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1494 93),(R (R Z5414 u20 20) u56 56),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2383 45),(R Z5778 u100 100),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3434,Z6550,Z3434,Z3434⟩⟩,⟨⟨Z921,Z5104,Z921,Z921⟩,⟨Z1712,Z5516,Z1712,Z1712⟩,⟨(R u49 Z2579 49),Z5958,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3644,Z6840,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4170,Z7206,(R u65 Z125 65)⟩,⟨Z1167,Z5230,Z1167,Z1167⟩,⟨Z1990,(R Z5626 u103 103),Z1990,Z1990⟩,⟨(R u113 Z2928 113),Z6170,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4386,Z7589,(R u65 Z440 65)⟩,⟨Z1381,(R (R Z5332 u20 20) u103 103),Z1381,Z1381⟩,⟨(R u44 Z2253 44),(R Z5715 u100 100),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3183,Z6418,Z3183,Z3183⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4626 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1510 29),Z5449,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2433 u103 103),Z5805,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3493,(R Z6606 u116 116),Z3493,Z3493⟩⟩,⟨⟨(R Z958 u20 20),Z5132,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1787,Z5537,Z1787,Z1787⟩,⟨(R (R Z2652 u20 20) u60 60),Z5996,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3735,Z6903,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,Z7011,(R u65 Z26 65)⟩,⟨Z1029,Z5160,Z1029,Z1029⟩,⟨(R u44 Z1829 44),Z5567,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2771,Z6046,Z2771,Z2771⟩⟩,⟨⟨Z255,Z4246,Z7307,Z255⟩,⟨(R u29 Z1255 29),Z5263,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2115 109),Z5656,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2990,Z6214,Z2990,Z2990⟩⟩,⟨⟨(R Z507 u76 76),(R Z4454 u56 56),Z7689,(R Z507 u76 76)⟩,⟨Z1414,(R (R Z5369 u20 20) u56 56),Z1414,Z1414⟩,⟨(R u109 Z2323 109),(R Z5739 u56 56),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3280 64),(R Z6464 u88 88),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u80 Z756 80),Z4732,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1566 29),Z5475,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2512 113),(R (R Z5834 u56 56) u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3551,Z6684,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3877,Z7085,(R u1 Z44 1)⟩,⟨Z1098,Z5181,Z1098,Z1098⟩,⟨Z1931,Z5591,Z1931,Z1931⟩,⟨Z2807,Z6090,Z2807,Z2807⟩⟩,⟨⟨Z320,(R Z4286 u20 20),Z7362,Z320⟩,⟨Z1327,(R Z5287 u103 103),Z1327,Z1327⟩,⟨(R Z2183 u108 108),(R Z5676 u56 56),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3032 124),Z6264,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z554,Z4530,(R Z7782 u116 116),Z554⟩,⟨(R u29 Z1477 29),(R (R Z5395 u20 20) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2356 109),(R (R Z5762 u100 100) u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3352,(R Z6510 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5086 u20 20),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u64 Z1621 64),Z5497,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u49 Z2531 49),(R Z5859 u56 56),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3601,Z6768,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4130,Z7165,(R u1 Z91 1)⟩,⟨(R Z1145 u88 88),(R Z5203 u20 20),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1971,(R Z5611 u100 100),Z1971,Z1971⟩,⟨(R (R (R Z2888 u88 88) u116 116) u128 128),Z6134,(R (R (R Z2888 u88 88) u116 116) u128 128),(R (R (R Z2888 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4338 u103 103),Z7523,(R u80 (R u72 Z384 72) 80)⟩,⟨Z1354,(R Z5308 u56 56),Z1354,Z1354⟩,⟨Z2235,Z5697,Z2235,Z2235⟩,⟨(R (R u124 (R (R Z3104 u108 108) u116 116) 124) u128 128),Z6370,(R (R u124 (R (R Z3104 u108 108) u116 116) 124) u128 128),(R (R u124 (R (R Z3104 u108 108) u116 116) 124) u128 128)⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),(R Z4570 u100 100),(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨(R u93 Z1498 93),Z5426,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2393 45),(R (R Z5784 u56 56) u100 100),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3455,Z6560,Z3455,Z3455⟩⟩,⟨⟨Z925,Z5109,Z925,Z925⟩,⟨Z1736,Z5521,Z1736,Z1736⟩,⟨(R u49 Z2590 49),Z5966,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3671,Z6848,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4190 u20 20),(R Z7227 u88 88),(R u65 Z129 65)⟩,⟨Z1174,Z5236,Z1174,Z1174⟩,⟨Z1999,(R Z5631 u103 103),Z1999,Z1999⟩,⟨Z2946,Z6182,Z2946,Z2946⟩⟩,⟨⟨Z455,Z4394,(R Z7606 u116 116),Z455⟩,⟨Z1385,(R Z5338 u20 20),Z1385,Z1385⟩,⟨(R u45 Z2297 45),Z5720,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3207 u128 128),Z6430,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4658 u56 56),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1529 93),Z5457,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u80 Z2476 80),Z5810,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3500,Z6616,Z3500,Z3500⟩⟩,⟨⟨Z968,(R Z5138 u100 100),Z968,Z968⟩,⟨Z1811,(R (R Z5543 u100 100) u103 103),Z1811,Z1811⟩,⟨Z2705,(R Z6008 u116 116),Z2705,Z2705⟩,⟨Z3756,(R Z6911 u116 116),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3793,Z6950,(R u1 Z5 1)⟩,⟨Z979,Z5146,Z979,Z979⟩,⟨(R Z1817 u103 103),(R Z5549 u100 100),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2720 113),Z6018,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z173 72),Z4202,Z7244,(R u72 Z173 72)⟩,⟨(R Z1196 u88 88),Z5245,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2032,Z5638,Z2032,Z2032⟩,⟨(R u124 Z2975 124),Z6190,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u12 Z472 12),Z4416,(R Z7647 u88 88),(R u12 Z472 12)⟩,⟨Z1401,(R Z5347 u20 20),Z1401,Z1401⟩,⟨(R u45 Z2312 45),(R Z5726 u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3237,Z6442,Z3237,Z3237⟩⟩,⟨⟨(R u80 Z709 80),(R Z4680 u56 56),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1534 93),Z5463,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2495 49),(R Z5818 u103 103),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3527,(R Z6656 u116 116),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,Z7042,(R u65 Z32 65)⟩,⟨(R (R Z1041 u88 88) u116 116),(R Z5166 u103 103),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨Z1834,(R Z5573 u56 56),Z1834,Z1834⟩,⟨Z2776,Z6058,Z2776,Z2776⟩⟩,⟨⟨(R u72 Z276 72),(R Z4262 u20 20),Z7315,(R u72 Z276 72)⟩,⟨(R u93 Z1292 93),(R Z5271 u100 100),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2133,Z5662,Z2133,Z2133⟩,⟨Z3015,Z6238,Z3015,Z3015⟩⟩,⟨⟨Z512,Z4478,Z7733,Z512⟩,⟨Z1441,(R (R Z5376 u20 20) u100 100),Z1441,Z1441⟩,⟨Z2329,Z5746,Z2329,Z2329⟩,⟨Z3318,(R Z6480 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5067,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u93 Z1581 93),(R Z5482 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2517 113),Z5842,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3569,(R Z6725 u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,Z7092,(R u65 Z65 65)⟩,⟨Z1109,(R Z5188 u56 56),Z1109,Z1109⟩,⟨Z1945,Z5597,Z1945,Z1945⟩,⟨Z2818,Z6106,Z2818,Z2818⟩⟩,⟨⟨(R u72 Z328 72),(R Z4306 u20 20),(R Z7489 u88 88),(R u72 Z328 72)⟩,⟨Z1333,Z5293,Z1333,Z1333⟩,⟨(R Z2188 u108 108),(R Z5682 u103 103),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3038,Z6280,Z3038,Z3038⟩⟩,⟨⟨(R Z559 u76 76),Z4550,(R Z7806 u116 116),(R Z559 u76 76)⟩,⟨(R u93 Z1487 93),(R (R Z5404 u20 20) u56 56),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2361 109),(R Z5769 u100 100),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3373,Z6528,Z3373,Z3373⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5093,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5504 u56 56),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2556 113),(R Z5871 u56 56),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3620,(R (R Z6823 u88 88) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4146,Z7179,(R u1 Z102 1)⟩,⟨Z1153,Z5216,Z1153,Z1153⟩,⟨Z1976,Z5618,Z1976,Z1976⟩,⟨Z2893,(R Z6148 u116 116),Z2893,Z2893⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4362,(R Z7540 u116 116),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1359,(R Z5318 u20 20),Z1359,Z1359⟩,⟨(R Z2240 u108 108),(R Z5704 u56 56),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6402 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4586 u100 100),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1503 29),Z5434,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2398 45),Z5796,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3463,(R Z6578 u116 116),Z3463,Z3463⟩⟩,⟨⟨Z930,Z5116,Z930,Z930⟩,⟨(R Z1760 u100 100),Z5527,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2615 113),(R Z5982 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3682,(R Z6869 u116 116),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3800,Z6987,(R u65 Z19 65)⟩,⟨Z984,(R Z5151 u100 100),Z984,Z984⟩,⟨Z1822,Z5553,Z1822,Z1822⟩,⟨(R Z2757 u56 56),Z6030,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4214 u100 100),Z7249,(R u1 Z195 1)⟩,⟨Z1200,Z5253,Z1200,Z1200⟩,⟨Z2070,(R Z5643 u56 56),Z2070,Z2070⟩,⟨(R u124 Z2983 124),Z6196,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z492,(R Z4430 u100 100),(R Z7658 u88 88),Z492⟩,⟨Z1407,(R Z5358 u20 20),Z1407,Z1407⟩,⟨(R u109 Z2316 109),(R Z5731 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3259 u128 128),(R Z6452 u88 88),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z724,(R Z4694 u56 56),Z724,Z724⟩,⟨Z1553,(R Z5467 u100 100),Z1553,Z1553⟩,⟨(R u49 Z2505 49),(R (R Z5824 u56 56) u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3540,(R Z6664 u116 116),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,Z7054,(R u1 Z37 1)⟩,⟨(R u93 Z1076 93),(R Z5171 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1838 44),Z5579,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2781,Z6068,Z2781,Z2781⟩⟩,⟨⟨(R u72 Z287 72),(R Z4268 u20 20),(R Z7334 u88 88),(R u72 Z287 72)⟩,⟨Z1307,(R Z5276 u100 100),Z1307,Z1307⟩,⟨(R u44 Z2151 44),(R Z5666 u100 100),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3023 u60 60),(R Z6248 u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u12 Z519 12),Z4494,Z7743,(R u12 Z519 12)⟩,⟨(R u124 Z1448 124),(R (R Z5381 u20 20) u100 100),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 Z2333 45),(R (R Z5753 u100 100) u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3326,(R Z6488 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u80 Z813 80),Z5072,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1591 93),(R Z5487 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2523 49),(R Z5848 u56 56),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3578,(R Z6752 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3887,(R Z7113 u88 88),(R u65 Z69 65)⟩,⟨Z1117,(R Z5194 u20 20),Z1117,Z1117⟩,⟨Z1956,Z5602,Z1956,Z1956⟩,⟨Z2831,Z6120,Z2831,Z2831⟩⟩,⟨⟨(R u72 Z334 72),Z4318,(R Z7495 u116 116),(R u72 Z334 72)⟩,⟨Z1345,Z5298,Z1345,Z1345⟩,⟨(R u44 Z2199 44),Z5687,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3051,(R Z6354 u88 88),Z3051,Z3051⟩⟩,⟨⟨(R Z563 u76 76),(R Z4556 u100 100),Z7846,(R Z563 u76 76)⟩,⟨(R u93 Z1491 93),(R Z5410 u20 20),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2365 109),(R Z5774 u100 100),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3384,Z6540,Z3384,Z3384⟩⟩,⟨⟨(R Z907 u20 20),(R Z5098 u56 56),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5511 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2576 49),Z5915,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3639,Z6830,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4158 u103 103),Z7202,(R u65 Z116 65)⟩,⟨Z1160,Z5221,Z1160,Z1160⟩,⟨Z1984,Z5623,Z1984,Z1984⟩,⟨(R u49 Z2908 49),Z6158,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4378,Z7544,(R u1 Z414 1)⟩,⟨Z1374,(R (R Z5323 u20 20) u56 56),Z1374,Z1374⟩,⟨(R u44 Z2247 44),(R Z5711 u100 100),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3158,Z6412,Z3158,Z3158⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4604,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1507 29),Z5441,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2420 109),Z5801,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3488,Z6588,Z3488,Z3488⟩⟩,⟨⟨Z934,(R Z5123 u56 56),Z934,Z934⟩,⟨Z1765,(R Z5532 u100 100),Z1765,Z1765⟩,⟨(R (R Z2649 u56 56) u60 60),Z5990,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3690,Z6887,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3816,(R Z7003 u116 116),(R u65 Z23 65)⟩,⟨Z1017,(R Z5156 u100 100),Z1017,Z1017⟩,⟨(R u44 Z1826 44),(R Z5561 u103 103),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2768,Z6036,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z227 65),Z4230,(R Z7259 u116 116),(R u65 Z227 65)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R Z5258 u100 100),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z2083,(R Z5649 u56 56),Z2083,Z2083⟩,⟨(R u124 Z2987 124),Z6204,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z504,Z4442,(R (R Z7676 u88 88) u116 116),Z504⟩,⟨Z1411,(R Z5366 u20 20),Z1411,Z1411⟩,⟨(R u109 Z2320 109),Z5736,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 Z3267 64),(R Z6458 u88 88),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4714 u56 56),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1557 29),(R Z5472 u100 100),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2509 113),(R Z5830 u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3546,Z6676,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3874,Z7082,(R u1 Z41 1)⟩,⟨Z1091,Z5177,Z1091,Z1091⟩,⟨(R u109 Z1917 109),Z5586,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2785,Z6082,Z2785,Z2785⟩⟩,⟨⟨Z292,(R (R Z4276 u20 20) u100 100),Z7344,Z292⟩,⟨Z1321,Z5283,Z1321,Z1321⟩,⟨Z2179,(R Z5671 u100 100),Z2179,Z2179⟩,⟨(R u124 Z3029 124),Z6258,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z531,(R Z4514 u100 100),Z7761,Z531⟩,⟨(R u124 Z1457 124),(R (R Z5391 u20 20) u103 103),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2337 45),(R Z5759 u100 100),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3337,Z6500,Z3337,Z3337⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z5082 u20 20),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1595 93),Z5493,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2528 49),Z5855,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3594,(R Z6758 u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z88,Z4122,Z7137,Z88⟩,⟨(R Z1142 u88 88),(R (R Z5200 u20 20) u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1963,Z5607,Z1963,Z1963⟩,⟨(R Z2838 u103 103),Z6128,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4332 u100 100),Z7514,(R u72 Z380 72)⟩,⟨Z1350,(R Z5303 u56 56),Z1350,Z1350⟩,⟨Z2231,Z5693,Z2231,Z2231⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),Z6366,(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R Z4564 u100 100),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u93 Z1495 93),(R Z5417 u20 20),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2384 45),(R (R Z5779 u56 56) u100 100),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3451,Z6554,Z3451,Z3451⟩⟩,⟨⟨Z922,(R Z5105 u100 100),Z922,Z922⟩,⟨Z1723,(R Z5517 u56 56),Z1723,Z1723⟩,⟨(R u49 Z2587 49),Z5960,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3645,(R Z6842 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4174 u56 56),Z7207,(R u65 Z126 65)⟩,⟨Z1169,(R Z5231 u56 56),Z1169,Z1169⟩,⟨Z1995,(R Z5627 u103 103),Z1995,Z1995⟩,⟨(R u113 Z2933 113),Z6171,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4388,(R Z7591 u116 116),(R u65 Z441 65)⟩,⟨Z1382,(R Z5334 u20 20),Z1382,Z1382⟩,⟨(R u44 (R u12 Z2255 12) 44),(R Z5716 u100 100),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z3202,Z6420,Z3202,Z3202⟩⟩,⟨⟨Z671,Z4650,Z671,Z671⟩,⟨Z1526,(R Z5450 u56 56),Z1526,Z1526⟩,⟨Z2435,Z5806,Z2435,Z2435⟩,⟨Z3495,(R Z6608 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R Z959 u20 20),Z5133,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1788,(R Z5538 u56 56),Z1788,Z1788⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z5998,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,⟨Z3738,(R Z6905 u88 88),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3842,Z7029,(R u65 Z27 65)⟩,⟨(R Z1036 u88 88),(R Z5161 u56 56),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1830,(R Z5568 u56 56),Z1830,Z1830⟩,⟨Z2772,Z6050,Z2772,Z2772⟩⟩,⟨⟨Z267,Z4250,(R Z7308 u88 88),Z267⟩,⟨Z1278,(R Z5264 u56 56),Z1278,Z1278⟩,⟨(R u109 Z2116 109),Z5657,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2991,Z6215,Z2991,Z2991⟩⟩,⟨⟨(R Z508 u76 76),Z4462,(R Z7691 u116 116),(R Z508 u76 76)⟩,⟨(R u12 Z1416 12),(R Z5371 u20 20),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2324 109),Z5741,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 (R (R Z3285 u56 56) u60 60) 64),(R (R Z6470 u88 88) u116 116),(R u64 (R (R Z3285 u56 56) u60 60) 64),(R u64 (R (R Z3285 u56 56) u60 60) 64)⟩⟩,⟨⟨(R u80 Z757 80),(R Z5057 u20 20),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1567 29),Z5476,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2513 113),(R Z5837 u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3553,Z6692,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3878,Z7086,(R u1 Z45 1)⟩,⟨Z1099,Z5182,Z1099,Z1099⟩,⟨Z1936,Z5592,Z1936,Z1936⟩,⟨(R Z2809 u56 56),Z6094,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4292 u20 20),(R Z7364 u116 116),(R Z321 u8 8)⟩,⟨Z1328,(R (R Z5288 u56 56) u103 103),Z1328,Z1328⟩,⟨(R Z2184 u108 108),Z5678,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3033 124),(R Z6270 u116 116),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z555,Z4534,(R Z7783 u116 116),Z555⟩,⟨(R u29 Z1483 29),(R Z5397 u20 20),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2357 109),(R (R Z5763 u100 100) u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3353,(R Z6512 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5088,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u64 Z1624 64),Z5498,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2532 49),Z5862,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3613,Z6797,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4134,Z7175,(R u1 Z92 1)⟩,⟨(R Z1147 u88 88),(R (R Z5204 u20 20) u56 56),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1972,(R Z5612 u100 100),Z1972,Z1972⟩,⟨(R (R Z2889 u88 88) u116 116),Z6136,(R (R Z2889 u88 88) u116 116),(R (R Z2889 u88 88) u116 116)⟩⟩,⟨⟨(R u72 Z386 72),(R Z4340 u103 103),Z7531,(R u72 Z386 72)⟩,⟨Z1355,(R Z5309 u56 56),Z1355,Z1355⟩,⟨(R Z2236 u108 108),(R Z5698 u56 56),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6372,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4572 u100 100),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1499 93),(R Z5427 u56 56),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2394 45),(R (R Z5785 u56 56) u100 100),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3456,Z6562,Z3456,Z3456⟩⟩,⟨⟨Z926,Z5110,Z926,Z926⟩,⟨Z1737,(R Z5522 u100 100),Z1737,Z1737⟩,⟨(R u49 Z2591 49),Z5968,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3672,(R Z6850 u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4192 u20 20),(R Z7230 u88 88),(R u65 Z130 65)⟩,⟨Z1187,(R Z5237 u100 100),Z1187,Z1187⟩,⟨Z2001,Z5632,Z2001,Z2001⟩,⟨Z2965,Z6184,Z2965,Z2965⟩⟩,⟨⟨Z459,Z4398,Z7625,Z459⟩,⟨Z1394,(R Z5339 u20 20),Z1394,Z1394⟩,⟨(R u45 Z2299 45),(R Z5721 u56 56),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3208 u128 128),Z6434,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z694 u16 16),Z4666,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1530 93),Z5458,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z5812 u56 56),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3501,Z6618,Z3501,Z3501⟩⟩,⟨⟨Z969,Z5141,Z969,Z969⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5544 u100 100),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2708 113),Z6010,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3763,Z6927,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3794,Z6951,(R u1 Z11 1)⟩,⟨Z980,Z5147,Z980,Z980⟩,⟨Z1819,(R Z5550 u100 100),Z1819,Z1819⟩,⟨Z2731,Z6020,Z2731,Z2731⟩⟩,⟨⟨(R u72 Z179 72),Z4206,Z7245,(R u72 Z179 72)⟩,⟨(R Z1197 u88 88),Z5246,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z5639 u56 56),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u124 Z2976 124),Z6191,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u12 Z475 12),Z4418,(R Z7652 u88 88),(R u12 Z475 12)⟩,⟨Z1402,(R (R Z5348 u20 20) u56 56),Z1402,Z1402⟩,⟨(R u109 Z2313 109),(R Z5727 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3254,Z6444,Z3254,Z3254⟩⟩,⟨⟨(R u80 Z711 80),Z4686,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1535 93),(R Z5464 u100 100),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2496 49),(R (R Z5819 u56 56) u103 103),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3528,(R Z6658 u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3855,Z7043,(R u65 Z34 65)⟩,⟨Z1042,(R Z5167 u103 103),Z1042,Z1042⟩,⟨(R u44 Z1835 44),Z5575,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2777,Z6060,Z2777,Z2777⟩⟩,⟨⟨(R u72 Z277 72),(R Z4264 u20 20),(R Z7320 u88 88),(R u72 Z277 72)⟩,⟨(R u93 Z1293 93),(R Z5272 u100 100),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2136,(R Z5663 u100 100),Z2136,Z2136⟩,⟨Z3018,Z6242,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z513 12),(R Z4482 u103 103),(R Z7735 u116 116),(R u12 Z513 12)⟩,⟨(R u124 Z1443 124),(R (R Z5377 u20 20) u100 100),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2330 45),(R Z5748 u56 56),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3319,(R Z6482 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u80 Z807 80),Z5068,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1582 93),(R Z5483 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2519 113),(R Z5843 u56 56),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3572,Z6739,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3883,Z7093,(R u65 Z66 65)⟩,⟨Z1111,(R Z5189 u56 56),Z1111,Z1111⟩,⟨Z1946,(R Z5598 u100 100),Z1946,Z1946⟩,⟨Z2820,Z6108,Z2820,Z2820⟩⟩,⟨⟨(R u72 Z329 72),(R Z4310 u20 20),Z7491,(R u72 Z329 72)⟩,⟨Z1336,(R Z5294 u56 56),Z1336,Z1336⟩,⟨Z2189,(R (R Z5683 u56 56) u103 103),Z2189,Z2189⟩,⟨Z3042,Z6282,Z3042,Z3042⟩⟩,⟨⟨(R Z560 u76 76),Z4552,Z7810,(R Z560 u76 76)⟩,⟨(R u93 Z1488 93),(R Z5406 u20 20),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2362 109),(R (R Z5770 u56 56) u100 100),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3375,Z6534,Z3375,Z3375⟩⟩,⟨⟨Z883,Z5095,Z883,Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5505 u56 56),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2557 113),Z5875,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3632,(R Z6824 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4150 u100 100),Z7180,(R u1 Z103 1)⟩,⟨Z1154,Z5217,Z1154,Z1154⟩,⟨Z1978,Z5619,Z1978,Z1978⟩,⟨(R u49 Z2895 49),Z6150,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4366,Z7541,(R (R u72 Z402 72) u88 88)⟩,⟨Z1360,(R (R Z5319 u20 20) u103 103),Z1360,Z1360⟩,⟨Z2241,Z5707,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6404 u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z618,(R Z4588 u100 100),Z618,Z618⟩,⟨(R u29 Z1504 29),Z5436,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2409 109),Z5797,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3464,(R Z6580 u116 116),Z3464,Z3464⟩⟩,⟨⟨Z931,(R Z5117 u100 100),Z931,Z931⟩,⟨(R Z1761 u100 100),(R Z5528 u56 56),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2616 113),(R Z5984 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3684,(R Z6870 u116 116),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3809,Z6993,(R u65 Z20 65)⟩,⟨Z985,(R Z5152 u100 100),Z985,Z985⟩,⟨(R u44 Z1823 44),Z5554,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2762,Z6032,Z2762,Z2762⟩⟩,⟨⟨(R u1 Z206 1),(R Z4216 u100 100),(R Z7251 u116 116),(R u1 Z206 1)⟩,⟨Z1203,(R Z5254 u56 56),Z1203,Z1203⟩,⟨(R u72 Z2071 72),Z5645,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u124 Z2984 124),Z6198,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z495,(R Z4432 u100 100),(R (R Z7661 u88 88) u116 116),Z495⟩,⟨Z1408,(R (R Z5359 u20 20) u56 56),Z1408,Z1408⟩,⟨(R u109 Z2317 109),Z5732,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3260 u128 128),(R Z6454 u88 88),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4696 u56 56),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1554 29),(R Z5468 u100 100),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2506 113),(R Z5826 u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3542,(R Z6666 u116 116),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,Z7055,(R u1 Z38 1)⟩,⟨(R u93 Z1077 93),Z5172,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z1873 45),Z5580,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2782,Z6070,Z2782,Z2782⟩⟩,⟨⟨(R u72 Z288 72),(R Z4270 u20 20),(R Z7335 u88 88),(R u72 Z288 72)⟩,⟨Z1309,Z5279,Z1309,Z1309⟩,⟨Z2156,(R Z5667 u100 100),Z2156,Z2156⟩,⟨(R Z3024 u60 60),Z6252,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4498 u56 56),Z7744,(R u12 Z522 12)⟩,⟨Z1450,(R Z5385 u20 20),Z1450,Z1450⟩,⟨(R u45 Z2334 45),(R Z5754 u100 100),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3327,Z6494,Z3327,Z3327⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z5075 u20 20),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u93 Z1592 93),Z5489,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2524 49),(R Z5849 u56 56),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3589,Z6753,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3888,Z7128,(R u65 Z70 65)⟩,⟨Z1119,(R Z5197 u20 20),Z1119,Z1119⟩,⟨Z1957,Z5603,Z1957,Z1957⟩,⟨(R Z2834 u103 103),(R Z6122 u88 88),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z340,Z4322,(R Z7503 u88 88),Z340⟩,⟨Z1347,(R Z5299 u56 56),Z1347,Z1347⟩,⟨Z2209,Z5688,Z2209,Z2209⟩,⟨(R u124 Z3082 124),Z6358,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z564,(R (R Z4558 u100 100) u103 103),Z564,Z564⟩,⟨(R u93 Z1492 93),(R Z5411 u20 20),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2381,(R (R Z5775 u56 56) u100 100),Z2381,Z2381⟩,⟨Z3385,(R Z6546 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z908,Z5100,Z908,Z908⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5514,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2577 49),Z5935,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3641,(R Z6833 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4162,(R Z7203 u88 88),(R u65 Z117 65)⟩,⟨Z1161,(R Z5225 u100 100),Z1161,Z1161⟩,⟨Z1986,Z5624,Z1986,Z1986⟩,⟨(R u113 Z2921 113),Z6162,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4381 u100 100),Z7559,(R u1 Z415 1)⟩,⟨Z1375,(R (R Z5330 u20 20) u100 100),Z1375,Z1375⟩,⟨(R u44 (R u12 Z2249 12) 44),(R Z5712 u100 100),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R u64 Z3169 64),Z6414,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4614,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1508 29),Z5442,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2421 109),Z5802,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3489,Z6594,Z3489,Z3489⟩⟩,⟨⟨Z936,Z5126,Z936,Z936⟩,⟨Z1770,Z5535,Z1770,Z1770⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z5992,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,⟨Z3691,Z6891,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3818,Z7004,(R u65 Z24 65)⟩,⟨Z1018,Z5158,Z1018,Z1018⟩,⟨(R u44 Z1827 44),(R (R Z5562 u56 56) u103 103),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2769,Z6038,Z2769,Z2769⟩⟩,⟨⟨Z244,Z4234,(R Z7266 u116 116),Z244⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),Z5261,(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨(R u45 Z2084 45),Z5652,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2988 124),(R Z6210 u116 116),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z505,Z4446,(R Z7680 u88 88),Z505⟩,⟨Z1412,(R Z5367 u20 20),Z1412,Z1412⟩,⟨(R u109 Z2321 109),Z5737,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 Z3268 64),(R Z6460 u88 88),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z750,(R Z4718 u56 56),Z750,Z750⟩,⟨(R u29 Z1564 29),(R Z5473 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2510 113),(R Z5831 u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3547,Z6678,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R Z7083 u88 88),(R u1 Z42 1)⟩,⟨Z1095,Z5178,Z1095,Z1095⟩,⟨(R Z1920 u103 103),Z5587,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2786,Z6086,Z2786,Z2786⟩⟩,⟨⟨Z298,(R (R Z4282 u20 20) u103 103),Z7351,Z298⟩,⟨Z1322,Z5284,Z1322,Z1322⟩,⟨Z2180,Z5674,Z2180,Z2180⟩,⟨(R u124 Z3030 124),Z6260,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z550,(R Z4516 u100 100),(R Z7770 u116 116),Z550⟩,⟨(R Z1460 u76 76),(R (R Z5392 u20 20) u103 103),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2338 45),(R Z5760 u100 100),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3339,Z6502,Z3339,Z3339⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z5083 u20 20),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1604,Z5494,Z1604,Z1604⟩,⟨(R u49 Z2529 49),Z5856,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3595,Z6761,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4126 u20 20),(R Z7139 u116 116),(R u1 Z89 1)⟩,⟨(R Z1143 u88 88),(R Z5201 u20 20),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1966,(R Z5608 u100 100),Z1966,Z1966⟩,⟨(R Z2839 u103 103),Z6130,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4334,(R Z7516 u116 116),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1351,Z5305,Z1351,Z1351⟩,⟨Z2232,(R Z5694 u56 56),Z2232,Z2232⟩,⟨(R u124 (R (R Z3102 u108 108) u116 116) 124),Z6367,(R u124 (R (R Z3102 u108 108) u116 116) 124),(R u124 (R (R Z3102 u108 108) u116 116) 124)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4566 u100 100),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1496 93),Z5422,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2385 45),(R Z5781 u100 100),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3452,Z6556,Z3452,Z3452⟩⟩,⟨⟨Z923,(R Z5107 u103 103),Z923,Z923⟩,⟨Z1734,Z5519,Z1734,Z1734⟩,⟨(R u49 Z2588 49),Z5962,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3649,Z6843,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4182,(R Z7209 u116 116),(R u65 Z127 65)⟩,⟨Z1170,Z5233,Z1170,Z1170⟩,⟨Z1996,(R (R Z5628 u56 56) u103 103),Z1996,Z1996⟩,⟨(R u113 Z2934 113),Z6172,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4390 u103 103),Z7597,(R u65 Z446 65)⟩,⟨Z1383,(R Z5335 u20 20),Z1383,Z1383⟩,⟨(R u44 (R u12 Z2257 12) 44),Z5718,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨(R Z3205 u128 128),(R Z6426 u116 116),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z688,Z4652,Z688,Z688⟩,⟨(R u93 Z1527 93),Z5453,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u64 (R u44 Z2452 44) 64),(R Z5807 u56 56),(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,⟨Z3496,Z6610,Z3496,Z3496⟩⟩,⟨⟨(R Z960 u20 20),(R Z5134 u56 56),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1789,Z5540,Z1789,Z1789⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6000,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,⟨Z3739,Z6907,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3843,Z7037,(R u65 Z28 65)⟩,⟨(R (R Z1037 u88 88) u116 116),Z5163,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨Z1831,Z5570,Z1831,Z1831⟩,⟨Z2773,Z6052,Z2773,Z2773⟩⟩,⟨⟨(R Z268 u8 8),(R Z4254 u20 20),Z7311,(R Z268 u8 8)⟩,⟨(R u93 Z1281 93),Z5266,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),Z5658,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2992,Z6218,Z2992,Z2992⟩⟩,⟨⟨(R Z509 u76 76),Z4466,(R Z7699 u116 116),(R Z509 u76 76)⟩,⟨(R u12 Z1419 12),(R Z5372 u20 20),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2325 109),Z5742,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 (R (R Z3289 u56 56) u60 60) 64),(R (R Z6472 u88 88) u116 116),(R u64 (R (R Z3289 u56 56) u60 60) 64),(R u64 (R (R Z3289 u56 56) u60 60) 64)⟩⟩,⟨⟨(R u80 Z758 80),Z5058,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1568 29),(R Z5477 u56 56),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2514 113),Z5838,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3563,Z6694,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3879,Z7087,(R u65 Z62 65)⟩,⟨Z1101,(R Z5183 u56 56),Z1101,Z1101⟩,⟨Z1937,Z5593,Z1937,Z1937⟩,⟨(R Z2810 u56 56),Z6096,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z322 u8 8),(R Z4294 u20 20),Z7365,(R Z322 u8 8)⟩,⟨Z1329,(R Z5290 u103 103),Z1329,Z1329⟩,⟨(R Z2185 u108 108),Z5679,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3034 124),(R Z6272 u116 116),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z556,(R Z4538 u56 56),Z7789,Z556⟩,⟨(R u93 Z1484 93),(R Z5398 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2358 109),(R (R (R Z5764 u56 56) u100 100) u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3357,Z6514,Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5089,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1627 u16 16),(R Z5499 u56 56),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2553 113),(R Z5864 u56 56),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3614,Z6798,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4136,(R Z7176 u88 88),(R u1 Z99 1)⟩,⟨Z1148,(R Z5206 u20 20),Z1148,Z1148⟩,⟨Z1973,(R (R Z5613 u56 56) u100 100),Z1973,Z1973⟩,⟨(R (R Z2890 u88 88) u128 128),Z6138,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4342,(R Z7533 u116 116),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1356,Z5312,Z1356,Z1356⟩,⟨(R Z2237 u108 108),Z5700,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6378 u116 116),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R (R Z4576 u56 56) u100 100),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨Z1500,Z5429,Z1500,Z1500⟩,⟨(R u45 Z2395 45),(R Z5788 u100 100),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3458,Z6564,Z3458,Z3458⟩⟩,⟨⟨Z927,(R Z5111 u56 56),Z927,Z927⟩,⟨Z1755,(R Z5524 u103 103),Z1755,Z1755⟩,⟨(R u113 Z2612 113),Z5974,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3675,Z6851,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z139,Z4194,(R (R Z7232 u88 88) u116 116),Z139⟩,⟨Z1192,Z5240,Z1192,Z1192⟩,⟨Z2003,Z5633,Z2003,Z2003⟩,⟨(R Z2967 u60 60),(R Z6186 u88 88),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u12 Z460 12),Z4402,(R Z7643 u88 88),(R u12 Z460 12)⟩,⟨Z1395,(R (R Z5342 u20 20) u100 100),Z1395,Z1395⟩,⟨(R u45 Z2300 45),Z5723,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3209,Z6436,Z3209,Z3209⟩⟩,⟨⟨(R Z695 u16 16),Z4670,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1531 93),Z5459,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2490 49),(R Z5813 u56 56),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3503,Z6622,Z3503,Z3503⟩⟩,⟨⟨Z970,Z5142,Z970,Z970⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5545 u100 100),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2713 113),Z6012,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3765,Z6946,Z3765,Z3765⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36068 ok36068)
