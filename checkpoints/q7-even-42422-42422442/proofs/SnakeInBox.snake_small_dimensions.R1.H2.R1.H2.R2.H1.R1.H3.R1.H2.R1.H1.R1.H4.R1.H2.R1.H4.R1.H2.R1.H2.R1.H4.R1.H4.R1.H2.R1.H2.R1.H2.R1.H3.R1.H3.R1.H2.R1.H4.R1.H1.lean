import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s40544 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1067481769849749676) (lf 8559955857719852957704) (lf 57349)) (node (lf 48932092846101) (lf 3375473) (lf 114362497499206) (lf 48932092846101)) (node (lf 30239992635415) (lf 7526983229984559317008) (lf 30239992635415) (lf 30239992635415)) (node (lf 53331750395921) (lf 7896071250339426730030) (lf 53331750395921) (lf 53331750395921))) (node (node (lf 7305658333200028598407) (lf 16577781943) (lf 7969885227341442498568) (lf 7305658333200028598407)) (node (lf 88255274414894044026257412) (lf 1008889885857701912) (lf 9076590809066900946982) (lf 88255274414894044026257412)) (node (lf 855787295240175770) (lf 7895918115857467949080) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 65426780905495) (lf 900825486107148352) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 9961448974183116652550) (lf 3522833) (lf 8707538824106122330132) (lf 9961448974183116652550)) (node (lf 97318390292645) (lf 954857689941966892) (lf 8560181070686570725444) (lf 97318390292645)) (node (lf 112713432342661) (lf 711654510547943452) (lf 112713432342661) (lf 112713432342661)) (node (lf 1810635) (lf 792718756098211854) (lf 1810635) (lf 1810635))) (node (node (lf 83418980732527781374738436) (lf 3547567) (lf 7674638250666331865110) (lf 83418980732527781374738436)) (node (lf 4362477613) (lf 1008913531800387648) (lf 4362477613) (lf 4362477613)) (node (lf 128107132035209) (lf 7822239229252087496734) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047258149) (lf 1107975678689460260) (lf 7047258149) (lf 7047258149)))) (node (node (node (lf 1335435) (lf 62129856946225) (lf 96766150443016) (lf 1335435)) (node (lf 119309428007061) (lf 3416479) (lf 135255500439656) (lf 119309428007061)) (node (lf 105015642742935) (lf 8264925050528321617936) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709085556937) (lf 7379517383576880857140) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 900799099506311300) (lf 135256306679992) (lf 78074720927756) (lf 900799099506311300)) (node (lf 1035927981531652258) (lf 900827138327379996) (lf 9003074048749571244070) (lf 1035927981531652258)) (node (lf 12685058205) (lf 7527055291976643887128) (lf 12685058205) (lf 12685058205)) (node (lf 135804116066455) (lf 954873079682203720) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 6420178585566483398790) (lf 3440925) (lf 8707601874500905631764) (lf 6420178585566483398790)) (node (lf 8707655931444491223180) (lf 95668451278894) (lf 9002947965552190685254) (lf 8707655931444491223180)) (node (lf 12027736542807803314182) (lf 7527082315773431414812) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 761885) (lf 936833944576983060) (lf 761885) (lf 761885))) (node (node (lf 117108525670533) (lf 3391821) (lf 8707800033984021921814) (lf 117108525670533)) (node (lf 864788446912544912) (lf 109964249923656) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 44535388921925) (lf 8265060166213724373022) (lf 44535388921925) (lf 44535388921925)) (node (lf 15369543845) (lf 972874286937866288) (lf 15369543845) (lf 15369543845)))) (node (node (node (lf 9463472261) (lf 7583965233) (lf 9002749773083725561864) (lf 9463472261)) (node (lf 10478020865789331144716) (lf 878307490117713936) (lf 9002803831672416895012) (lf 10478020865789331144716)) (node (lf 4362543157) (lf 7527136352371890192400) (lf 4362543157) (lf 4362543157)) (node (lf 48933972254741) (lf 8265060178308352278580) (lf 48933972254741) (lf 48933972254741))) (node (node (lf 42333143965709) (lf 7584096321) (lf 135249326424076) (lf 42333143965709)) (node (lf 7046832165) (lf 810734798842003486) (lf 9002893910262034235440) (lf 7046832165)) (node (lf 1564855) (lf 7896026202248525037592) (lf 1564855) (lf 1564855)) (node (lf 53332287234073) (lf 738675560167014408) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 79724190736521) (lf 3244331) (lf 8560172037099036901396) (lf 79724190736521)) (node (lf 91277957943850287122169870) (lf 98963563118627) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 57730333745223) (lf 7822320292945868685340) (lf 57730333745223) (lf 57730333745223)) (node (lf 123709890961617) (lf 1098963531296833558) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 47832447049751) (lf 3539287) (lf 96768163708966) (lf 47832447049751)) (node (lf 64325255864371) (lf 116555749425219) (lf 64325255864371) (lf 64325255864371)) (node (lf 130306155323589) (lf 7084369473998944649260) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577847527) (lf 1071964473856475204) (lf 16577847527) (lf 16577847527)))) (node (node (node (lf 1543626759) (lf 16443547829) (lf 9002803816279254106120) (lf 1543626759)) (node (lf 86441664369572064459407374) (lf 774708756306296856) (lf 8560262117887677497380) (lf 86441664369572064459407374)) (node (lf 499755) (lf 1008885488885170192) (lf 499755) (lf 499755)) (node (lf 119311307415701) (lf 7896107283534492270646) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 112711552868493) (lf 3178761) (lf 91268994875406) (lf 112711552868493)) (node (lf 15772016811) (lf 963877533244899358) (lf 9002893914660080746552) (lf 15772016811)) (node (lf 581699) (lf 8265060162915189489688) (lf 581699) (lf 581699)) (node (lf 123709622493337) (lf 738675560435449868) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 1204243) (lf 3408183) (lf 129752439291926) (lf 1204243)) (node (lf 8781505959783715651750) (lf 1008913531129298998) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119310502125765) (lf 8264916051025648255006) (lf 119310502125765) (lf 119310502125765)) (node (lf 1876163) (lf 15570526312) (lf 1876163) (lf 1876163))) (node (node (lf 118209782210711) (lf 3195235) (lf 135251742343216) (lf 118209782210711)) (node (lf 134702591025301) (lf 7084234350616960499728) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027382927) (lf 7896125292435443646508) (lf 14027382927) (lf 14027382927)) (node (lf 16040943819) (lf 5239505895649074839560) (lf 16040943819) (lf 16040943819))))) (node (node (node (node (lf 155659) (lf 13503521126143666995246) (lf 9076464691784659927048) (lf 155659)) (node (lf 10330573028832560988180) (lf 3277173) (lf 135253218738246) (lf 10330573028832560988180)) (node (lf 93696104730989123407855638) (lf 6420241635954756255760) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 62127843385361) (lf 900815590502498350) (lf 62127843385361) (lf 62127843385361))) (node (node (lf 4899086345) (lf 16577650871) (lf 9076689871766028861448) (lf 4899086345)) (node (lf 810742502000967812) (lf 107212585173016) (lf 8707691956389057855526) (lf 810742502000967812)) (node (lf 4362575901) (lf 6641602569237720039448) (lf 4362575901) (lf 4362575901)) (node (lf 103367511405016791359471638) (lf 918839884616663104) (lf 103367511405016791359471638) (lf 103367511405016791359471638))) (node (node (lf 9731956875) (lf 3277077) (lf 96766955749396) (lf 9731956875)) (node (lf 130303739125925) (lf 1008900885470511148) (lf 8560226106682844512324) (lf 130303739125925)) (node (lf 117111747289221) (lf 7379472334386467536924) (lf 117111747289221) (lf 117111747289221)) (node (lf 1663131) (lf 972862741193359374) (lf 1663131) (lf 1663131))) (node (node (lf 86321931657363) (lf 3260741) (lf 8781442895090918227990) (lf 86321931657363)) (node (lf 62126769446957) (lf 107215269527616) (lf 62126769446957) (lf 62126769446957)) (node (lf 8560226109437932765320) (lf 7379562407478526738462) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7852564549) (lf 882796796832153638) (lf 7852564549) (lf 7852564549)))) (node (node (node (lf 7158066364012550996100) (lf 7584211025) (lf 114358336749576) (lf 7158066364012550996100)) (node (lf 972878684850667668) (lf 3539325) (lf 135256305746036) (lf 972878684850667668)) (node (lf 9076653869361651925158) (lf 7527082309176361648144) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008921229187940496) (lf 7379562419573154644020) (lf 1008921229187940496) (lf 1008921229187940496))) (node (node (lf 1138699) (lf 134155989614776) (lf 6124985642184786214924) (lf 1138699)) (node (lf 3288653861) (lf 954852741669879836) (lf 7969822198936891752496) (lf 3288653861)) (node (lf 4362592311) (lf 6715425574329711493144) (lf 4362592311) (lf 4362592311)) (node (lf 1108004270018969750) (lf 954875278705459276) (lf 1108004270018969750) (lf 1108004270018969750))) (node (node (lf 44531361898509) (lf 3359007) (lf 6789194534027151147028) (lf 44531361898509)) (node (lf 1433647) (lf 864790088998453300) (lf 9003083073541012045894) (lf 1433647)) (node (lf 13490512007) (lf 7084369465202851627036) (lf 13490512007) (lf 13490512007)) (node (lf 14832804045) (lf 1098963531162615828) (lf 14832804045) (lf 14832804045))) (node (node (lf 7822122132367603810436) (lf 3178833) (lf 91270471270436) (lf 7822122132367603810436)) (node (lf 3691421747) (lf 963882476215304227) (lf 3691421747) (lf 3691421747)) (node (lf 44535388872717) (lf 954849989938020382) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986815079) (lf 1107982275759226928) (lf 7986815079) (lf 7986815079)))) (node (node (node (lf 10000375941) (lf 16577896691) (lf 7674593206973476683784) (lf 10000375941)) (node (lf 103914386137229) (lf 918841536031588368) (lf 9002839860469435924516) (lf 103914386137229)) (node (lf 106115288719541) (lf 7527172381168909221904) (lf 106115288719541) (lf 106115288719541)) (node (lf 102762089264516544363790356) (lf 954862084565925940) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 81000834017446539126980612) (lf 3219847) (lf 8707601870102859120652) (lf 81000834017446539126980612)) (node (lf 3825606665) (lf 864780749256523806) (lf 8560181059691454447664) (lf 3825606665)) (node (lf 1581121) (lf 7527136356769936703512) (lf 1581121) (lf 1581121)) (node (lf 12691792317210304249880) (lf 882790748243132424) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 114908697059465) (lf 3506477) (lf 8560226080294565445652) (lf 114908697059465)) (node (lf 97318524477583) (lf 864791194952532022) (lf 97318524477583) (lf 97318524477583)) (node (lf 57729796874309) (lf 7822338307344378200092) (lf 57729796874309) (lf 57729796874309)) (node (lf 15101296848) (lf 11141341222) (lf 15101296848) (lf 15101296848))) (node (node (lf 100615582834835) (lf 3342681) (lf 118758396592166) (lf 100615582834835)) (node (lf 64325255864341) (lf 117658683834454) (lf 64325255864341) (lf 64325255864341)) (node (lf 121509793800333) (lf 819749697698054188) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577781927) (lf 972886381565771846) (lf 16577781927) (lf 16577781927)))) (node (node (node (lf 4764917767) (lf 2023543) (lf 7674674271766769500168) (lf 4764917767)) (node (lf 104464276209814) (lf 864774695835664408) (lf 8707908128071660404772) (lf 104464276209814)) (node (lf 417835) (lf 6641530511643681980440) (lf 417835) (lf 417835)) (node (lf 9003002018649834406084) (lf 8265060179407863906358) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 112711552966797) (lf 3326217) (lf 118756785979406) (lf 112711552966797)) (node (lf 26941055131661) (lf 89620801781790) (lf 8707755016679445807160) (lf 26941055131661)) (node (lf 1630403) (lf 954846691403137048) (lf 1630403) (lf 1630403)) (node (lf 15101272265) (lf 882790748511567884) (lf 15101272265) (lf 15101272265))) (node (node (lf 14161191059) (lf 3522871) (lf 6789140491931134230550) (lf 14161191059)) (node (lf 8781505959233624260750) (lf 900825483422752832) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912455614601) (lf 7895990176750040891422) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892547) (lf 16375832692) (lf 1892547) (lf 1892547))) (node (node (lf 7896026202252887867526) (lf 3211625) (lf 118759604551736) (lf 7896026202252887867526)) (node (lf 9002857885867424759972) (lf 7895891089861657165840) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16040681615) (lf 954857686519414828) (lf 16040681615) (lf 16040681615)) (node (lf 62129722712141) (lf 7674476113383164837896) (lf 62129722712141) (lf 62129722712141))))) (node (node (node (node (lf 1204357) (lf 16040943791) (lf 7231799291609604079624) (lf 1204357)) (node (lf 84122774184073) (lf 3277175) (lf 134154378182736) (lf 84122774184073)) (node (lf 101717107957927) (lf 7895981161854204739600) (lf 101717107957927) (lf 101717107957927)) (node (lf 12396716465226405969936) (lf 918829989012013102) (lf 12396716465226405969936) (lf 12396716465226405969936))) (node (node (lf 110510650499207) (lf 16577798361) (lf 9002947931467330224136) (lf 110510650499207)) (node (lf 8412526040113556504708) (lf 810737553593761820) (lf 8707755006783841157158) (lf 8412526040113556504708)) (node (lf 499765) (lf 7527046284777389129752) (lf 499765) (lf 499765)) (node (lf 135804250415315) (lf 8265105220901695832128) (lf 135804250415315) (lf 135804250415315))) (node (node (lf 96217938927759) (lf 3375385) (lf 114359142055956) (lf 96217938927759)) (node (lf 103915728511117) (lf 810743601377476654) (lf 8560262135479863541828) (lf 103915728511117)) (node (lf 8412634141899923931268) (lf 8264916049926136627228) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510321741) (lf 698140415546802196) (lf 6510321741) (lf 6510321741))) (node (node (lf 117108525670547) (lf 3211591) (lf 7674674279463350894614) (lf 117108525670547)) (node (lf 62126769446929) (lf 954873083104755784) (lf 62126769446929) (lf 62126769446929)) (node (lf 1663051) (lf 8265006123018195828766) (lf 1663051) (lf 1663051)) (node (lf 16443580645) (lf 1044926383417786406) (lf 16443580645) (lf 16443580645)))) (node (node (node (lf 2483101701) (lf 62129722695761) (lf 134149546344456) (lf 2483101701)) (node (lf 1269787) (lf 702640711203520528) (lf 8560036937906308562980) (lf 1269787)) (node (lf 9076653868811560468630) (lf 810727105280507920) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16309199059) (lf 864790092018352180) (lf 16309199059) (lf 16309199059))) (node (node (lf 13624254603) (lf 2015470) (lf 90169349013516) (lf 13624254603)) (node (lf 3825606695) (lf 963856087936163868) (lf 9002839867066505691184) (lf 3825606695)) (node (lf 4228309023) (lf 7822230218754297856024) (lf 4228309023) (lf 4228309023)) (node (lf 48934106603593) (lf 963886876006727764) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 26939175837705) (lf 3490079) (lf 7305739396888977145876) (lf 26939175837705)) (node (lf 61026184060967) (lf 954862087988478004) (lf 8707908152260916215888) (lf 61026184060967)) (node (lf 1646665) (lf 8264961085922410414108) (lf 1646665) (lf 1646665)) (node (lf 6510338135) (lf 747682760361295894) (lf 6510338135) (lf 6510338135))) (node (node (lf 7822230220957885309060) (lf 3391829) (lf 108862657576996) (lf 7822230220957885309060)) (node (lf 16308936883) (lf 112161125695564) (lf 16308936883) (lf 16308936883)) (node (lf 100344237589254090412032012) (lf 7084333445201925619756) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449927751) (lf 972878684984377400) (lf 7449927751) (lf 7449927751)))) (node (node (node (lf 13221666949) (lf 1108019665060905138) (lf 6789194527430081380360) (lf 13221666949)) (node (lf 990895282651873420) (lf 1008913528579162128) (lf 8707745998485074772004) (lf 990895282651873420)) (node (lf 12953526455) (lf 900799097828081680) (lf 12953526455) (lf 12953526455)) (node (lf 119311307530437) (lf 7379562420672666271798) (lf 119311307530437) (lf 119311307530437))) (node (node (lf 95118293049483) (lf 3293443) (lf 7674638245168773726220) (lf 95118293049483)) (node (lf 1400875) (lf 900827138461597726) (lf 8707836077074692112432) (lf 1400875)) (node (lf 106115557171377) (lf 864774698855563288) (lf 106115557171377) (lf 106115557171377)) (node (lf 123709622509769) (lf 1044920334828765192) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 114910844559501) (lf 3457327) (lf 91269531746326) (lf 114910844559501)) (node (lf 131403519221903) (lf 918834384642531382) (lf 131403519221903) (lf 131403519221903)) (node (lf 57729259970569) (lf 8265096193911231774748) (lf 57729259970569) (lf 57729259970569)) (node (lf 827427) (lf 12349300792) (lf 827427) (lf 827427))) (node (node (lf 118208171548823) (lf 3473755) (lf 135251071254566) (lf 118208171548823)) (node (lf 93091568025198314593337364) (lf 123152819290179) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8707800064226900869260) (lf 8265006130714777223212) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13282160193960349040712) (lf 1062963871671484496) (lf 13282160193960349040712) (lf 13282160193960349040712)))) (node (node (node (lf 11208302727) (lf 13798700558169410289718) (lf 7305793433487435923464) (lf 11208302727)) (node (lf 352291) (lf 900827138058944536) (lf 6789194543922755797030) (lf 352291)) (node (lf 1548459) (lf 7526974227183351070744) (lf 1548459) (lf 1548459)) (node (lf 9003002017000365523092) (lf 954863184077553718) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 7527046286980976582794) (lf 3293453) (lf 7305649321597894688782) (lf 7527046286980976582794)) (node (lf 59926672416805) (lf 878297596391964716) (lf 9002947957855609290808) (lf 59926672416805)) (node (lf 46734412161093) (lf 6346391615862070296604) (lf 46734412161093) (lf 46734412161093)) (node (lf 8265118743802991411352) (lf 1044920335097200652) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 1220629) (lf 3473723) (lf 8781388851895389683734) (lf 1220629)) (node (lf 26941189365777) (lf 954868679756480547) (lf 26941189365777) (lf 26941189365777)) (node (lf 119311039013061) (lf 7379508364282998194206) (lf 119311039013061) (lf 119311039013061)) (node (lf 1925283) (lf 828752501791981604) (lf 1925283) (lf 1925283))) (node (node (lf 13745439023113) (lf 3178861) (lf 135252279214136) (lf 13745439023113)) (node (lf 9002857885867424645268) (lf 6641530507245635469328) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 130855844003982) (lf 8264952088618760306734) (lf 130855844003982) (lf 130855844003982)) (node (lf 7315497005) (lf 78074452492296) (lf 7315497005) (lf 7315497005))))) (node (node (node (node (lf 1204359) (lf 1958063) (lf 8707538817509052563464) (lf 1204359)) (node (lf 119307280507017) (lf 3187075) (lf 134154915053656) (lf 119307280507017)) (node (lf 135802102669479) (lf 7084333429808762830864) (lf 135802102669479) (lf 135802102669479)) (node (lf 14027432081) (lf 8265105211006091182126) (lf 14027432081) (lf 14027432081))) (node (node (lf 110511187370117) (lf 16443580601) (lf 9002983960264349253640) (lf 110511187370117)) (node (lf 88859811120685952352403462) (lf 864780749122306076) (lf 9002947947960004640806) (lf 88859811120685952352403462)) (node (lf 12953559221) (lf 774702706307989528) (lf 12953559221) (lf 12953559221)) (node (lf 135804250415255) (lf 8265060189303468556360) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 11745222795) (lf 3490073) (lf 134150351650836) (lf 11745222795)) (node (lf 130304812884133) (lf 900827139535339566) (lf 9003083072441500418116) (lf 130304812884133)) (node (lf 56630687899719) (lf 8264925057125391384604) (lf 56630687899719) (lf 56630687899719)) (node (lf 761941) (lf 792718756500865044) (lf 761941) (lf 761941))) (node (node (lf 99516071190661) (lf 3342663) (lf 7674728322658879438870) (lf 99516071190661)) (node (lf 106114751766673) (lf 963880284506996808) (lf 106114751766673) (lf 106114751766673)) (node (lf 13758980235) (lf 8265042151815214858270) (lf 13758980235) (lf 13758980235)) (node (lf 15906676933) (lf 828759098861748272) (lf 15906676933) (lf 15906676933)))) (node (node (node (lf 4630618117) (lf 62129722499121) (lf 6789140484234552836104) (lf 4630618117)) (node (lf 1302683) (lf 819734301515366416) (lf 7305703376888051138596) (lf 1302683)) (node (lf 31339772813337) (lf 7896026197850478526480) (lf 31339772813337) (lf 31339772813337)) (node (lf 16309182611) (lf 8265042163909842763828) (lf 16309182611) (lf 16309182611))) (node (node (lf 15944059559947) (lf 16510730430) (lf 107761535320076) (lf 15944059559947)) (node (lf 7046897703) (lf 85769423708188) (lf 7969876242132420296752) (lf 7046897703)) (node (lf 12953575583) (lf 7084369463003828371480) (lf 12953575583) (lf 12953575583)) (node (lf 48934106505241) (lf 698136016694919176) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 10035244958226898321416) (lf 3326245) (lf 8707691946493453205524) (lf 10035244958226898321416)) (node (lf 61026049777679) (lf 1008905279020367907) (lf 61026049777679) (lf 61026049777679)) (node (lf 40136939708425) (lf 7896071240443822080028) (lf 40136939708425) (lf 40136939708425)) (node (lf 53332690018385) (lf 891797948437413910) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 30238650343447) (lf 3359063) (lf 129753378816036) (lf 30238650343447)) (node (lf 8929043885775664726162) (lf 963886874261880899) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912724082885) (lf 7527082324569524437036) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040927463) (lf 936856485035114564) (lf 16040927463) (lf 16040927463)))) (node (node (node (lf 1006706695) (lf 16443662549) (lf 7969786148149640167432) (lf 1006706695)) (node (lf 10551816850382935736334) (lf 734172511369134104) (lf 7969885242734605287460) (lf 10551816850382935736334)) (node (lf 12416622745) (lf 7896161305839299887120) (lf 12416622745) (lf 12416622745)) (node (lf 117112149942421) (lf 8265006136212335362102) (lf 117112149942421) (lf 117112149942421))) (node (node (lf 95117487743109) (lf 3449251) (lf 8707836057283482812428) (lf 95117487743109)) (node (lf 11745468587) (lf 954849988058832926) (lf 7305793459875714990136) (lf 11745468587)) (node (lf 106115624304816) (lf 8265042148516679974936) (lf 106115624304816) (lf 106115624304816)) (node (lf 119311441666201) (lf 1107970729612066824) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 7674638247921714299016) (lf 3424565) (lf 108861718052886) (lf 7674638247921714299016)) (node (lf 105015105872015) (lf 963870386754863158) (lf 105015105872015) (lf 105015105872015)) (node (lf 57730333745161) (lf 7084324430306089467934) (lf 57730333745161) (lf 57730333745161)) (node (lf 106994141370981130044981282) (lf 13288824902) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 100615985488019) (lf 3408225) (lf 114361021104176) (lf 100615985488019)) (node (lf 99517816152213) (lf 6346364587667236257808) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027415751) (lf 7896107278036934131756) (lf 14027415751) (lf 14027415751)) (node (lf 1925227) (lf 1062977065811017832) (lf 1925227) (lf 1925227)))) (node (node (node (lf 13355835527) (lf 2023655) (lf 8707745983091911983112) (lf 13355835527)) (node (lf 1400995) (lf 954846689523949592) (lf 8560081975002093977638) (lf 1400995)) (node (lf 1564827) (lf 7084261376612771282968) (lf 1564827) (lf 1564827)) (node (lf 52232775720983) (lf 7527172407557188288576) (lf 52232775720983) (lf 52232775720983))) (node (node (lf 25840603766799) (lf 3375377) (lf 8707745986390446866446) (lf 25840603766799)) (node (lf 90673421238059478307651620) (lf 900827139401121836) (lf 9003074058645175894072) (lf 90673421238059478307651620)) (node (lf 97926681115941660810297348) (lf 7526983236581629083676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 680011) (lf 1107970729880502284) (lf 680011) (lf 680011))) (node (node (lf 29139004497941) (lf 3375425) (lf 7969741119849947774998) (lf 29139004497941)) (node (lf 7583703087) (lf 963875879145463872) (lf 7583703087) (lf 7583703087)) (node (lf 119310502109321) (lf 810734801861902366) (lf 119310502109321) (lf 119310502109321)) (node (lf 1876069) (lf 1044925283906158628) (lf 1876069) (lf 1876069))) (node (node (lf 48929945346057) (lf 3342701) (lf 127556503011396) (lf 48929945346057)) (node (lf 34638441930791) (lf 7822122127965194256400) (lf 34638441930791) (lf 34638441930791)) (node (lf 53331750395977) (lf 8264961095818015064110) (lf 53331750395977) (lf 53331750395977)) (node (lf 130307833233612) (lf 81372987424776) (lf 130307833233612) (lf 130307833233612)))))) (node (node (node (node (node (lf 90117) (lf 130307430383788) (lf 8707529810309797806088) (lf 90117)) (node (lf 48932092846089) (lf 3457393) (lf 118760544075846) (lf 48932092846089)) (node (lf 65424633159703) (lf 7822131135164449013776) (lf 65424633159703) (lf 65424633159703)) (node (lf 62127843418129) (lf 8265006131814288850990) (lf 62127843418129) (lf 62127843418129))) (node (node (lf 1122313) (lf 16577650871) (lf 8560181037701221892104) (lf 1122313)) (node (lf 99517413499013) (lf 1008913529116033048) (lf 7231952430489609371686) (lf 99517413499013)) (node (lf 1548349) (lf 8264852997332330070040) (lf 1548349) (lf 1548349)) (node (lf 103367511432038939215151174) (lf 7822338327135587500096) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 9961448981879765196806) (lf 3178773) (lf 9002686729286012026900) (lf 9961448981879765196806)) (node (lf 97318390292621) (lf 963864884028997667) (lf 9002902928456405270596) (lf 97318390292621)) (node (lf 125908377215173) (lf 6641602571436743295004) (lf 125908377215173) (lf 125908377215173)) (node (lf 1810587) (lf 828747553117241358) (lf 1810587) (lf 1810587))) (node (node (lf 83418980840616371656237074) (lf 3178821) (lf 7969786155846221561878) (lf 83418980840616371656237074)) (node (lf 3288702993) (lf 105560632983587) (lf 3288702993) (lf 3288702993)) (node (lf 128107668906121) (lf 7896026205547059920926) (lf 128107668906121) (lf 128107668906121)) (node (lf 7852630117) (lf 792724797103849499) (lf 7852630117) (lf 7852630117)))) (node (node (node (lf 1597579) (lf 7584211049) (lf 101164197019656) (lf 1597579)) (node (lf 119309428007049) (lf 3441021) (lf 134156257230956) (lf 119309428007049)) (node (lf 135802505322663) (lf 783705507516235792) (lf 135802505322663) (lf 135802505322663)) (node (lf 114912724066449) (lf 7527091336166825705524) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 900803497552822404) (lf 135256306548920) (lf 6493893502061884063756) (lf 900803497552822404)) (node (lf 1035923583015338118) (lf 918823944650850332) (lf 9003083055948826001446) (lf 1035923583015338118)) (node (lf 12684992669) (lf 7895990173451506008088) (lf 12684992669) (lf 12684992669)) (node (lf 1108004270019068102) (lf 8265105225299742343240) (lf 1108004270019068102) (lf 1108004270019068102))) (node (node (lf 1187857) (lf 3473693) (lf 9002749779680795328532) (lf 1187857)) (node (lf 8707709976289488486540) (lf 107214061568046) (lf 9076734941847163109446) (lf 8707709976289488486540)) (node (lf 98531217821732469624815622) (lf 7896017197248293535772) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101305045) (lf 972862741596012564) (lf 15101305045) (lf 15101305045))) (node (node (lf 117110136348821) (lf 3440973) (lf 8707836062781040951318) (lf 117110136348821)) (node (lf 105564995960976) (lf 954875282128011340) (lf 105564995960976) (lf 105564995960976)) (node (lf 59928551710789) (lf 918821192918990878) (lf 59928551710789) (lf 59928551710789)) (node (lf 9003074085041038983332) (lf 1044931880975925296) (lf 9003074085041038983332) (lf 9003074085041038983332)))) (node (node (node (lf 10000343173) (lf 111225344864161882050265136) (lf 6494001586253917896712) (lf 10000343173)) (node (lf 10478164998020038606868) (lf 900799095143686160) (lf 9076590807967389319204) (lf 10478164998020038606868)) (node (lf 35737953542169) (lf 7896071233846752313360) (lf 35737953542169) (lf 35737953542169)) (node (lf 64327403610133) (lf 918833287546896436) (lf 64327403610133) (lf 64327403610133))) (node (node (lf 42334217707533) (lf 3162371) (lf 7231862344203410636812) (lf 42334217707533)) (node (lf 3825508361) (lf 819744752982736926) (lf 9076680886557006659632) (lf 3825508361)) (node (lf 12819226783) (lf 8264961083723387158552) (lf 12819226783) (lf 12819226783)) (node (lf 12691792317210438565960) (lf 747682759421771784) (lf 12691792317210438565960) (lf 12691792317210438565960))) (node (node (lf 97316511015053) (lf 3375405) (lf 9076680871163843870740) (lf 97316511015053)) (node (lf 91277957943850287122137102) (lf 98966986162228) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 48933166964745) (lf 7896107269240841109532) (lf 48933166964745) (lf 48933166964745)) (node (lf 123709823844560) (lf 1107970730551590934) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 84023517546404981246148614) (lf 3211609) (lf 101166210285606) (lf 84023517546404981246148614)) (node (lf 29140480991253) (lf 116561319690324) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912724033677) (lf 7379517379178834346028) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911047) (lf 1098986071620747332) (lf 16040911047) (lf 16040911047)))) (node (node (node (lf 2617368583) (lf 16443416757) (lf 9076590792574226530312) (lf 2617368583)) (node (lf 105014031999119) (lf 810737553325326360) (lf 8707836070477622345764) (lf 105014031999119)) (node (lf 516147) (lf 5829873772398985314328) (lf 516147) (lf 516147)) (node (lf 134705007206597) (lf 8265042165009354391606) (lf 134705007206597) (lf 134705007206597))) (node (node (lf 95118293049477) (lf 3211529) (lf 96766553096206) (lf 95118293049477)) (node (lf 8633859947400709554314) (lf 1008895937332641822) (lf 9076680890955053170744) (lf 8633859947400709554314)) (node (lf 614467) (lf 918817894384107544) (lf 614467) (lf 614467)) (node (lf 14564368585) (lf 747682759690207244) (lf 14564368585) (lf 14564368585))) (node (node (lf 1543675923) (lf 3424567) (lf 134150485868566) (lf 1543675923)) (node (lf 8781442908838841073806) (lf 100066497790006) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128106595147973) (lf 774706004842872862) (lf 128106595147973) (lf 128106595147973)) (node (lf 1876131) (lf 15838576667) (lf 1876131) (lf 1876131))) (node (node (lf 6715326495144419672198) (lf 3260771) (lf 107764488110136) (lf 6715326495144419672198)) (node (lf 103915996881045) (lf 7379382255796850196496) (lf 103915996881045) (lf 103915996881045)) (node (lf 16040730767) (lf 8265060173910305767468) (lf 16040730767) (lf 16040730767)) (node (lf 16040943787) (lf 5460866824533992112136) (lf 16040943787) (lf 16040943787))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1648378493627318318) (lf 82472499068936) (lf 77978150488493595035746308)) (node (lf 84628054252196339615170568) (lf 3309941) (lf 118761215164496) (lf 84628054252196339615170568)) (node (lf 93696104703966975552176150) (lf 7084324422609508073488) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 62128917192721) (lf 7822338317239982850094) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 4899151881) (lf 16577896681) (lf 7969930263337716285448) (lf 4899151881)) (node (lf 1026919682631049378) (lf 711654507528044572) (lf 8560172046994641551398) (lf 1026919682631049378)) (node (lf 532541) (lf 6715389545532692463640) (lf 532541) (lf 532541)) (node (lf 103367511432038939215052822) (lf 7896161332227578953792) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 87420906365063) (lf 3162391) (lf 101165002326036) (lf 87420906365063)) (node (lf 103915728511141) (lf 1008913530458210348) (lf 8707800059272789360708) (lf 103915728511141)) (node (lf 125907840311429) (lf 7527046286976412385308) (lf 125907840311429) (lf 125907840311429)) (node (lf 120960373571738) (lf 1044920335231418382) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 99516071190675) (lf 3293509) (lf 9002803823975835500566) (lf 99516071190675)) (node (lf 4362477585) (lf 918844280247222307) (lf 4362477585) (lf 4362477585)) (node (lf 8560262138234951729288) (lf 7527136360068471586846) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7852564517) (lf 891803996086911014) (lf 7852564517) (lf 7852564517)))) (node (node (node (lf 1089541) (lf 7584210993) (lf 118756383326216) (lf 1089541)) (node (lf 7969822186296669536392) (lf 3383707) (lf 6494001601647080685604) (lf 7969822186296669536392)) (node (lf 9076653869361651925142) (lf 7822230214356251344912) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728595) (lf 7822284277342989189172) (lf 1728595) (lf 1728595))) (node (node (lf 1006739467) (lf 958573) (lf 6051207673089068548108) (lf 1006739467)) (node (lf 3825524773) (lf 954848888547205148) (lf 8560118009296671146032) (lf 3825524773)) (node (lf 4362592303) (lf 7084360455804573614104) (lf 4362592303) (lf 4362592303)) (node (lf 1108003719927611542) (lf 8265105227498765598796) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 26939175854089) (lf 3408159) (lf 7231916391796985692180) (lf 26939175854089)) (node (lf 26941189349415) (lf 900818892459933748) (lf 8560262142076933308496) (lf 26941189349415)) (node (lf 15503909063) (lf 7379517370382741323804) (lf 15503909063) (lf 15503909063)) (node (lf 14832803997) (lf 1107970730417373204) (lf 14832803997) (lf 14832803997))) (node (node (lf 7822230220957885309074) (lf 3211601) (lf 96768029491236) (lf 7822230220957885309074)) (node (lf 3691405331) (lf 963882476215304259) (lf 3691405331) (lf 3691405331)) (node (lf 59928820162573) (lf 8265105202209998159902) (lf 59928820162573) (lf 59928820162573)) (node (lf 7047274567) (lf 882806692436803640) (lf 7047274567) (lf 7047274567)))) (node (node (node (lf 11074117765) (lf 16443662547) (lf 8560036922513145774088) (lf 11074117765)) (node (lf 846763051944411276) (lf 954852740864573456) (lf 7305793448880598712356) (lf 846763051944411276)) (node (lf 101717107974297) (lf 7822320286348798918672) (lf 101717107974297) (lf 101717107974297)) (node (lf 102762974726248130400632852) (lf 8265105214304626065460) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 86321394720907) (lf 3227907) (lf 9002749775282748817420) (lf 86321394720907)) (node (lf 7046897713) (lf 864777994370547742) (lf 8707755012281399296048) (lf 7046897713)) (node (lf 4362543153) (lf 7822284261949826400280) (lf 4362543153) (lf 4362543153)) (node (lf 123709622509781) (lf 891797947497889800) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 114910844559503) (lf 3359023) (lf 8707908119275567382548) (lf 114910844559503)) (node (lf 131403519221927) (lf 864791188510081078) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535120437257) (lf 7896125283639350624284) (lf 44535120437257) (lf 44535120437257)) (node (lf 15101264080) (lf 11811553307) (lf 15101264080) (lf 15101264080))) (node (node (lf 118207768879251) (lf 3359067) (lf 127554489745446) (lf 118207768879251)) (node (lf 64324987297813) (lf 117655261069379) (lf 64324987297813) (lf 64324987297813)) (node (lf 130305886822541) (lf 7379562415175108132908) (lf 130305886822541) (lf 130305886822541)) (node (lf 15503777959) (lf 1044943975603830854) (lf 15503777959) (lf 15503777959)))) (node (node (node (lf 4765048839) (lf 65427854778423) (lf 8560117987306438590472) (lf 4765048839)) (node (lf 104464276209806) (lf 878307490654584856) (lf 8781695104366632828964) (lf 104464276209806)) (node (lf 11584834534455200006170) (lf 6715317487938654404632) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 8117540287063797563540) (lf 918834387058524214) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 6346382602072256233604) (lf 3178765) (lf 127552879132686) (lf 6346382602072256233604)) (node (lf 59926672416811) (lf 86868935335966) (lf 9002902921859335503928) (lf 59926672416811)) (node (lf 1663171) (lf 8265105198911463276568) (lf 1663171) (lf 1663171)) (node (lf 123709622395033) (lf 891797947766325260) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 12013723795) (lf 3359035) (lf 7231862349700968775702) (lf 12013723795)) (node (lf 1450033) (lf 900827140743299136) (lf 1450033) (lf 1450033)) (node (lf 128107668906183) (lf 8264925058224903012382) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892515) (lf 16510050422) (lf 1892515) (lf 1892515))) (node (node (lf 7896026205551489900678) (lf 3228009) (lf 127555697705016) (lf 7896026205551489900678)) (node (lf 9002857885867424759956) (lf 8264825971336519286800) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16040648847) (lf 8265105209906579554348) (lf 16040648847) (lf 16040648847)) (node (lf 7584194637) (lf 8559919828922833928200) (lf 7584194637) (lf 7584194637))))) (node (node (node (node (lf 1335429) (lf 1958119) (lf 7305586267904576503816) (lf 1335429)) (node (lf 101715094462613) (lf 3309943) (lf 135253889826896) (lf 101715094462613)) (node (lf 101717107957911) (lf 8264916043329066860560) (lf 101717107957911) (lf 101717107957911)) (node (lf 12396716473473078722576) (lf 7896161322331974303790) (lf 12396716473473078722576) (lf 12396716473473078722576))) (node (node (lf 110511187370119) (lf 16577798329) (lf 9076734907762302648328) (lf 110511187370119)) (node (lf 1368103) (lf 810733699330375708) (lf 9002902911963730853926) (lf 1368103)) (node (lf 4094009373) (lf 7822194189957278826520) (lf 4094009373) (lf 4094009373)) (node (lf 119311441748119) (lf 963875880890449984) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 10671497359) (lf 3408153) (lf 118757188632596) (lf 10671497359)) (node (lf 130304812916909) (lf 878301994572759086) (lf 8707836088069808390212) (lf 130304812916909)) (node (lf 8412670170696942895236) (lf 774704905331245084) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 794717) (lf 10403086356) (lf 794717) (lf 794717))) (node (node (lf 86321931657349) (lf 3227975) (lf 8707691947592964833302) (lf 86321931657349)) (node (lf 106114751783085) (lf 954873077803057219) (lf 106114751783085) (lf 106114751783085)) (node (lf 5167996939) (lf 864777997390446622) (lf 5167996939) (lf 5167996939)) (node (lf 15638241477) (lf 1062940781927301158) (lf 15638241477) (lf 15638241477)))) (node (node (node (lf 4630585349) (lf 62129722695729) (lf 135249057988616) (lf 4630585349)) (node (lf 237595) (lf 774708755769425936) (lf 8707610890496253411364) (lf 237595)) (node (lf 1515577) (lf 7084369458605781860368) (lf 1515577) (lf 1515577)) (node (lf 14295916691) (lf 7527172400960118521908) (lf 14295916691) (lf 14295916691))) (node (node (lf 11476787339) (lf 16510730430) (lf 91268860657676) (lf 11476787339)) (node (lf 3288653833) (lf 963877533110681628) (lf 9076626843361478115376) (lf 3288653833)) (node (lf 4228243487) (lf 7896017195049270280216) (lf 4228243487) (lf 4228243487)) (node (lf 48934106603545) (lf 1008922872280514644) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 44531361882121) (lf 3522847) (lf 7674674278363839266836) (lf 44531361882121)) (node (lf 61026184060943) (lf 954862082686738484) (lf 8707908156658962727000) (lf 61026184060943)) (node (lf 44535120453701) (lf 819740901605031964) (lf 44535120453701) (lf 44535120453701)) (node (lf 6510338079) (lf 792718756635082774) (lf 6510338079) (lf 6510338079))) (node (node (lf 1237015) (lf 3424597) (lf 114360215797796) (lf 1237015)) (node (lf 12282388627) (lf 112157702848579) (lf 12282388627) (lf 12282388627)) (node (lf 100344827885064449117683724) (lf 8264925065921484406828) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7986798663) (lf 1044936279022436408) (lf 7986798663) (lf 7986798663)))) (node (node (node (lf 13221798021) (lf 2007157) (lf 7231916385199915925512) (lf 13221798021)) (node (lf 8117414155484147122316) (lf 89619862257680) (lf 8781532974780047196196) (lf 8117414155484147122316)) (node (lf 12416639129) (lf 7822338300747308433424) (lf 12416639129) (lf 12416639129)) (node (lf 134704738771155) (lf 7527136373262611120182) (lf 134704738771155) (lf 134704738771155))) (node (node (lf 112710479093899) (lf 3318163) (lf 8707691942095406694412) (lf 112710479093899)) (node (lf 3154485291) (lf 918823944785068062) (lf 9002983982254581809200) (lf 3154485291)) (node (lf 869299194305118384) (lf 7527172385566955733016) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101272279) (lf 1062934733338279944) (lf 15101272279) (lf 15101272279))) (node (node (lf 114910844559497) (lf 3506479) (lf 96767089967126) (lf 114910844559497)) (node (lf 96218744414351) (lf 954863187500105782) (lf 96218744414351) (lf 96218744414351)) (node (lf 57730333810761) (lf 954848890426392604) (lf 57730333810761) (lf 57730333810761)) (node (lf 942183) (lf 13153894427) (lf 942183) (lf 942183))) (node (node (lf 100615582834823) (lf 3539291) (lf 101166881374256) (lf 100615582834823)) (node (lf 93091568025198314593222676) (lf 123158389456992) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8707854109071898132620) (lf 864785693971841068) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15638257865) (lf 1044953871208480856) (lf 15638257865) (lf 15638257865)))) (node (node (node (lf 13355786375) (lf 2023667) (lf 7674728314962298044424) (lf 13355786375)) (node (lf 417827) (lf 918823944382414872) (lf 7231916401692590342182) (lf 417827)) (node (lf 1548443) (lf 7895909108658213191704) (lf 1548443) (lf 1548443)) (node (lf 9003002018649834291348) (lf 8265105215404137693238) (lf 9003002018649834291348) (lf 9003002018649834291348))) (node (node (lf 7527046286980775231620) (lf 3162383) (lf 8560027918612425900046) (lf 7527046286980775231620)) (node (lf 59926672416781) (lf 810742501865848876) (lf 8707836081472738623544) (lf 59926672416781)) (node (lf 97926681115943860034904130) (lf 6641539521041959993372) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 761939) (lf 1062934733606715404) (lf 761939) (lf 761939))) (node (node (lf 15944596496403) (lf 3506491) (lf 6494001593950499291158) (lf 15944596496403)) (node (lf 62125695688749) (lf 954868685058244672) (lf 62125695688749) (lf 62125695688749)) (node (lf 128107132035269) (lf 7822230222052832739358) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990851) (lf 882795697320525860) (lf 1990851) (lf 1990851))) (node (node (lf 31337759301653) (lf 3195245) (lf 108864805060676) (lf 31337759301653)) (node (lf 1499191) (lf 6715317483540607893520) (lf 1499191) (lf 1499191)) (node (lf 130855843971214) (lf 810743597954924590) (lf 130855843971214) (lf 130855843971214)) (node (lf 110016382146554406048989228) (lf 6493893499862860808200) (lf 110016382146554406048989228) (lf 110016382146554406048989228))))) (node (node (node (node (lf 1335431) (lf 62129856946281) (lf 9002686722688942260232) (lf 1335431)) (node (lf 119309428007063) (lf 3219847) (lf 135254426697816) (lf 119309428007063)) (node (lf 135802102669463) (lf 7379481334988652527632) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101206729) (lf 963865985285799982) (lf 15101206729) (lf 15101206729))) (node (node (lf 110511187435657) (lf 16443449529) (lf 8707908112678497615880) (lf 110511187435657)) (node (lf 100617059360903) (lf 864776894858919964) (lf 8707836071577133973542) (lf 100617059360903)) (node (lf 12953559213) (lf 6641611576436974796824) (lf 12953559213) (lf 12953559213)) (node (lf 135804116164807) (lf 918844282663174216) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 10671480967) (lf 3522841) (lf 135249863294996) (lf 10671480967)) (node (lf 130303739076749) (lf 963877534318641198) (lf 7969930297422576746566) (lf 130303739076749)) (node (lf 47833655336967) (lf 783712104586002460) (lf 47833655336967) (lf 47833655336967)) (node (lf 6241820701) (lf 828747553519894548) (lf 6241820701) (lf 6241820701))) (node (node (lf 117108257235077) (lf 3408201) (lf 8560172038198548529174) (lf 117108257235077)) (node (lf 864788446912544912) (lf 1008916280780783688) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1925323) (lf 900806794409476126) (lf 1925323) (lf 1925323)) (node (lf 15906676901) (lf 882802294390292528) (lf 15906676901) (lf 15906676901)))) (node (node (node (lf 2483200005) (lf 7584161873) (lf 7231862342004387381256) (lf 2483200005)) (node (lf 1269907) (lf 878301992559493136) (lf 7969786163542802956324) (lf 1269907)) (node (lf 4362543159) (lf 8264961079325340647440) (lf 4362543159) (lf 4362543159)) (node (lf 8929188018558074372242) (lf 900818889037381684) (lf 8929188018558074372242) (lf 8929188018558074372242))) (node (node (lf 24740957888523) (lf 925793) (lf 114358605185036) (lf 24740957888523)) (node (lf 7046750217) (lf 107212853608476) (lf 8560172052492199690288) (lf 7046750217)) (node (lf 1581247) (lf 7379517368183718068248) (lf 1581247) (lf 1581247)) (node (lf 53332287332425) (lf 698139315229851656) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 10035389090457605750796) (lf 3211559) (lf 9002839851673342902292) (lf 10035389090457605750796)) (node (lf 91276186993368266130636814) (lf 1008905283517022260) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 48933703852103) (lf 8265006121918684200988) (lf 48933703852103) (lf 48933703852103)) (node (lf 6510338137) (lf 972862741730230294) (lf 6510338137) (lf 6510338137))) (node (node (lf 47830836387863) (lf 3408215) (lf 130852890460196) (lf 47830836387863)) (node (lf 1482805) (lf 963886881576763476) (lf 1482805) (lf 1482805)) (node (lf 114912724082829) (lf 7822230229749414133804) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577798375) (lf 972885282054144068) (lf 16577798375) (lf 16577798375)))) (node (node (node (lf 1543577607) (lf 16443662517) (lf 8560081958509419560968) (lf 1543577607)) (node (lf 10551960965571011592206) (lf 702645109250031640) (lf 8560181053094384680996) (lf 10551960965571011592206)) (node (lf 12953526425) (lf 954842293356625936) (lf 12953526425) (lf 12953526425)) (node (lf 121510599237829) (lf 864791191529979958) (lf 121510599237829) (lf 121510599237829))) (node (node (lf 112709673787525) (lf 3482023) (lf 82472901722126) (lf 112709673787525)) (node (lf 11611234443) (lf 963857187447529502) (lf 7674728341350577111096) (lf 11611234443)) (node (lf 106115624272048) (lf 900803495874592792) (lf 106115624272048) (lf 106115624272048)) (node (lf 14564384921) (lf 698139315498287116) (lf 14564384921) (lf 14564384921))) (node (node (lf 936845489248256140) (lf 3506485) (lf 114359276273686) (lf 936845489248256140)) (node (lf 131404458746023) (lf 963870381587324982) (lf 131404458746023) (lf 131404458746023)) (node (lf 99135754527527676485877828) (lf 7527046288075924013086) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1892581) (lf 13959913552) (lf 1892581) (lf 1892581))) (node (node (lf 118208171532435) (lf 3440993) (lf 118759067680816) (lf 118208171532435)) (node (lf 103916265447589) (lf 6420151563962208682000) (lf 103916265447589) (lf 103916265447589)) (node (lf 16040730827) (lf 8265042159511796252716) (lf 16040730827) (lf 16040730827)) (node (lf 7449976939) (lf 1071984265065775208) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 11208417415) (lf 2023639) (lf 9002893888271801679880) (lf 11208417415)) (node (lf 1466531) (lf 954870333587488792) (lf 8707655927592038826022) (lf 1466531)) (node (lf 1466539) (lf 7379409281792660979736) (lf 1466539) (lf 1466539)) (node (lf 65426915254343) (lf 7822320312737077985344) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 25840603750411) (lf 3408145) (lf 82473304375316) (lf 25840603750411)) (node (lf 90673421184014633310388236) (lf 918828887084204067) (lf 9003083065844430651448) (lf 90673421184014633310388236)) (node (lf 97926681115943859833552900) (lf 7822131141761518780444) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 679963) (lf 698139315632504846) (lf 679963) (lf 679963))) (node (node (lf 46731190542357) (lf 3408193) (lf 8707610882799672016918) (lf 46731190542357)) (node (lf 35737416622097) (lf 963877535526600768) (lf 35737416622097) (lf 35737416622097)) (node (lf 128106595131529) (lf 7084369466302363254814) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315726437) (lf 1062939682415673380) (lf 7315726437) (lf 7315726437))) (node (node (lf 48932092846103) (lf 3162479) (lf 129755526299716) (lf 48932092846103)) (node (lf 31339772698647) (lf 7895909104260166680592) (lf 31339772698647) (lf 31339772698647)) (node (lf 62127843418185) (lf 819750797209681966) (lf 62127843418185) (lf 62127843418185)) (node (lf 130307833233580) (lf 7231790284410349322248) (lf 130307833233580) (lf 130307833233580)))))) (node (node (node (node (node (lf 155653) (lf 1957999) (lf 8781316786604770230280) (lf 155653)) (node (lf 10330428896601853558792) (lf 3482023) (lf 127556637229126) (lf 10330428896601853558792)) (node (lf 93694038668630720082395158) (lf 8264852992934283558928) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 62128917192777) (lf 864786793483468846) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 1677860873) (lf 16577880247) (lf 8707754990291166740488) (lf 1677860873)) (node (lf 125906229502117) (lf 89620399128600) (lf 7674674288259443916838) (lf 125906229502117)) (node (lf 4362575925) (lf 711652311524687896) (lf 4362575925) (lf 4362575925)) (node (lf 103366625961301253300994070) (lf 7896125303430559924288) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 87420906365067) (lf 3195157) (lf 90169885884436) (lf 87420906365067)) (node (lf 130304007577771) (lf 963864884029186092) (lf 9076689904751377694788) (lf 130304007577771)) (node (lf 125907571875973) (lf 6715389547731715719196) (lf 125907571875973) (lf 125907571875973)) (node (lf 1728715) (lf 882790748645785614) (lf 1728715) (lf 1728715))) (node (node (lf 83418980840614172431630340) (lf 3195205) (lf 8560081966206000955414) (lf 83418980840614172431630340)) (node (lf 7583703085) (lf 105564055928896) (lf 7583703085) (lf 7583703085)) (node (lf 8560262142083443769540) (lf 8264961087021922041886) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315693637) (lf 792724804284579878) (lf 7315693637) (lf 7315693637)))) (node (node (node (lf 1335443) (lf 62129856913489) (lf 107761266884616) (lf 1335443)) (node (lf 828746454143238280) (lf 3473789) (lf 135255768875116) (lf 828746454143238280)) (node (lf 135801968320663) (lf 7084360451406527102992) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709085556881) (lf 8264961099116549947444) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 900803498022609030) (lf 1108019664322756792) (lf 7674485122781442850828) (lf 900803498022609030)) (node (lf 1035927981061849222) (lf 918820090991370268) (lf 7231952435987167510576) (lf 1035927981061849222)) (node (lf 864795044384964764) (lf 8264925054926368129048) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 972895731106496662) (lf 963880278936961096) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 9346855575561) (lf 3490077) (lf 9076536755975767752724) (lf 9346855575561)) (node (lf 8707709974640019669132) (lf 819754099167117364) (lf 8560262136579375169606) (lf 8707709974640019669132)) (node (lf 12027736550504384708614) (lf 8264952078723155656732) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15101305037) (lf 1044920335634071572) (lf 15101305037) (lf 15101305037))) (node (node (lf 117110136283269) (lf 3457357) (lf 8707908120375079010326) (lf 117110136283269)) (node (lf 105564995944592) (lf 954875276826345539) (lf 105564995944592) (lf 105564995944592)) (node (lf 59928551710733) (lf 7896161313535881281566) (lf 59928551710733) (lf 59928551710733)) (node (lf 1892455) (lf 1062946279485440048) (lf 1892455) (lf 1892455)))) (node (node (node (lf 11074084997) (lf 1990771) (lf 6789149491433807593480) (lf 11074084997)) (node (lf 10478164998020038606860) (lf 900827137522073616) (lf 8560118002699601379364) (lf 10478164998020038606860)) (node (lf 3825639449) (lf 8265006115321614434320) (lf 3825639449) (lf 3825639449)) (node (lf 64327135043605) (lf 7896161325630509187124) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 42334217805837) (lf 3187075) (lf 7969732107153134878732) (lf 42334217805837)) (node (lf 7046897701) (lf 819741998096760862) (lf 7674737344151785357360) (lf 7046897701)) (node (lf 1564847) (lf 819738702581776408) (lf 1564847) (lf 1564847)) (node (lf 12691760790363645214744) (lf 792718755695558664) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 114908697059469) (lf 3391789) (lf 7674737328758622568468) (lf 114908697059469)) (node (lf 97318524510375) (lf 98963563241524) (lf 97318524510375) (lf 97318524510375)) (node (lf 57729259986953) (lf 8265042150715703230492) (lf 57729259986953) (lf 57729259986953)) (node (lf 123709823844560) (lf 11006148635) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 84023517546408279781031942) (lf 3277145) (lf 108862791794726) (lf 84023517546408279781031942)) (node (lf 31339638464533) (lf 1008923970718318659) (lf 31339638464533) (lf 31339638464533)) (node (lf 130306155323533) (lf 7527091331768779194412) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911015) (lf 1107993270875504708) (lf 16040911015) (lf 16040911015)))) (node (node (node (lf 4764852231) (lf 134705544077493) (lf 7231952413996934955016) (lf 4764852231)) (node (lf 855771350710796430) (lf 819744752580083736) (lf 9002983975657512042532) (lf 855771350710796430)) (node (lf 516139) (lf 6346382606463792283672) (lf 516139) (lf 516139)) (node (lf 121510330671253) (lf 900819988549009462) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 112710479093893) (lf 3227913) (lf 101164599672846) (lf 112710479093893)) (node (lf 1417261) (lf 1008893184392585246) (lf 7674737348549831868472) (lf 1417261)) (node (lf 680003) (lf 7896161310237346398232) (lf 680003) (lf 680003)) (node (lf 119311307448473) (lf 792718755963994124) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 10134659219) (lf 3473719) (lf 135249997512726) (lf 10134659219)) (node (lf 8781505959783715651726) (lf 100063074869302) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 110514274869385) (lf 7527055295275178770462) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925351) (lf 15838961772) (lf 1925351) (lf 1925351))) (node (node (lf 7895918115861830975622) (lf 3309923) (lf 108863999754296) (lf 7895918115861830975622)) (node (lf 134702322458773) (lf 7526956208386795044880) (lf 134702322458773) (lf 134702322458773)) (node (lf 16040681671) (lf 918828889500385324) (lf 16040681671) (lf 16040681671)) (node (lf 1071986469458493610) (lf 76974940848136) (lf 1071986469458493610) (lf 1071986469458493610))))) (node (node (node (node (lf 1106053) (lf 1958123) (lf 6493929528659879837704) (lf 1106053)) (node (lf 10330573028832560988168) (lf 3211639) (lf 127557308317776) (lf 10330573028832560988168)) (node (lf 93696104730989123407757334) (lf 7379472327789397770256) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12396716473473078755400) (lf 7896125293534955274286) (lf 12396716473473078755400) (lf 12396716473473078755400))) (node (node (lf 79791760533807327459983364) (lf 16577896665) (lf 8560226073697495678984) (lf 79791760533807327459983364)) (node (lf 1026915284114751620) (lf 878288799225069596) (lf 8707745999584586399782) (lf 1026915284114751620)) (node (lf 4094074925) (lf 7084324427007554584600) (lf 4094074925) (lf 4094074925)) (node (lf 103367511432038389123694614) (lf 8265096213702441074752) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 96216999387271) (lf 3277079) (lf 107762072190996) (lf 96216999387271)) (node (lf 97318390243469) (lf 94568939651116) (lf 9002947964452679057476) (lf 97318390243469)) (node (lf 8412670172896167502018) (lf 7822194192156302082076) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1810525) (lf 1071941932995690510) (lf 1810525) (lf 1810525))) (node (node (lf 117108257235091) (lf 3342661) (lf 9076590800270807924758) (lf 117108257235091)) (node (lf 7583834161) (lf 918844280247222339) (lf 7583834161) (lf 7583834161)) (node (lf 8560262142083443769480) (lf 7822284265248361283614) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 6778560549) (lf 936839992360697894) (lf 6778560549) (lf 6778560549)))) (node (node (node (lf 872488965) (lf 62129856716849) (lf 127552476479496) (lf 872488965)) (node (lf 972878684850667656) (lf 734170311808974864) (lf 6789149506826970382372) (lf 972878684850667656)) (node (lf 9076626847213796245654) (lf 7896017190651223769104) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5839167571) (lf 7896071253637961613364) (lf 5839167571) (lf 5839167571))) (node (node (lf 5033287691) (lf 1711431637323710524) (lf 6124994649384040972300) (lf 5033287691)) (node (lf 2617548809) (lf 954870333855924252) (lf 8707691961886615994416) (lf 2617548809)) (node (lf 4362592287) (lf 7379508360984463310872) (lf 4362592287) (lf 4362592287)) (node (lf 1777753) (lf 963882477960216652) (lf 1777753) (lf 1777753))) (node (node (lf 44531361898505) (lf 3440927) (lf 7969786154746709934100) (lf 44531361898505)) (node (lf 26941189349391) (lf 900818886352986164) (lf 8707836094666878156880) (lf 26941189349391)) (node (lf 14430036103) (lf 7527091322972686172188) (lf 14430036103) (lf 14430036103)) (node (lf 14832738461) (lf 10403102742) (lf 14832738461) (lf 14832738461))) (node (node (lf 7822230218758660702340) (lf 3244369) (lf 101166076067876) (lf 7822230218758660702340)) (node (lf 12282405043) (lf 1008918473160097859) (lf 12282405043) (lf 12282405043)) (node (lf 59928551661581) (lf 963857189192777758) (lf 59928551661581) (lf 59928551661581)) (node (lf 7047274535) (lf 891813891691561016) (lf 7047274535) (lf 7047274535)))) (node (node (node (lf 13221601413) (lf 16577880275) (lf 8707610875103090622472) (lf 13221601413)) (node (lf 990878240020267148) (lf 1008895936393117712) (lf 7969876235535350530084) (lf 990878240020267148)) (node (lf 12416639157) (lf 7896107262643771342864) (lf 12416639157) (lf 12416639157)) (node (lf 102762974708232082422267924) (lf 963869283820683316) (lf 102762974708232082422267924) (lf 102762974708232082422267924))) (node (node (lf 95117487743115) (lf 3260675) (lf 9076536751577721241612) (lf 95117487743115)) (node (lf 7046832137) (lf 900806791724818462) (lf 9002902917461288992816) (lf 7046832137)) (node (lf 11806208975238779568176) (lf 7896071238244798824472) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 14564384981) (lf 936833943771676680) (lf 14564384981) (lf 14564384981))) (node (node (lf 97316510998665) (lf 3408175) (lf 9076897043945958047764) (lf 97316510998665)) (node (lf 105015240155279) (lf 878307492667850806) (lf 105015240155279) (lf 105015240155279)) (node (lf 57730333745221) (lf 918820093407363100) (lf 57730333745221) (lf 57730333745221)) (node (lf 843877) (lf 11812429872) (lf 843877) (lf 843877))) (node (node (lf 87421443301511) (lf 3391835) (lf 129753513033766) (lf 87421443301511)) (node (lf 93089501971846011145191444) (lf 117660831318102) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8707854109071898132676) (lf 7527136367765052981292) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1908841) (lf 1071965573368102982) (lf 1908841) (lf 1908841)))) (node (node (node (lf 9597689991) (lf 1684411689229664342) (lf 8707691939896383438856) (lf 9597689991)) (node (lf 303139) (lf 900809545872900120) (lf 9076843009546522525732) (lf 303139)) (node (lf 1564861) (lf 7084252369413516525592) (lf 1564861) (lf 1564861)) (node (lf 9003002018649834406036) (lf 7896161326730020814902) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 7526974222789667537028) (lf 3195149) (lf 135249460641806) (lf 7526974222789667537028)) (node (lf 59926403964965) (lf 107212987826206) (lf 8560226100085774745656) (lf 59926403964965)) (node (lf 1728707) (lf 963853890657894424) (lf 1728707) (lf 1728707)) (node (lf 15101272217) (lf 936833944040112140) (lf 15101272217) (lf 15101272217))) (node (node (lf 14161207443) (lf 3391803) (lf 8560027923010472411158) (lf 14161207443)) (node (lf 3288719405) (lf 918839888039215168) (lf 3288719405) (lf 3288719405)) (node (lf 119310502125705) (lf 783713204097630238) (lf 119310502125705) (lf 119310502125705)) (node (lf 1990891) (lf 747687708499165220) (lf 1990891) (lf 1990891))) (node (node (lf 7896026205551422750854) (lf 3260777) (lf 129754720993336) (lf 7896026205551422750854)) (node (lf 9002839869819446395028) (lf 684626315713904656) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 130855844004038) (lf 963864885774172204) (lf 130855844004038) (lf 130855844004038)) (node (lf 7584194605) (lf 8707493781512778776584) (lf 7584194605) (lf 7584194605))))) (node (node (node (node (lf 1597573) (lf 16040911023) (lf 7674521149379438624776) (lf 1597573)) (node (lf 119307280507029) (lf 3342711) (lf 127557845188696) (lf 119307280507029)) (node (lf 105015777091751) (lf 774698308261478416) (lf 105015777091751) (lf 105015777091751)) (node (lf 14027432137) (lf 8265096203806836424750) (lf 14027432137) (lf 14027432137))) (node (node (lf 84122371432581) (lf 16577667257) (lf 8560262102494514708488) (lf 84122371432581)) (node (lf 3691372583) (lf 819740898585133084) (lf 8560226090190170095654) (lf 3691372583)) (node (lf 499757) (lf 7895981166252251250712) (lf 499757) (lf 499757)) (node (lf 135804250415303) (lf 1008911877164236864) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 11745239183) (lf 3424537) (lf 127553281785876) (lf 11745239183)) (node (lf 130304007577741) (lf 864786796906020910) (lf 9002983993249698086980) (lf 130304007577741)) (node (lf 8412670172895966150788) (lf 7527055294175667142684) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6510321693) (lf 738675560972320788) (lf 6510321693) (lf 6510321693))) (node (node (lf 99516339658901) (lf 3260743) (lf 8781478923887937257494) (lf 99516339658901)) (node (lf 97318524526737) (lf 954873085252239432) (lf 97318524526737) (lf 97318524526737)) (node (lf 1679563) (lf 7822320294045380313118) (lf 1679563) (lf 1679563)) (node (lf 15638241445) (lf 1098969578946330662) (lf 15638241445) (lf 15638241445)))) (node (node (node (lf 1409392645) (lf 7584194641) (lf 6125057697579801018376) (lf 1409392645)) (node (lf 253979) (lf 783715955024183312) (lf 9002758795676143108132) (lf 253979)) (node (lf 35737953558581) (lf 7379517363785671557136) (lf 35737953558581) (lf 35737953558581)) (node (lf 16309215443) (lf 7822320306140008218676) (lf 16309215443) (lf 16309215443))) (node (node (lf 7453250302387237781643) (lf 2015422) (lf 96766418878476) (lf 7453250302387237781643)) (node (lf 7046832167) (lf 1008892084880957468) (lf 7305793455477668479024) (lf 7046832167)) (node (lf 12953575607) (lf 8264952076524132401176) (lf 12953575607) (lf 12953575607)) (node (lf 53332287348809) (lf 1008923971792142422) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 44533509398541) (lf 3227941) (lf 7969822183543728963604) (lf 44533509398541)) (node (lf 25841409253391) (lf 963869282075697204) (lf 8781713147352444665944) (lf 25841409253391)) (node (lf 48933166964805) (lf 7379562406379015110684) (lf 48933166964805) (lf 48933166964805)) (node (lf 6376054815) (lf 828747553654112278) (lf 6376054815) (lf 6376054815))) (node (node (lf 17044108140563) (lf 3490133) (lf 118758262374436) (lf 17044108140563)) (node (lf 16308953267) (lf 112163273179212) (lf 16308953267) (lf 16308953267)) (node (lf 100344827939109294114947084) (lf 783720900679024684) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7986798631) (lf 1071957876786708536) (lf 7986798631) (lf 7986798631)))) (node (node (node (lf 7231862348606289805445) (lf 7852433461) (lf 7305703361494888349704) (lf 7231862348606289805445)) (node (lf 1302559) (lf 79172353941520) (lf 9002893903664964468772) (lf 1302559)) (node (lf 106115288703129) (lf 8265060158517142978576) (lf 106115288703129) (lf 106115288703129)) (node (lf 119311307530389) (lf 7822284278442500816950) (lf 119311307530389) (lf 119311307530389))) (node (node (lf 112711552835723) (lf 3326211) (lf 9002839847275296391180) (lf 112711552835723)) (node (lf 7181033515) (lf 918821190502998046) (lf 9076770958549554233392) (lf 7181033515)) (node (lf 869299194305118384) (lf 7822320290746845429784) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123709622509721) (lf 1071941932593037320) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 792713258540826760) (lf 3375413) (lf 101165136543766) (lf 792713258540826760)) (node (lf 131403384971431) (lf 954863182198366262) (lf 131403384971431) (lf 131403384971431)) (node (lf 48933703852041) (lf 963856089681149980) (lf 48933703852041) (lf 48933703852041)) (node (lf 843811) (lf 13154607172) (lf 843811) (lf 843811))) (node (node (lf 118207768879239) (lf 3318163) (lf 107763951239216) (lf 118207768879239)) (node (lf 101716973740197) (lf 5756068777307456864272) (lf 101716973740197) (lf 101716973740197)) (node (lf 8707854107422429315212) (lf 7527172396562072010796) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15638241481) (lf 1071975468972752984) (lf 15638241481) (lf 15638241481)))) (node (node (node (lf 10134610055) (lf 16577880279) (lf 7969876220142187741192) (lf 10134610055)) (node (lf 1351843) (lf 918841536568459288) (lf 7674638259462424887334) (lf 1351843)) (node (lf 1564851) (lf 8264843990133075312664) (lf 1564851) (lf 1564851)) (node (lf 1761367) (lf 963870383332311094) (lf 1761367) (lf 1761367))) (node (node (lf 7527046286980976582788) (lf 3211535) (lf 6789194530728616263694) (lf 7527046286980976582788)) (node (lf 59926403915789) (lf 819749701120606252) (lf 9002983986652628320312) (lf 59926403915789)) (node (lf 97926090784102505085681668) (lf 6715326497336932417564) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 761931) (lf 1071941932861472780) (lf 761931) (lf 761931))) (node (node (lf 46730922074131) (lf 3522875) (lf 6789149499130388987926) (lf 46730922074131)) (node (lf 4362477615) (lf 954868679756505152) (lf 4362477615) (lf 4362477615)) (node (lf 114912455598217) (lf 7896017198347805163550) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990819) (lf 891802896575283236) (lf 1990819) (lf 1990819))) (node (node (lf 48929945346069) (lf 3244397) (lf 114362363281476) (lf 48929945346069)) (node (lf 31339772796967) (lf 7379400270195359711248) (lf 31339772796967) (lf 31339772796967)) (node (lf 130855441318030) (lf 7379517380278345973806) (lf 130855441318030) (lf 130855441318030)) (node (lf 130307900154029) (lf 7674485120582419595272) (lf 130307900154029) (lf 130307900154029))))) (node (node (node (node (lf 1597575) (lf 7584211053) (lf 90169080578056) (lf 1597575)) (node (lf 101715094446217) (lf 3375485) (lf 129757942218856) (lf 101715094446217)) (node (lf 135801968418983) (lf 7527055287578597376016) (lf 135801968418983) (lf 135801968418983)) (node (lf 14027399313) (lf 1008901981559586862) (lf 14027399313) (lf 14027399313))) (node (node (lf 684626317392527492) (lf 15638143161) (lf 9003074032256896827400) (lf 684626317392527492)) (node (lf 127005875364007) (lf 878307490923020316) (lf 9002983976757023670310) (lf 127005875364007)) (node (lf 12953559197) (lf 6715398552731947221016) (lf 12953559197) (lf 12953559197)) (node (lf 118211661586583) (lf 7896161336625625464904) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 11745222791) (lf 3375389) (lf 6493992585651732906004) (lf 11745222791)) (node (lf 6936768500368374268044) (lf 1008901984982138926) (lf 8560226107782356140102) (lf 6936768500368374268044)) (node (lf 12027736550504451858498) (lf 7084360458003596869660) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 761933) (lf 882790749048438804) (lf 761933) (lf 761933))) (node (node (lf 117110136316053) (lf 3424585) (lf 8707745990788493377558) (lf 117110136316053)) (node (lf 105564995961004) (lf 109962102440008) (lf 105564995961004) (lf 105564995961004)) (node (lf 1663115) (lf 7822338308443889827870) (lf 1663115) (lf 1663115)) (node (lf 16443547845) (lf 891809493645049904) (lf 16443547845) (lf 16443547845)))) (node (node (node (lf 4630683653) (lf 7584161841) (lf 8560027915313891016712) (lf 4630683653)) (node (lf 1269899) (lf 864780748316999696) (lf 8560081973902582349860) (lf 1269899)) (node (lf 35737953558553) (lf 819734304535265296) (lf 35737953558553) (lf 35737953558553)) (node (lf 1744981) (lf 7822338320538517733428) (lf 1744981) (lf 1744981))) (node (node (lf 15944059559941) (lf 925761) (lf 127552744914956) (lf 15944059559941)) (node (lf 3825606693) (lf 774708756708950046) (lf 8707746005082144538672) (lf 3825606693)) (node (lf 12819292335) (lf 7527091320773662916632) (lf 12819292335) (lf 12819292335)) (node (lf 53332287332377) (lf 698140414741495816) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 10035389090457605750792) (lf 3227943) (lf 7305793440084505690132) (lf 10035389090457605750792)) (node (lf 91277957943850287122169894) (lf 1008905279020490804) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 57729796874311) (lf 864776897878818844) (lf 57729796874311) (lf 57729796874311)) (node (lf 6510288977) (lf 1044920335768289302) (lf 6510288977) (lf 6510288977))) (node (node (lf 47832447000599) (lf 3424599) (lf 134151425392676) (lf 47832447000599)) (node (lf 31339638579237) (lf 1008922871206674499) (lf 31339638579237) (lf 31339638579237)) (node (lf 112713566560397) (lf 8264952087519248678956) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638257863) (lf 1044942876092203076) (lf 15638257863) (lf 15638257863)))) (node (node (node (lf 2617319431) (lf 134706483601589) (lf 8707655911099364409352) (lf 2617319431)) (node (lf 10551960982613777399830) (lf 878287699444989976) (lf 8707755005684329529380) (lf 10551960982613777399830)) (node (lf 864792845495992472) (lf 8265105194513416765456) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 121510599237781) (lf 7527172402059630149686) (lf 121510599237781) (lf 121510599237781))) (node (node (lf 95118293082253) (lf 3514795) (lf 6789077437138304417806) (lf 95118293082253)) (node (lf 15772000427) (lf 963859941058854942) (lf 8560172056890246201400) (lf 15772000427)) (node (lf 106115490054320) (lf 7822338305145354944536) (lf 106115490054320) (lf 106115490054320)) (node (lf 123709622493385) (lf 698140415009931276) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 936845489248256136) (lf 3522869) (lf 118757322850326) (lf 936845489248256136)) (node (lf 131403384938639) (lf 963877534855512118) (lf 131403384938639) (lf 131403384938639)) (node (lf 99135164195684672269221896) (lf 7822194193255813709854) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925349) (lf 14496235547) (lf 1925349) (lf 1925349))) (node (node (lf 100615985488007) (lf 3514795) (lf 127555160834096) (lf 100615985488007)) (node (lf 101716973625493) (lf 6641512492847125954576) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027415695) (lf 900814490990870572) (lf 14027415695) (lf 14027415695)) (node (lf 16040960235) (lf 1108013062084804712) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 13355901063) (lf 2023607) (lf 9076680864566774104072) (lf 13355901063)) (node (lf 1351717) (lf 963853888912908312) (lf 8781442903887011250214) (lf 1351717)) (node (lf 1466523) (lf 7526983234382605828120) (lf 1466523) (lf 1466523)) (node (lf 48934106488855) (lf 7896107289032050409536) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 25840603750407) (lf 3457297) (lf 6124994653782087483412) (lf 25840603750407)) (node (lf 90673421238059478307651596) (lf 918828892922937388) (lf 7674737355146901635140) (lf 90673421238059478307651596)) (node (lf 117111747322053) (lf 7895918118056491204636) (lf 117111747322053) (lf 117111747322053)) (node (lf 12765570287955020955674) (lf 10403037198) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 46732801155093) (lf 3440961) (lf 6789194535126662774806) (lf 46732801155093)) (node (lf 62126769446959) (lf 1008911880586788928) (lf 62126769446959) (lf 62126769446959)) (node (lf 128107668971721) (lf 7379517371482252951582) (lf 128107668971721) (lf 128107668971721)) (node (lf 7852597349) (lf 1071946881670430756) (lf 7852597349) (lf 7852597349))) (node (node (lf 31337759285257) (lf 3244399) (lf 134153572876356) (lf 31337759285257)) (node (lf 65424767508519) (lf 702640714223419408) (lf 65424767508519) (lf 65424767508519)) (node (lf 44535388905489) (lf 7379562416274619760686) (lf 44535388905489) (lf 44535388905489)) (node (lf 1067481769849749676) (lf 7305577260705321746440) (lf 1067481769849749676) (lf 1067481769849749676)))))) (node (node (node (node (node (lf 90119) (lf 62129856929839) (lf 9002677715489687502856) (lf 90119)) (node (lf 10330573011789929414664) (lf 3195253) (lf 129755660517446) (lf 10330573011789929414664)) (node (lf 93696104730989123407855654) (lf 711647913478176784) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53331750363153) (lf 8265042160611307880494) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 40133852274697) (lf 16577781975) (lf 9002902895471056437256) (lf 40133852274697)) (node (lf 125905692565637) (lf 83570400452632) (lf 8560118003799113007142) (lf 125905692565637)) (node (lf 4362575917) (lf 6420241640352802766872) (lf 4362575917) (lf 4362575917)) (node (lf 103367511432038939215151126) (lf 8265060184905422045248) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 96216999387275) (lf 3227925) (lf 91269397528596) (lf 96216999387275)) (node (lf 95119232770189) (lf 963877534184423468) (lf 7969930296323065118788) (lf 95119232770189)) (node (lf 125908377247941) (lf 7084324429206577840156) (lf 125908377247941) (lf 125908377247941)) (node (lf 1728667) (lf 891797947900542990) (lf 1728667) (lf 1728667))) (node (node (lf 83418980840616371656237060) (lf 3227973) (lf 8707655918795945803798) (lf 83418980840616371656237060)) (node (lf 35737416605713) (lf 105560633008192) (lf 35737416605713) (lf 35737416605713)) (node (lf 7969930299079227113608) (lf 819742001116659742) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315693605) (lf 828753601303609382) (lf 7315693605) (lf 7315693605)))) (node (node (node (lf 1597587) (lf 62129856913457) (lf 108860778528776) (lf 1597587)) (node (lf 972861642219094152) (lf 3506557) (lf 135255903092846) (lf 972861642219094152)) (node (lf 7010591510958326464662) (lf 7379508356586416799760) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709085524113) (lf 819754095744565300) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 900803498022609028) (lf 135255501242552) (lf 81373255860236) (lf 900803498022609028)) (node (lf 8486322024707295297670) (lf 918841536836894748) (lf 7305739412282139934768) (lf 8486322024707295297670)) (node (lf 1564735) (lf 783709905562746904) (lf 1564735) (lf 1564735)) (node (lf 1108004270019068054) (lf 1008916275210747976) (lf 1108004270019068054) (lf 1108004270019068054))) (node (node (lf 26939175854093) (lf 3522845) (lf 9002758786880050085908) (lf 26939175854093)) (node (lf 8707709976289488437388) (lf 864790095440904244) (lf 9003074066341757288518) (lf 8707709976289488437388)) (node (lf 14430052551) (lf 810733702350274588) (lf 14430052551) (lf 14430052551)) (node (lf 15101304989) (lf 1071941933398343700) (lf 15101304989) (lf 15101304989))) (node (node (lf 6641530511650192507012) (lf 3539277) (lf 8781695096670051434518) (lf 6641530511650192507012)) (node (lf 1466419) (lf 954875284275494988) (lf 1466419) (lf 1466419)) (node (lf 59928820162629) (lf 8265096195010743402526) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449944167) (lf 1098975076504469552) (lf 7449944167) (lf 7449944167)))) (node (node (node (lf 13221568645) (lf 7986913395) (lf 7231871349203642138632) (lf 13221568645)) (node (lf 85837127663780156267462668) (lf 918813493921603600) (lf 8707691955289546227748) (lf 85837127663780156267462668)) (node (lf 4362543129) (lf 864770300809052176) (lf 4362543129) (lf 4362543129)) (node (lf 102762974726248130400632900) (lf 8265096207105371308084) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 81000833945388945089052676) (lf 3195139) (lf 8560027917512914272268) (lf 81000833945388945089052676)) (node (lf 7046733833) (lf 878301993499017246) (lf 7969885249331675054128) (lf 7046733833)) (node (lf 1564831) (lf 7379562404179991855128) (lf 1564831) (lf 1564831)) (node (lf 12691792317210438467608) (lf 828747552714588168) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 97316511015049) (lf 3457325) (lf 8560181044298291658772) (lf 97316511015049)) (node (lf 105015240155303) (lf 107214464221236) (lf 105015240155303) (lf 105015240155303)) (node (lf 48933703852101) (lf 900805694897848348) (lf 48933703852101) (lf 48933703852101)) (node (lf 15101296856) (lf 11007123492) (lf 15101296856) (lf 15101296856))) (node (node (lf 87421443301523) (lf 3293529) (lf 114360350015526) (lf 87421443301523)) (node (lf 64325255864357) (lf 1008923977362178134) (lf 64325255864357) (lf 64325255864357)) (node (lf 130306960629957) (lf 8264961094718503436332) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577781959) (lf 972886377069330459) (lf 16577781959) (lf 16577781959)))) (node (node (node (lf 2617434119) (lf 1103514964915290292) (lf 7305739390291907379208) (lf 2617434119)) (node (lf 87421510402190) (lf 864780748853870616) (lf 9076770951952484466724) (lf 87421510402190)) (node (lf 516123) (lf 6420169582758764707864) (lf 516123) (lf 516123)) (node (lf 134704470204565) (lf 7896125297933001785398) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 112711552835717) (lf 3260681) (lf 114358739402766) (lf 112711552835717)) (node (lf 26941055131685) (lf 1008913529518686238) (lf 8560181064089500958776) (lf 26941055131685)) (node (lf 1614019) (lf 8265096191712208519192) (lf 1614019) (lf 1614019)) (node (lf 14564368537) (lf 828747552983023628) (lf 14564368537) (lf 14564368537))) (node (node (lf 12013707411) (lf 3506487) (lf 6493992586751244533782) (lf 12013707411)) (node (lf 8781505959783715618958) (lf 900825489529700416) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128107132035271) (lf 7822203200455068467230) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990887) (lf 15973179502) (lf 1990887) (lf 1990887))) (node (node (lf 7896026205551489900690) (lf 3178857) (lf 114361557975096) (lf 7896026205551489900690)) (node (lf 6936804533563976614036) (lf 7822104113566684741648) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 13624729743) (lf 8265096202707324796972) (lf 13624729743) (lf 13624729743)) (node (lf 1941613) (lf 6493884492663606050824) (lf 1941613) (lf 1941613))))) (node (node (node (node (lf 1138821) (lf 16040943791) (lf 6789077433839769534472) (lf 1138821)) (node (lf 10330573028832560971784) (lf 3252619) (lf 129756331606096) (lf 10330573028832560971784)) (node (lf 93696104730988573316399126) (lf 7527046280379342618640) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12396644407632368042000) (lf 8265060175009817395246) (lf 12396644407632368042000) (lf 12396644407632368042000))) (node (node (lf 84122371432583) (lf 16577896633) (lf 8707800026287440527368) (lf 84122371432583)) (node (lf 1026919682161262724) (lf 774708756574732316) (lf 9002893904764476096550) (lf 1026919682161262724)) (node (lf 4094074909) (lf 7379472332187444281368) (lf 4094074909) (lf 4094074909)) (node (lf 119311441748167) (lf 954868681635692608) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 9731956871) (lf 3326231) (lf 108861583835156) (lf 9731956871)) (node (lf 130304007577765) (lf 107213927350316) (lf 9076734940747651481668) (lf 130304007577765)) (node (lf 7822338331541218279556) (lf 7895981168451274506268) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6510321749) (lf 1098963530759962638) (lf 6510321749) (lf 6510321749))) (node (node (lf 99516339626131) (lf 3162439) (lf 7305739397988488773654) (lf 99516339626131)) (node (lf 7583703057) (lf 918844288233209928) (lf 7583703057) (lf 7583703057)) (node (lf 8560262142083443753096) (lf 7896071241543333707806) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906709733) (lf 972868789379727398) (lf 15906709733) (lf 15906709733)))) (node (node (node (lf 1409359877) (lf 7584194665) (lf 129751499767816) (lf 1409359877)) (node (lf 972878684850651272) (lf 734172510832263184) (lf 7231871364596804927524) (lf 972878684850651272)) (node (lf 9076653869361651826838) (lf 8264952072126085890064) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14430150867) (lf 8265006135112823734324) (lf 14430150867) (lf 14430150867))) (node (node (lf 9597722763) (lf 16577847487) (lf 6789077436038792790028) (lf 9597722763)) (node (lf 7046750245) (lf 963856087935901724) (lf 8781478938181588418608) (lf 7046750245)) (node (lf 4228309039) (lf 7527082313574408159256) (lf 4228309039) (lf 4228309039)) (node (lf 53332287348821) (lf 1008918474234003532) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 44533509398543) (lf 3473695) (lf 7231952420594004721684) (lf 44533509398543)) (node (lf 26941189316623) (lf 918833290969448500) (lf 9002983999846767853648) (lf 26941189316623)) (node (lf 8486466154191170060422) (lf 7896026204447548293148) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1008927826794610844) (lf 738675561106538518) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 7822230220957683957892) (lf 3375445) (lf 107763145932836) (lf 7822230220957683957892)) (node (lf 12148170899) (lf 112157702848547) (lf 12148170899) (lf 12148170899)) (node (lf 100344827939109294114947140) (lf 1008893185466564638) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7986864231) (lf 936849887965347896) (lf 7986864231) (lf 7986864231)))) (node (node (node (lf 11074183301) (lf 16577880243) (lf 9002758780282980319240) (lf 11074183301)) (node (lf 990895282651873428) (lf 1008885487811190800) (lf 8560172045895129923620) (lf 990895282651873428)) (node (lf 106115288719513) (lf 8265042144118633463824) (lf 106115288719513) (lf 106115288719513)) (node (lf 102762974726248130400518164) (lf 1008905280094470196) (lf 102762974726248130400518164) (lf 102762974726248130400518164))) (node (node (lf 112709673787531) (lf 3285391) (lf 7231871351402665394188) (lf 112709673787531)) (node (lf 7046897673) (lf 900806791725080606) (lf 8560262124484747264048) (lf 7046897673)) (node (lf 106115691389105) (lf 8265006119719660945432) (lf 106115691389105) (lf 106115691389105)) (node (lf 119311441764505) (lf 972862740790706184) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 114908697043081) (lf 3440943) (lf 90170020102166) (lf 114908697043081)) (node (lf 131404458762415) (lf 900819985864613942) (lf 131404458762415) (lf 131404458762415)) (node (lf 48933166948361) (lf 7896161312436369653788) (lf 48933166948361) (lf 48933166948361)) (node (lf 942181) (lf 12348489755) (lf 942181) (lf 942181))) (node (node (lf 100615985504407) (lf 3440987) (lf 134151559610406) (lf 100615985504407)) (node (lf 93091568025198314593337380) (lf 123156241973344) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8117504253868195217548) (lf 7896071249239915102252) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584161865) (lf 1044949473161969744) (lf 7584161865) (lf 7584161865)))) (node (node (node (lf 10134560903) (lf 13798700558169410289718) (lf 9002839845076273135624) (lf 10134560903)) (node (lf 319523) (lf 900803493190197272) (lf 9003074047650059616292) (lf 319523)) (node (lf 1548467) (lf 7379400274593406222360) (lf 1548467) (lf 1548467)) (node (lf 9002984002601856041108) (lf 8265096208204882935862) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 7527046280383705464964) (lf 3244301) (lf 7231862345302922264590) (lf 7527046280383705464964)) (node (lf 26941055082509) (lf 783720904101576748) (lf 8707800052675719594040) (lf 26941055082509)) (node (lf 1613893) (lf 1008889886931681304) (lf 1613893) (lf 1613893)) (node (lf 14564270233) (lf 972862741059141644) (lf 14564270233) (lf 14564270233))) (node (node (lf 7748434236364146507923) (lf 3440955) (lf 8707601875600417259542) (lf 7748434236364146507923)) (node (lf 35737416622125) (lf 918839882200670272) (lf 35737416622125) (lf 35737416622125)) (node (lf 128106595147913) (lf 7084360459103108497438) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925315) (lf 792723704772952100) (lf 1925315) (lf 1925315))) (node (node (lf 1253401) (lf 3309929) (lf 134152767569976) (lf 1253401)) (node (lf 9002857884217955877012) (lf 6346382602065745772560) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 114362766901390) (lf 1008900882047959084) (lf 114362766901390) (lf 114362766901390)) (node (lf 62129722466349) (lf 5460875831733246869512) (lf 62129722466349) (lf 62129722466349))))) (node (node (node (node (lf 1138823) (lf 16040911023) (lf 8559964864919107715080) (lf 1138823)) (node (lf 101715094462601) (lf 3449251) (lf 129756868477016) (lf 101715094462601)) (node (lf 101717107859607) (lf 6641611572038928285712) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101206733) (lf 954858786031042606) (lf 15101206733) (lf 15101206733))) (node (node (lf 110510650499205) (lf 16443580633) (lf 8707836055084459556872) (lf 110510650499205)) (node (lf 3691307015) (lf 878301993364799516) (lf 8707800042780114944038) (lf 3691307015)) (node (lf 499741) (lf 8264916047727113371672) (lf 499741) (lf 499741)) (node (lf 119311441649815) (lf 7822338331533634011208) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 10671480971) (lf 3473689) (lf 129752305074196) (lf 10671480971)) (node (lf 103915460010125) (lf 878307492130979886) (lf 8707908145663846449220) (lf 103915460010125)) (node (lf 1630279) (lf 7895990175650529263644) (lf 1630279) (lf 1630279)) (node (lf 6241820749) (lf 747682760227078164) (lf 6241820749) (lf 6241820749))) (node (node (lf 117108525703317) (lf 3293511) (lf 9002839852772854530070) (lf 117108525703317)) (node (lf 106114751783057) (lf 963880277192015939) (lf 106114751783057) (lf 106114751783057)) (node (lf 15772262603) (lf 7896107270340352737310) (lf 15772262603) (lf 15772262603)) (node (lf 16443613413) (lf 1107976778201088038) (lf 16443613413) (lf 16443613413)))) (node (node (node (lf 2483134469) (lf 7584194609) (lf 6493992579054663139336) (lf 2483134469)) (node (lf 1286299) (lf 810737552788455440) (lf 6789194542823244169252) (lf 1286299)) (node (lf 3825655861) (lf 7527091316375616405520) (lf 3825655861) (lf 3825655861)) (node (lf 14430134419) (lf 7896107282434980642868) (lf 14430134419) (lf 14430134419))) (node (node (lf 1155085) (lf 1949886) (lf 101164465455116) (lf 1155085)) (node (lf 3825524745) (lf 89620667564060) (lf 7674728336952530599984) (lf 3825524745)) (node (lf 12953575599) (lf 810731503327019032) (lf 12953575599) (lf 12953575599)) (node (lf 53332287348761) (lf 698134917183275016) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 44533509398537) (lf 3309861) (lf 8560117993903508357140) (lf 44533509398537)) (node (lf 61026049810447) (lf 963877534721294388) (lf 61026049810447) (lf 61026049810447)) (node (lf 57729259987013) (lf 7822284264148849655836) (lf 57729259987013) (lf 57729259987013)) (node (lf 1843297) (lf 882790749182656534) (lf 1843297) (lf 1843297))) (node (node (lf 47830433718291) (lf 3539285) (lf 127554355527716) (lf 47830433718291)) (node (lf 16308920467) (lf 963886874261880867) (lf 16308920467) (lf 16308920467)) (node (lf 100344827939109294114897932) (lf 7084360466799689891884) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 6912794663) (lf 891820488761327684) (lf 6912794663) (lf 6912794663)))) (node (node (node (lf 1105927) (lf 13724904574675183108148) (lf 7674638242969750470664) (lf 1105927)) (node (lf 34636696838159) (lf 107212048302096) (lf 9076680879959936892964) (lf 34636696838159)) (node (lf 12953526453) (lf 918813496337596432) (lf 12953526453) (lf 12953526453)) (node (lf 134704470319301) (lf 7896071254737473241142) (lf 134704470319301) (lf 134704470319301))) (node (node (lf 86321394720901) (lf 3350935) (lf 8707800028486463782924) (lf 86321394720901)) (node (lf 90068884478223274941366282) (lf 954852741804097566) (lf 9003056039848619868208) (lf 90068884478223274941366282)) (node (lf 106115624304824) (lf 7896107267041817853976) (lf 106115624304824) (lf 106115624304824)) (node (lf 14564384969) (lf 1098963530357309448) (lf 14564384969) (lf 14564384969))) (node (node (lf 936828446616682632) (lf 3391797) (lf 107762206408726) (lf 936828446616682632)) (node (lf 131403384971407) (lf 954870335600754742) (lf 131403384971407) (lf 131403384971407)) (node (lf 57729796874249) (lf 1008892085954936860) (lf 57729796874249) (lf 57729796874249)) (node (lf 942187) (lf 13288128539) (lf 942187) (lf 942187))) (node (node (lf 118209782161559) (lf 3375457) (lf 108863462883376) (lf 118209782161559)) (node (lf 101716973740181) (lf 5829855753602429288464) (lf 101716973740181) (lf 101716973740181)) (node (lf 8707854109071898083468) (lf 7822320301741961707564) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 128108541542600) (lf 1098997066737025112) (lf 128108541542600) (lf 128108541542600)))) (node (node (node (lf 11208351879) (lf 16577880247) (lf 8560172030501967134728) (lf 11208351879)) (node (lf 1368227) (lf 954852741401444376) (lf 7969786164642314584102) (lf 1368227)) (node (lf 1564843) (lf 702645112269930520) (lf 1564843) (lf 1564843)) (node (lf 48934106587159) (lf 1008906379606097974) (lf 48934106587159) (lf 48934106587159))) (node (node (lf 1171471) (lf 3244303) (lf 7674638246268285353998) (lf 1171471)) (node (lf 90671650296583557193433100) (lf 864785697394393132) (lf 8707908139066776682552) (lf 90671650296583557193433100)) (node (lf 97926681079912863791333380) (lf 7084261378811794538524) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 778315) (lf 1098963530625744908) (lf 778315) (lf 778315))) (node (node (lf 46731190509587) (lf 3350935) (lf 7231871356900223533078) (lf 46731190509587)) (node (lf 3288719377) (lf 954870336271843392) (lf 3288719377) (lf 3288719377)) (node (lf 128107668906181) (lf 8264952079822667284510) (lf 128107668906181) (lf 128107668906181)) (node (lf 8929278100447367282850) (lf 972867689868099620) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 31337759301641) (lf 3309933) (lf 118760409858116) (lf 31337759301641)) (node (lf 65424767508531) (lf 7526974222785304559632) (lf 65424767508531) (lf 65424767508531)) (node (lf 1712209) (lf 7896026214343152943150) (lf 1712209) (lf 1712209)) (node (lf 130307497500845) (lf 5534689829625983565832) (lf 130307497500845) (lf 130307497500845))))) (node (node (node (node (lf 1204363) (lf 62129856946257) (lf 91268592222216) (lf 1204363)) (node (lf 119307280490633) (lf 3391869) (lf 134155988795496) (lf 119307280490633)) (node (lf 135801968418967) (lf 7895990169053459496976) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101206673) (lf 7084369478396991160372) (lf 15101206673) (lf 15101206673))) (node (node (lf 7379382255801213173892) (lf 135256306680024) (lf 9003083039456151584776) (lf 7379382255801213173892)) (node (lf 819750800901554310) (lf 900805692213452828) (lf 8707908129171172032550) (lf 819750800901554310)) (node (lf 12685058221) (lf 7084333434206809341976) (lf 12685058221) (lf 12685058221)) (node (lf 135804116164759) (lf 8265096218100487585864) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 11745353871) (lf 3391773) (lf 7969732111551181389844) (lf 11745353871)) (node (lf 8707709976289488486564) (lf 1008913530592428078) (lf 8707800060372300988486) (lf 8707709976289488486564)) (node (lf 12027664485213765386246) (lf 7379508363183486566428) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 6241755165) (lf 891797948303196180) (lf 6241755165) (lf 6241755165))) (node (node (lf 99516339626117) (lf 3375437) (lf 8560226081394077073430) (lf 99516339626117)) (node (lf 97318457409680) (lf 109958679560259) (lf 97318457409680) (lf 97318457409680)) (node (lf 1679437) (lf 7896125284738862252062) (lf 1679437) (lf 1679437)) (node (lf 16443547813) (lf 936845489918836784) (lf 16443547813) (lf 16443547813)))) (node (node (node (lf 4630814725) (lf 62129454063665) (lf 8707601867903835865096) (lf 4630814725)) (node (lf 1286173) (lf 864770297789153296) (lf 8707655926492527198244) (lf 1286173)) (node (lf 3825655833) (lf 7379562399781945344016) (lf 3825655833) (lf 3825655833)) (node (lf 64327403610181) (lf 7896125296833490157620) (lf 64327403610181) (lf 64327403610181))) (node (node (lf 24740957921293) (lf 794689) (lf 129751768203276) (lf 24740957921293)) (node (lf 3288637449) (lf 810737553727979550) (lf 8781532981377116962864) (lf 3288637449)) (node (lf 12819292319) (lf 7822239225953552613400) (lf 12819292319) (lf 12819292319)) (node (lf 48933972287513) (lf 10402988040) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 10035389090457605734408) (lf 3326247) (lf 7674728321559367811092) (lf 10035389090457605734408)) (node (lf 91277957880799342247591950) (lf 1008913530995081268) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 44535120453641) (lf 7527172387765978988572) (lf 44535120453641) (lf 44535120453641)) (node (lf 12986944728738600517712) (lf 1071941933532561430) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 30238650327059) (lf 3490135) (lf 135250937036836) (lf 30238650327059)) (node (lf 31339638579221) (lf 116559172206676) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510062301381) (lf 810742498443296812) (lf 121510062301381) (lf 121510062301381)) (node (lf 15638257831) (lf 1062957274601717828) (lf 15638257831) (lf 15638257831)))) (node (node (node (lf 4764803079) (lf 16443547861) (lf 8781442887394336833544) (lf 4764803079)) (node (lf 10551960982613777399822) (lf 711652308504789016) (lf 9002902910864219226148) (lf 10551960982613777399822)) (node (lf 499763) (lf 963849492611383312) (lf 499763) (lf 499763)) (node (lf 134704738771141) (lf 7822320307239519846454) (lf 134704738771141) (lf 134704738771141))) (node (node (lf 112710479126669) (lf 3547567) (lf 90169483231246) (lf 112710479126669)) (node (lf 11745452171) (lf 963857187447791646) (lf 8707746009480191049784) (lf 11745452171)) (node (lf 565315) (lf 7896125281440327368728) (lf 565315) (lf 565315)) (node (lf 15101272277) (lf 10403020812) (lf 15101272277) (lf 15101272277))) (node (node (lf 936845489248239752) (lf 3359031) (lf 127553416003606) (lf 936845489248239752)) (node (lf 7010555477762724118670) (lf 1008906383028650038) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912455614661) (lf 7895981169550786134046) (lf 114912455614661) (lf 114912455614661)) (node (lf 1990885) (lf 14496784472) (lf 1990885) (lf 1990885))) (node (node (lf 118208171532423) (lf 3162467) (lf 129754184122416) (lf 118208171532423)) (node (lf 134702591025317) (lf 6715299469142098378768) (lf 134702591025317) (lf 134702591025317)) (node (lf 16040730823) (lf 7822338316140471222316) (lf 16040730823) (lf 16040730823)) (node (lf 15906726091) (lf 1108016360619688046) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 13356032135) (lf 16577781975) (lf 7674737322161552801800) (lf 13356032135)) (node (lf 3557138469) (lf 1008895936929988632) (lf 9002803832771928522790) (lf 3557138469)) (node (lf 1400987) (lf 7822131139562495524888) (lf 1400987) (lf 1400987)) (node (lf 65426915254295) (lf 8265042170506912530496) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 9961376916589078724614) (lf 3490065) (lf 7674521155976508391444) (lf 9961376916589078724614)) (node (lf 90673421238059478307602444) (lf 918841537910636588) (lf 7969885260326791331908) (lf 90673421238059478307602444)) (node (lf 125907840344261) (lf 8264852999531353325596) (lf 125907840344261) (lf 125907840344261)) (node (lf 1810643) (lf 738675560569667598) (lf 1810643) (lf 1810643))) (node (node (lf 46732801187861) (lf 3506497) (lf 7231916392896497319958) (lf 46732801187861)) (node (lf 62125695688721) (lf 1008911876090257472) (lf 62125695688721) (lf 62125695688721)) (node (lf 119311039013001) (lf 7527091324072197799966) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047258181) (lf 1098968479434702884) (lf 7047258181) (lf 7047258181))) (node (node (lf 48929945329673) (lf 3285391) (lf 135253084520516) (lf 48929945329673)) (node (lf 65424767508503) (lf 6715326490739862650896) (lf 65424767508503) (lf 65424767508503)) (node (lf 62128917192781) (lf 7527136368864564609070) (lf 62128917192781) (lf 62128917192781)) (node (lf 130307833036972) (lf 7674512142180183867400) (lf 130307833036972) (lf 130307833036972)))))))
set_option maxRecDepth 524288 in
private def p40544 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x527e0199484a9370144a4d549d8f7e4f6aa4dc5770a2552664748977133250baa4bc4e10f6619ec291549586964f5aa49c223014952462638268a91f003400e879d0cbe144aa46c6610351522e1888303090152269cc8990a90f0c542e580eea90b137c3c4863f09f1505e2748565282d520e36794818c5e1a9aa3fc64109f151ee26f80690a6e1a04a3c947b038551f63ce865f2831277e27389dea8f724344ca54798f661a042915477843251d603780a2885f1f1c039852e885b10b423a842ea8e707a40f380110226027a47bca0f11ed51c63b9876728df1a5c297546d802200340f1546b801a0792486c9ff121951a62c180a4a8cf187c3a243f190f621f40f343ed87e211bc1f653978a4e1a8a506c7230e89278603f939690db1d6443689e1143628329d3c4c5274d5196020809d002e03ba0f5c1eb221607fc8f441eb83fa080c88941e783d600640f353d990fa4f62a31d46328ca46dc16191eaa8cb0b1c16791aca8c740b481182c5203951867fc903107964072a2fc27500960a22a2ec445086e110465c545b8b2a17baa2cc165034d200e374874a8fff200c3ae87fea8af1d1c2bf8748a8ab28944a3ca05128d514e1698340a8a31e8414846598cb21c2aa27c0af01d509ae239846d04d5045e08b8028a89b20142f642a7897e130c15349a782ca0792480c9010b6626044d3544b8f324e1aa24c1650359511e0578120a88b4dfc240884f07714dde11c93770e15510e13b94418f920a9aa1fc745287b1c042f6543b89ce1c8c392851492eb11ac4c0897492c7285c4b153a989864ea2128c23704a150e605780eca86f18c44284a079436281aa1ac27905b600a2a19c4b709a550c600d8776a85f1edc290c4e10a4150b6270806b0a4528264ff8a08a8570eb4240542984322322a13c47308fe0c72a12c0510351508e13b87c50eed1a4e0b686930c7550863e2807105454ffe03693fea83f286c471498f931e2864470541d944626ce50b89b2a837206409085eea833139c2bc9417808e144aa0ac777109a1c2a9c8c26d27220a0227bc4df09ed1476270851ca82728644c75411a822504c8e582a9236d504e16082b5235150468d591dd055e4702a07c7030e12173aa06c06f013d502e03680730bdd50265f48bdf03822f5aa03c07f0bdd501626f877f0a9213daa01c5950b9d5006425870aa7ff0b640598120a7fb4ff409a812721cd4ff6850812f21754fee0b281a881eb131c45b40f181e2003c07a53f98c0204ea9a9c4bf26a54fde39484fd0b9d4fd644488b4a7e708d425881b904b916de25d93e884d308e413445b38b661bd42db53f1897622da9f7c735046a06ec12d93ed8d0e4fae46c892c89bb33bc45e8cce8363166c40688b708ee1f920d5c1ab002206c226dc275008a1e7c1ef828e814f137423684da814b029c00680a4919301bc05248c780a2143a2ddc00b1192231a058c0b10b7603ba9f4c87311694e061c99380922b285c48a53e7898a22e29f2c7930a194f8e3ca87d6a7c34ee447353df84ee0a8a9edc27727b54f7613b87cb05454f6e20b82a4a7b3130445946638cae198c38553d784ee1efc15153d58e52174a9e9c86311494f4627485670f7a14ba9e7c3ad0851271602881ac919f233c4e286c4a79b05940f453cb84ee0a7a9e2c4e727894f26273827500a600a29e3c62f0e154f1628a86150a25171e3cc85c70a194f0e394870a920b286c48249fb943227ea469c8d314151a762ec869d0e153c36786870aa7831e840298510a77f27544c553bd8cea1b1249cc64119a9235e46b8938816b08f405a53bb868e0d1424053b993fe27129dbc7250b2a185c2e749298bc2177c1b241a1834224a29dac2a70f8a1f2445c53b38f920a929d8c277054d4ebe0b281e2a75b128c12741a19456275a0c8c1a1032200a29d5c18d033600a2127c72b049d4ea611c811f04d54e4e11b9392a74f206445b53a584ee1f2c15353a3893a13629d0c7250c42173a9cfc49b09ad4e764c388ef941e23ba9cdc18513eb2624484c9ff1211257650789f491bf237c4ae5399943626129cbc7cb054926e651589b8a72b23fc4ec4945944225124dfc9dd137d236646c89bca7271cb424e8250a723262c4ea8936a71f1b149c6c9851436270a9a1c72d26854e2e4ac8a1712414e264c28a1b13d1306e1c8837d18354e1e3ee87faa70b256450b8a22a70709fc8d64a27a682289a501c0852041236e46d8a02a703126c269537f84f209ec240537d85b20c8a9b1d36318a20e1c6ee537b855e46fa1ebc22707ae08b29abc4a926ad4de646d88fd0275247e4bd88ff9442247a46ec8dd11fd4dde0b68268a6eb25ec4abca2112ad4dce27584ed0e154dc63168686a6df039c1418324a6db0f549b3536b8fda0bf29b4c3ad26cf0b6424f8480a6cb08cc3908242a6c70e241c88c0ca6c312840ca933aa6bf094412684a103594d7625584a91be94d6e1a0846908114d6614a91c0a6af0ea42045355833a08ba9a9c239039e09a24efc79d0a25231646289df0eb125465028950929728ac4a5535182ca00a29a7c23904d54d36317866c943f288450f534b92f24d2651589289263277449853478932134a9a2c49f063d4d0e11b80e9094609429a0c8dd12494cfe09d933d923e288447d424f846e065c127533b846e093a99cc7e508fe1c2a99bc59b0bd9) (q (ReplayFast.packedGroup 6 0x46d421987930f2246bc33583ed237a19041e48e34aab746dcaae85f32ab651e4ab2c2cb2355558e01a86410b5213d2ab0c7990a21557e01a85baaabb4d7c8db955b857246a2aacc16526d5555e38285eeaaab46dc29e91b0aa9f46d429d91b0aa8f032c01455458e4e128412855398e4e0932a87c7250e9153d627380290b3a17baa78d4f1247a0ac491854f185720b2c91554c9aa7a1d12a3fc5f328f30d2ca39c7c527bd4966a3992590a664932a39c5470a76492a9dac4c7269d002e484800aa6d707940f484bf269d4d7e3e5852ea6af1ef42974a2baa561d12510c1f52991286e9b9950e939307d44e4429f80f60a7a50cc07528e5285e11b935e942315dca7a487180d221c2507c2772769281624a936a93ff139caa749e580ee551a4f1c0412a892776036953893ab1ee43eb49d3904253c24e8c4e128f1090e119824284b308d412c425f846a097a140c26d050109161198244848f08cc123424184660902279c4df09e513d626f84f489f7137c27d49b5886a4d5a130c23504c1097611a825c84b708d412d429984de0a62291c4e10a451496270852493031534a3f4969930225a2499c9811265249e4c089269237260448d497793ba26d248cc9dd123123564bb88d491d325dc47448d193aa23424cbc9d5132d23c64ea88f0934b28144d248fd940a23f24ceca171339256650b895892df28844b748cd944223324d0ca21134125c6515897092bf28ac4af49cd93fe284216bca0f05ad26b650789ac91db286c47648c39432230a3acc9e50eb1272e4f187588dfb274c37e497393a21bf24b8c9cb0df925be4e686fc88d725cc235496d92de11aa4a0c97108d523364b6846a85af250416b400b919a002a465c8cb0015230e461800a91a3234400548d591aa002aa65c237299552de03294b6aaa71b2c506547180fa51c2a34c22328d110be274842e8847150c21142a784ee0a9aa28c27528a1508613b94208d2713b4349542f80d650ba463c4e7118d4e0625b93808b8f139c2e353e589ce4f929edc07b27b555463df93e282df08ec0b742e384f20b8a150c2770541092e11b824a849b08dc1264253846e094a148c27505210a3e13a828e851709d4145428d84ea0a32287c4e70a1d145627385148a5f13a429743b984f60ee231dc4ed0c750a2613a828884cf08e4133426584720992288c4e70a211436273850ca76701ec9d955018f8e5402a4ec07b293952f603b94bca7eb13049fa53a580fe4e929e0c4e72781553e2e18510aa9b11ec23b8428853f09dc0f38111053d552e31786a2aa93071c0145547828e0282aa2c14d0139550e0828028aa8301bca9fc2170145232610b88c8854701c413b834905450c9e2ce870a86430c842388326aa7b1c042f8553ba90a4e343645539828e0272a9bc81b0fa154d60a39492aa67220c353547f807a51faa98c01f01d554be08a815aaa5b15b42748695085d54ae38085eea6d312f49b45529808e028a492c92508d627744b942a580e209dca1087c506aa0d6c152552780e252a249fc977127d549610f80432a3d0a96152952388221202a90c5950ba5243e201890ea8f7011c2bc9476942b058ca3d490f838621bc50a890eaa3f01c405153b384ee10949d9551d8b762642a8dc7050d5554661948100aa2f09dc20c87c9054154562ca85ecaa2709dc15282a308224eeaa54c277295126c651089b0a8ff137c3bf947eaa23247c26649cf89c2273aa87d4010e1605b431d4665862a0e9232cc6650cb113e626f84f8a88301ec13b8425288154363d5852093c309dc4f0550b823200a24e7c67d0a4526f637e89bd142e273a4f0c41713c152a63e494a8aa131e5ca83c7dd0ff1541640c93e6aa07058c0fa81c2a9ab0874a6a546f80fa51ba32ac6550e155406274807d0d4214baa7fc7290cd953f60048100a9f7220c50949f3943627caa7cc5950e1553dea4a85f2a9eb011c3c994190dce028aa79c7890c8a215a479ca1911e527f650789fca9e30bcc3c285ad297d1a6610d8698a9df087ca6a549b8f26526aa76c1150149526e330949a92d728ac4b5846aa9d712ec26c54e982c607d4320803d0309539e0ff86430d895396a6694b6a9bf537c04654e38f1e1f743fe54e18e9a1482a6fc8e912ee266428fc4e10a3d1d3e26f82010e9d537626f874ea9b7087c021809e942709dc4f049c78db608a24c2c211014519ce021809c8cdf19bc37f86728e9f190401e86c51386271c50d89d5130a284c27c874f10dd536643b8776a9af234c42b49c982c619040e186c5121e25dc4e454d58086028aa69c8830d51144e2738512a9a30ce4a67c521299b040447b8992a9971cac12654ad930a286c03594aca99300f4320816309f2070c4c1890b9432242aa63c7050d451a6634c841b03cd531672c88bd1ced530e2ca85f0a98326143208a1b13861b22a5fc7db0fe551be3de84e90ad651baa5ec34927ad52ee3b4876b005117262e485bd0e1552e63d88808a96f1ec429054b580be1482a59c8730eed108e02f9496883b10742118480a963158c3eb4a1592ee2852438c7b309c251e4340899710e22754509498b84ee0a92469c8d3131552bea0f808ca95b2644a175499a9320232a55c01f01e552a620c82a4a79b084c9e6549b89ce526aa53c11502b9529647f892aa9470b84240541fa83e2612a50c249035d) (ReplayFast.packedGroup 6 0x606a7481810d921b142478715048a1ce433b89711239431625b84d6a15753044c04acd89be058c32088c3130613d249ed413285d104639285cc836b44148d6820123690026004807108220294051804126be5632081c0392ad1002686f91a900121044878893d0206453ca178999127e1edc0328acd04ce24341f981b49cc31e2427c4acd99ae2b340e081b585320cbc8d540098012556c8d84103a35243c4208893d0012556c8d88065236602940a68123285e26444c9939911ee040c0da8267121a35f643e8c4d898222d2486c1c51b2e06e473041c5837a06ec6be41b599ae1a0433e91bf112246d2081d0ab0156040419c917113aa1de43c9916b007254fa004d0df282246a48788411127a06d40528123189a05348d890c700c250bc4c9899511ee2434ac290ef01fe040c00480ab052a07148628681112a4332877c93d236646dc0dd883b1d49431e66b86810cfa56148df889523693136878914e959b099c63d41b5927a104487891b300e655c405280a3024600ac0238041008606d20dbd23b0cfe490a0dac267229e018462681b51b2e2b3c0db8acd015642c20dac061236e46a40da81bb216246bc1378b97015655e2626c06114de46a485891bb2b1e02ac19c88f5020124f649e91b308223134aad957b21dd31368798c4d2ab924f6208893d00e24d7c86380710146010405294f702b5431e49e807126be10448d99529218d48bea818100a2db011c88ec7930a2124f688e893d236655ecab7511f825e46aa88ec93d29e1430e3d687b724b524f620890f1236601cc21793572ae214bc3d2911d00c2028c05280470082048c91790c30156447c19c916d0202100c47b893ca2db49b42a49256a23f49ac2a49252a23b54a48b64c4d808e24ce03980a288231044111821f2b0e553c49990f1189a46c444b83ed229e44148de911d079246b288ece370d0222448df4c4d84460104aca9555029a559250ac49d2675104620895872a9e24cc8788c4d029a28543df91b1229e46d48d9867d1d4a1f5c8d588390f1e46e250ac93321e2553cac38c4d029a104450a821d2362453c8da867d2a56493c74e8899220a190c8de4a15a35246b415891aa8823437cacb90f12a9e561c0388c4d12660534ab29527043a09dc02081ef0be6555c3e2898b07e61044227914f02de0184a7a91b1223a447c9309267142a4932ab2d1ad2aca46daaccc99527721b1aacbd5872a9e24cc8788c4d029a5042626d1b314563134ac48ea30c163a92acac2232b0956461d7816eab0f01cc9af93571266561c0a691b723520ad48d5558780e6559e02080a0aa9f46ccaa79566aaab01c405054f1aaaa46ca927d557113219b274bd4f1248a48b415a9236926742c48d98933249e088cab39587235e56442d4821f235e54acaab9403112e441433891bd0c8a3a5aac8d0b1236624cc92782232ace561c8d785a92b2155e6abc9568ab2346ccab985f32a56500cac88c48ab271d3427b558780e64d5c9af9584959b03fc5669502aacf559cab7d1b10a6646baab3c07326ae46bc2a491b6aa0723dc465516da2da15248b5524fa49e437a92cc7050b9d493e8d992592ab624cc92790f12a56555cab787910cd246d48d891af237a561c31f8e9c989719046255259a4b208748d995732a0624cc92790f10be6564462652599266540c8d99573249e43c42f9956724b2056ca10c34b2841562e4d68986aa0724cc878807326be496410e9584a4b3453c8da8061236e44148d790b1235226040b1803509be02ac1379578a49f49640399357249e49342a492609267540c86f46fd92661bf2a81d5030f2655beaad9576aa07553cab7958b043e088ca3e85f3236655cca819591811e056ca3c9584aa070fb461391ad220a0f248de50c5a15619f4862511d8cfa147c73e8ea5132a0e3448695032239562eab7958b043a46ccab9954f21e23134047815b0be65644a3c91a8ab2346c4270942f1322563e031826f220a42c48a78163006a02ac2dd558ba36655ccab7954f2b0a01c4ac5958da8fe056aac5d0f1189b3134ac4d1b12b0f46d433e914eab0b46a4ac1d1ad057246daac0c7992a4155fe33389deaadf46ccaa7807326be55c4297875b0eca011c28885950a261ca42e9957f008e02848d487fb072a46dcab791baaab701cc9ab554f808e556c3c985130dce553aabec7b90be5553eabe80732a9e46caabfc15b014155f6aad93572af71e4cabbc9d50be5556e8d9955b00e65552aadd1b32ab65552abac599016955b67ba870aaab7011c87891b30a5e10bc3ad85132ab6088cab6555b8dce08a433388a4aa7f16a427b54e1a9c213da878d57721e201bcaad93572a7e010c02080472aea46ca878c06f2ab64d5ca9f8047002246cc92c821926d543be878853321dd55e64618982aaef01bca9f801126d555d610c80952ace55ce86f81292161559e626952b2aae28ac3358c4f18961abc8da555baa7e0044037936b00de085caad91ac927b24f414c50c7aace496c2a4924aa187431c2a490c2a49f154c2a3924eaae31f0c297556f904a0ce470450f3a1e614f4878555da1e61524877522fa4621524917553faaba01bca9f91acaadb46dc2a991b4aad720fc416926aaad316a4a0248499152212445355678a7a14cc927555d80de46cc05194770422556c9ab85f32a56553caab89d5220a))) (q (ReplayFast.packedGroup 6 0x50164e6867d119f233c4ca538d82c602ac01a938ca73b01bc10b809ca71b1384a8e89cca7130114144526d808e0282935c03d09be058c00594e8a4cf23544cc8524a4c301c404e525b885a07ec1fd8cc0a4a701cc2b780a0a49f011c2bd80a0a49b01b404e51af832a1284396933a8baf258420445d18ba21c042eb435d86ba1f149d8511f82ca550c4d349cf86ba51ca32ec4bf0855195632e8654939b01a44e7486f908e521443789cd1311000e00190dea19b00e42d48acca187251c4a04acd8c2226ac4d4939928265382541c065296e0ccca6649c582ca2712361c3ad07cd10763e493de86ab0d5424041b58e0a17c2004c49907d1000e20e80652366000c0388009036a1b0ca938531236a46fc2c1857904461ecc8db91af0a421dfc4c894132732279c08187d1216220fc4f191aa94571c242f749eba91252da361c1b5083a01948d98003001201c429891ad236a160c2bc91b7235e1eac3bf85210596504c8d589e728f2430c3e846678f1e541a309c07128fd18363338514836b107403291b30a2e000c00485310d5a183427785850c2606d4a93949d237e5624a4b873d132a4ee4361863f249d184e20e8517000646cc038947f223d06d60048003083a145c8d980710d5a183427785850f7e262c9ef806504ee14c48d6873d036a46fc9d989eb229e026c0fd8612836b46b43568acd03de07ec0da9559229d184e2f98a2b10222a0c30949eb8be628ac4088a510c271f54a6c460d8c1a00248d7857b236d1836356841d00ca46cc28b800300e2002429887cd0f561614290804713262654a0989ad2772279c33b89eb2a4e18340919573013a46e48df85cb03de087433d90cd0d8918368d980090a62184c0018071236620fc30692398a2e17ca4f5c7ab00ca1484a0989e70cee26549dc80470d5a01c44f58123223e55cc04e91b90b960c5407881ef0f3214540cb863d04521b149d9867b237d27ae4f582cb235927ae3d580650a42264c4d689eb104a184e39e8612a3771d943fc49eb80e246ec306d4792355107620e860d2361107620e9253236110768d891b3083a20fc0978003001214c42b2873d0c2626b44f582cb235e1dfc3e887a9235a549c8df49ed8b4225ba20ec41d000601c4306947f24711836004856d236910760018071001214c48d9924d0246447cab98f47236251e44f1856f0aca1f2c50991bb03de46dc8d793df07e61e9c412877f06520d143e889e913ce27ac4f6939913f626b49dc8981101244143ed82112372453c18a806124b61834363859f0cfe03c48df82490839496e300877f13d2279c9cc890b280a13cc00286af038549368d58009249a496c001807113c646cc004800300e251e429891b10aca46ec8d790b1104a1ce608185a90e714936001807128f249342f99253a4a6002292dd1b124a715bc8db524d8012000c0389479249a494c0308531236215948dd91af229e1e9c3bf8211220a260492bd3890fa1494e8d98009000601c4a3c924d0132026c03882770a6246c427485650f9646ec8d793df0f4e1dfc19487d113d2279c4f5939911e626b408189810202184485891050152167c014818901d949368d990c3904a46ea031c4b909b1000e86f91a92366018c88f90c3001214c492685830af646ac8d791b500ca50bc197899311ee040400189912732521415891ad249f22648de524da49a0ad48db524d80c646aa8b5c785015600e417980c9273a13da861c009218645aa8b8c4b9269d45ae0319410a24b169ca0250c7a80a1ce6ac5861080c7018c86f40ad8d924e3427a4063a35202b486380090b0646d48d9800904de018c298942f132a4ee48b58739132223b49cc84e10ade160c9269125012e05348589171015600e42d480c70b7613d411f81610c7a06a2926d5730082278c00c806f229e562439e86c70d8607ec0fa863d0c7e46b488281ad07c246f2892d1b3001214c4a178993135a45ac39c90ef0c1e167c2d485a7216246e4891c31528c91ce62988583236a50bc4ca93b903de448c108914f0cfa1ce2891c73d0d921b1c31f86410cf6448c4459124a2e34414ab190b0a2d715ec8d750f38e4a1d0a863c009015a430e2b791b081ff130424040ad81fe02b400491b3218e46a48d891b70a62430a878c315073d430ea17941313ce430c8d7877f10761f42863c579236903fe07f90de959b525c33d959881ff46a400480ad0d5a16148619583236e2b340048531236603fc02381232ae602748d88017285e521ca0991b913ce19da07fd1b3001214c456680ff008e1ab487791b1285e264c4ca89ad2772184c30788310b3e56248dc90c70d8543be39e91b281ff01bc4f1957323621384a178991132623dc07f50cd8c7a14543cc879d2242190c93740ff80c609bc85880ab01fe09540f289a702c2557c88250c78f3218f428a4acd8012085c5664f458efa1f42566c1ef0d5a14c48d991b12b1250bc4ca93b90e731cf436346778ef620c43e840ada35202b486f4413882607a2056c0090ada560c8da800900e614c48d98739015a278cab991b72162040c2d48987135a1cf4307418187c219a2056c009042e08748db806304de07bc26f8531236619dc05b914f1e8a441401e89810c82058c4c18989118624249dc80ad030119de29891b3229e42c433b91048e7300242b291ae8cef00f405585a91599) (q (ReplayFast.packedGroup 6 0x5b5614682750ec200a2b68c23b047a2bf457f8028ad9f5b3c2d585a71dd15b3e77685ad1f715b2e7e8857b1fb33f6415482bf1d853f667b682b31d813f467e882c1056a3db27e8cf7905523e427c9c47308fe0c8c769823b047a3e4c7ec802904ea3f427ecc47308fe0c8c7698f932d963f461548f7a9f7f05240904ed38e1208ec381823d04ee00a427387610baa5b3c7798ed3051a3dea769c4e71f7e1d843e282ef15fe16a47e882c11fb20afc3eb85811da55b3e381870909ce1754b6896ceada70b0477856d18e061c2427385d505e22bfc3f58b0ead9f1d8427396cf05e62bfc2d6828d1ee55b3e1468ee095e308ec11e8af115de00a2b66c2f11dc15b2e3b0828c84b706ec12d48cf8cf6233ca4b56c98f9656ee03f95baad8f0f7c14556c5818a0912b61c96312f91f863f0870aaa531c54aff41a5834a54a20efc1db03be00a2b60c2df06c95afe27384eb0b99078625f81e104d107460e88266ad7b074413456bb897e077413256b98e2a5ada17fc0e504a50bee17f846105f5546ea8d85f4ad6f124c05f8244ad6b16542ea56b3a612423429c931cad6314cc2a59066ad5f1c6442a88ad283a5ab631686b30c955aae0ca83ecad0b121c1b79684a4d340fc93482bb24655aa630c94028b431be42d08648ad4f14b42fa436790f622d21b1c36708ee0d8aa65c1cb0db61a9a0cbc197299559fe250967ead4b21eca82568585a60bf2444c8892d095a8e26288b6a6c31c9c9b056a181be0932b4fc4bb2d115a763e482a0ad3721541e856998976134ab4bc1892d2b18dc0b75693896e0e7ab48c52d28b55a3e02180a0ad1b116cb2d568b86d6585ab44c49908aa135ab43c0772795590eb218a22ad0b075c215568392b20f3a2cec59d01695a0625b839709a559fe0ca824aacfb1e6c146567b8dda5852af6c4932bda21544938a292ca959e616995c0acef05a4b3ac84d0c75059e4278166ace7126426b567192d6250c17c566f88ae135ab36c07b279559ae3cd828aacd323344b08404accf24c44a95665852a0ceab31c49d2c0159869c283ceacbf1bb43a555e58e465792b2ec61902b5596e24e84d6acb3037c9c9565785a60dcc17e56558fe21c7445656538b2a1732b28c7272c25590e4d9864a91a31674b21475991a21d62b27c7232c9b1b7ca33564b875210dc1e856498946037412581890326577c380808f005250d4b1281470169591606c9644ac8f0b641ca8115103213141b25645819a00a2b21c109016959061d683eaac7f13bc2e7563d8f32144a4dbc3d111bf237c4db563b8e46519ab1cc7270e8d58de4b1892c8be70a849d288130be558d63e282a0ac671c9c99d563180ee0d92b14c4a32c5158be1569278ac5b26dc46f83d2ac57249c4db56298e4e577ab12c0dd04965894191562788b6135ab12c31d0326588e3cd828eac4306541f5561f893657be1c995eeac3b18bc352561b852a101ab0cc0dd0495585e22d80a6ac2b187c3a556138c3e1d22b08c6d50e8d583e36a8744ac1b06741f5560b80ee00a2aecc75f2bb1582639396078dda1d1ab02c95112c9580e03e93ae92830ea414a894112a20cf2b00c4b508a2135aaf4c4c32bd157fe0bc8242abfb11ec18f55fb8c5e19a2afcc4d308ee0c7aafbc6f70b6957d60d1933aabe71b4c3a355f1872e57be25b84d8abc31c9c50a497392e616ba2d8d5e10b6157b62468717018a05fc12355eb8dbe579aaf4c111269d579e3918746abcb1b2c3a355e38f7e0a82102c913040957864d28922abbf0374128491391fe244aaeec7992bb70c7416e87f8aac30144ab055d98eda1fe29a3c4b508924d1aaebc04f0511432606287f11fda432416190d2abab1e5414555d3896a113c26b53f9818603e41b8825f27f2574647e892e8d93190436493b9007a2624aa155cf8422269aae6c7952b97011414655c9aab615bc0eb80a2aab715bcaad535180ea4d420b3c16707710d7603b835cab8f12bcae2c34112a22502730c6451cc1273e03b89ceab870124a5081af26fe551aae0c96b12860bf2adfc02f0a9e550aadec79f051552c63c994b0ab571e84ad5559b809e566aa50c049294156ee3d0805329e956e69ef936913150f8e02783e30512128ca2c55b7809e1e7c1f2828eab6b26ec341435b809a143a1aac35b06a956ce3d080530a291f8e3f182e2ab631c2c0b4863aab1b0d24ac655af8d2e15849af55ad87be0a3aad5c0530a2556a62ec95a78d1e1c2aad2c661118d568e3c9857313fd568602994f6aaff0144abf49ff809a27fa4b9c9a512e5567e3c9957aab3b179c385559b8f2a56661ee828eab2f1e3427b553f8f1a54faacac5730fad563e3de87d6ab1b052c1cf493d927a2382ac5c07f2a2556260a883a4ab0f01eca7b5585ab06544c3ad828f051a0f5418093bb090210549e5558386160f6c144557b8ac61442267c30109010d361a684cf074555e601681252ae70164a5b956f931e023218bc3db062d503610c940caad3128412554778b060114a3b5565875a12f42155563839605baaafc1c928695576022807129ed55663ca828caa9f1ca4a9055438c8213e2a94c8630cdd5476108809c862f0c5c14455038cfa14ec29154f78f7e1e54a7ac98b27be0a3c9b4828ca9e31e8414754d988ee0c8aa60c5810fad521e0238575014151fe3d0828ca8e70c34146546583ea) (ReplayFast.packedGroup 6 0x52e4b6d96d11f725b3c09a8c0eada316041608fbca9730bcc2d68c0f071e3792790c7070e06011c021866b0e12175477982f3297216b46ea8ddf2da23c8cb7185471e3e177c79056d18c823d7aa5cc0471ea924d67d2847308fe0c8c578884513f23bccb6f89350b5a5b6c76480512dc2167c381870727ca52e4336493593f22114578847308fe0c8c7798fa52dba5b7c2ef8ecb1d9e0bcc01596e32db63b240288ebb2da224d447796e70bc63ae2b73c0ab024e0322b71c7090e0613bc29a85d51ba95b7e578884513f211cc23f83231de65b7438487032dc613bc2d685d52dbd5b8eb6d8ec90ae65b861608ed0adbf2bc442289f908e611fc1918ef32dba0bcc2f18eb9024e055460756dd85e611cc23f83230e121c0c2e98ecd0b5604d4b6e4fa588e611fc1918af1108a27e47d28ebeada31e1c1798281057a0b041e58ec71da2226476b4fa59de6011c7aa87030e12011c2ea8043008a0bcc2d696d11f4a3c8441c8de49f4b16b438187090baa11cc23e857f0bbe375478f85371e4a225c1f7889d1f495b469fe857f0bbe3754b6f8f590a6e3d829fed6df008e011402196d1046e342c7e889cf27fa32440bc817b1b72218c6ef53fd812a4ff460756df808e011402188972da308dc68584730e0611f438383ef0ce236e40bf8dde9de71c243818eb7008e011402185d51de63b841608ef12da25b7cb6788971db63ba438187071dde19ac3208ddeadbf3b6c77487030e0e16042ef8eeb112e3bbc33588370a6a190475056d19db63b8477484730e0611f43838ef707de19c4b6f49f99dbe211457889f92da25b84b7182cd0bc63c2ab71c2cd2dc63ef402996e5857e3de2b71c1310a722beab70c5df059a3f2ab68c7090e06174c4fc813105e6020c239847f06465b44b6ec15f181d5b462d582cd1f9d27e615f89f8a97311e499cc88b116945ae11b8d0b0e061c1c0bf81791bbe3244372866a9f4b1c0c38485d5046e1c1c3388fa51b72342c6ef885502fe3ca27d2c5ad1f563f0c78e83c91f2b1fac6df49f993f2020c7ec82f315e211cc23f83230e1208ec3818707047a4f2402787950baa0b247d296c70ce20acc7c48f171f2a16b43228dde9f4b0acc7c349f9859221143dc813105e611cc23f8323047608f44e7898b13f24f24aea9551089a14c47818fab15f716b48b549f98f72262c239847f06461c1c7b8949d29523cbc7c0889d1eee1a9c33f81f908a63252494c85b07d521165788013002a11cc23f83230e1211e4381847d0e0e4ce47d2836112520afc16682c915f621147be8fdb13f23ed257dc47d0e0e3b847788ee713f31e543df94a92db92116381870915e21c1c99c847f08f23e941b08929057e0b3416489f90baa0d940158013002a11cc1918131108a2bec2d696d095f70bcc08a8c0e908b21147de878513a616b429c89f193ee4efc27b48458f62138417987db0f7e52e47b88fab0f2a1e144e985ad0eee27c457d8845118952e63df847d0e0e5274a5494b90f2a5b763bb96c710a152e628b87070d563dcc7978f810b5a1a046f049f98026005423e870700a63de4a5c8f70925311fc23c8fa506c21c0c384870726722bc4009801508fa24a44fc84ef2db60b0415e8ed11d8e52e63df879329521ddc44c885093f324a475b82f308e611fc19184791f4a0d947b388210fb60ca438487030baa3b244e985ad13e227ec08a8c0f29725b72494c47f08f23e941b2811515e2011477987030e12011c2ea847308fe0c8c23c8fa506c23d9c11b870712525b6c77482c1057a3ef47d59527293a51a47e28f371f761a9c33f8d0f1bc20304608492988fe11e47d28af1008a3bcc3818709008e175402188210fb60d84194802b08e60c8c38389f91dc2274c2d689f1181e27ec09a880923661ec4494956c93f32084239870308fa1c1c16082bd13f216b47788edb1dce2264a348ef70cda0fbcb6fc645079636ea4fcc7850fb608dc68587f313e227dc4fc89fb277e235c40484fb05021e943d7817f13163c6c20c8f2aadbb11fc23c8eb71d9604d44948eccadb75b6c02980471d815b6e76480451ee55b5e20b946cada33edc2f096cead9b08ec11c81ef03fa07c47b88f2f082e078a7d2cfa52d9a5b44b6b56d980a23c52b6bcec11fb20b349ef87bf1ef15b46b668fa51fb20afc16093df0f7e3b42b66d6cd1dbd3efe11e82391f7d5b36381870915e2011c2ea847308fe0c8c7d28f671de6011c41096d12d9a3dcab68c04705820aa4b6885ad1f7a4f5c7c456d1904237927d2cf670e061c2411e823b27921754578804508e611fc1918fa51d6e0acc77193df0f7e0b347784fa590420bcc7d296cd8b5a37927d2cec905663e249ef87bf059a3ef27cfc69508552bc65788f7b88f222da779cf7b2d9a3bca7bdc2ef05e63dea769c23d047218640904af188e611fc191870904761c0c11e8af11f4a3b947698f6f1f3e174c2ea84e7005209dc7c2876b0ec60abcaca8fa29f3f3dbc17a823b047a5b442d585ad1f3e3e6c273802904ee1d8c7c285110aea3e4e1568ec49da711cc23f83232da92bc6239847f06463e4cb6b84791da60d7c769823b047a5b641798af106f22c3c5868028adab08ec11e96d4adaf3e4c239847f06463b4c38487030bc6174cb6b96d99dc60aa415a8ee12ab23bc2b6bc23b047a0bccb6896cf0b564f247c682a92365)))) (q (q (ReplayFast.packedGroup 6 0x11cc23f827d063a3d3442296f71c260cc45c584f58f1e4e1a05dc8451e9a5bdc709833117161e3c23f823b08e608f405d853f0a963edc9e4831d09ea4e1c7e644f58e12513205dcf4d1c265bdc1988b8b047608f405d82b3057e0b247718ee10d323b9a05dcf4d057e02ec0168f4d1c265bccb7b833117161c2423f823b08e61c0c383823d09ea0c74ab6805f05923f64b848f3904ee5274a5489991e5e1aac7c088e90d0202345838de12d9a00a4b6c940e89eb3d3470996f706622e2c27a823d04764f2415982c91f1626a47d644f59c263d34b7984f5132626b43a645239f82148c782474d9082184227ace1301763d34b7996f706622e2c16484f48a47273c7c444f580be08f411d93c9005a13d4291874d285e1484ac98f888e9b08f411d8699a79226a2291d59b00be08f411d93c9131a23a404682b30a465274a54874d1e6e27447e2452383de08ec11c8f1703e207fc7988f8f0d3207947cb86750f66148a3a6c05f0e9926a6aa8889d0b0d1d364208acc89eb017c11e823b279200b47d582b31f0e26a447189ab011a13d44c388ef2dce3c0c4e78fb91f6913d60f7823d04764f247d5823909ee13d43a6863d0a465bac33a8f1b03ca07c479a49a9a732538205dcf4d1c262114b7b833117160bbc05d88e128263cfc4d48f389f7320b43084f398e121c0c383956d1ee2017c79c949d29523cbc4e88f809e7f0b247a64f39a85e3db24d4c2e50e1208ec381823d2792173c3d2d4e30bd902ee7a68e132dee0cc45c580bb00be017402d8f8b1e7252741648fac81773d34177802d1c265bccb7b83311716023415982c901763e2c7ba8fad293a566c79c81f11e3d02ee7a6838505920acc1778e132de65bdc1988b8b108a08ec11e84e10c2226a4a0985210f4a1ec405d84e727923db47be96fd1ee102ee7a682ef05ca5bdc70983311716211438487030b9e538c7e080bb1efa3ed4acd8f26817700b411b80bb1a992ebea4e8f3e817702ec0bd817309ea260c5d788c297171c2411d82370e0608f411c8ef11da23f3c7e5802d2de614fc270805f2e2a507c1778f7904ea4f242e785891f7a34fc5c58b8f017600a40278f2502ee238c04682b3059207bc0f88f911f723eca0bbd3990b7605dc27a541f9de23b447e78fcb2de65c5402f853f005a1c2411d82370e0608f415f8f7904ea4f242e785891f7a34fc6ea8b8f0052013c1418f251c6605e40bf808d283e13d2b8ac23b047a16a47de93c92dc90cc6b7b8f610662384c4228f7b2e0f1e3c3ee87cb0e121c0ca5885cf0ff15bf613b9704adeb224c3534331adfa3b0c7098ecd1d6e5bd43de884509d23d34384847f047611e43818707047a0ac47ec8ec704ea4f24acd889d0b9e3b2475d866b1d9e16a4320970506c23b541988e0aae0b1e3c23e87070fba1ddc44c889310a15bf6b7a8e131e9a1c2411d87030e0e08f4b7982b305923f647718f8d1f0e4f24acd889d0b9e3e243358f171f1e16a4320815f18a55bd6b7b8f4d1da20acc7c854b585923eca7dcd6d71e79384eb7b8e131ec13b4e2b896f49c275bf47a6884508fe11cc3c78fb9063a3b4c75b8e13296a3b2c76a87b1047a08ec9e48ec9007211fc23984790fae14c42be8a831d9e3ae4b83836113160fccb828ed92766224c4418ebd09aa3b1c33e882b09963a4ab82c7d70a6219ec4378ed7113256dc763874f1d75384e76a823d04764f2423f84790f7e1ef43dd916b1d860d8402783311c262274b824e139d763b647658ec90e061c1c76786a30cd6190433d8e129da73b4cb7e87092e2a1ef42fa57159da65bf4422878f2e1a52d62b387d69da711cc23f8fb9063a2114b7e8479296a14c4aa883611da65c4e3c791bb0fad5c4601680331dd152d611e823b08e611fc7dc831d27925bf47a68f55006652d44c8939905923d4444c889d2b365c2c7b454b59ece17847ac87b12969233e32088ceae1f3d5429c8f58ae1b1c242fa4c0b98160dcc623570b9cc2527c7915709857e0b247b85707847a08e430e81209f7321143c787ff0ff61d947dc57059d8e11cc23c84d51056132c70256ff88e611f4aea96d5009e0faab7ec8450fba5bf4b7f97038f1e1feab80c031005a3b82b7fd6f71ec15bf6b7b96fd1ec1533e05594ceadfb1ee442287dd08e611fc18e879b1f721fe2b7dc5312df614e44ea8fcaadf714c44ea8fbcadf33b2c29b8ec8adef3d341668ebeadeb197c28656f3826e04c477656f18e1217b2541c0ab024e2a0ab77c065299d5bb602894588a47017c29156eb847608dc02781a8add31f74a1156e3855e3dbab70c61d02bd3e6e20b81ed13c21a8a53dc6ad04761c0c383823d1f36060478c866b0c8207d453d8a770051060611d82370e061c1c0d48181034d5b7e3cc8fa8adbb08ec11c869703c95b46141831cad9f017c02e805b1f3a3e144f08f32a9770b3c1638f992b323dbaa5cc7990ae23ea62e085109f4f18fc4674bbb9f4213a47ce84e71f361c0c383889911263e9c3348fa90d4618fc33d8bbaa2d708ec11e94ba9f7318543eb4fa58e121ee43de85ec9e431efc3eb421b847611e423e823903ca07b410d8428908b21147a64ef389de14c48b5939109ed2bc609a85a9181d27e66068d0901823752422c8451ec924d6226898a908b2bc4239847f06461c24381884513f23bcc1798fa5126a011c2ea8f21012e) (q (ReplayFast.packedGroup 6 0x60478b8003055229ec7d04ee18e1208ec11e82771dc13c7e78080571f16028c58382771e3d3e2e384940a9e0f3f447834f1f8af65b2c783cfa32dc63e12780c0570e121e6c7c4828d0636502c05d40579e02053c0a980bb012201c4783879b051e0f7402b4f07a84e3e5c3c787d71dd71d943fd40579e02053c0a980bb00e601c40a485230e061c1c3cd84db051e19c402b889d1f2d015e05d805703661c1c3528f1704de3d7c1dd8f751e0e3edc78f8eeb015649aa7bacf132b5a3d52780c52303661c0c38380a5013a14c42bf85810ad2015c03680710d4a06043358f171e2a1e6c7c4828d06363c047de8f251f9656b47e94f0184de1eb415a8f011dca3e847ce938d1e313c5638387030cd606cc3528f151f163dd4ad68f77055e3f4a7bacfcb055e3dd27c5cf73055e3ef278acf25055e3c527c4c30f2cf93c5e38387030cd606cc3528f8f1f163e2478b95ad8cfa19040fa8ce4ab271e7cad64ed38f3a3b4aab5c47f08e608dc11e80ed01e2012c18f55518a721482a71c709297a52542fa54e1829e559aa68c23b047a09dc03f8028a91b51e42f8544d8e1208f411c812106a217b2a0fc709046e1c0c11e80f101d601342e653dd869201dca3c93dca7fb1f1c29753dd8e123eb42f650c79ec20aec7a44fc98ada17b27dfcfa30a8a3e727dcc5510ab23eea7d7c0ab0f620194a684fad80fe4f727d4c6e90e853e964bd84cc9f2f3d347b082b51e913e3611d823729193cfe23c847d08ba22542184f399e723e141668f909e730acc15d8fa29e6b0b247c34ef3803600743dc97049ddb1e3c4ea400b80160612771d6f91da130363ee87c508f211f43c796fd284621dc2154af18f1e1f5a49ac87b0d45211605d8f4d1dbe049c0988efd00da3afa39cc8450e7214dc2a68fc8908b3edc7de85411f751ce639c8fca8d331d843b180288a471e6402385751f5102ee2918f4d017609d413b8fd0817702ec42280450d323cd47a648458d3202ec7a6823b047a00a416582c1056a211404e876115e1211634c8f4d047a08ec01482b505961d848b583310176211423f8473181a292418e828f1ea224d47a44c0d856a0b0416580a315e345ac7a38f491ea20a3c225898a94931dbc3b086230ff91ce629a8fd28d333d84291c33101762114384847f08f21e3c2c087d70f721efc3de83611f7e17d2198c8450d320cc429187391dc63f3a39cc0bb0d32148c19887c51e9a21144c587390f36011414782cb089a3eba39cc52315e23d32291c0bb0d3209dc5838ef31e72148c29e85491f6d148e79c8ef30d320cc43e293df06523d346068135100a02ec13b8b0705261ce47db85230f560194a674739847a08ec34c82770e7200a47a68331139e303409a87090e0602ec58385cf0b52056c52447399e9a3bcc41f88450d3202ec13b8b0706623b8c60681350e723bb279ccf4d1de61a6405d8277047608f42748029008a3cd61608f469ddb01147764ef3908a1a643848703017609dc58385cf06623b8c4e78f4d181a11fc11d8473047a3ef42d48039145613a4014804500860c747bc8f2505de1e3477993fd1baa151c7e94ee3939e1c247714c0d8d320cc44228709139e30347788ee3ae0e17ba606cf4d0d320cc44e780bb04ee1c2411d823d181a0114770c02909d217ba606c2c11dc10cc677180bb0d3209dc7a6823b047a0cc47e796f109d200a40228af1858246ca198c0bb0d3209dc384823b047a0cc40228c0c86633d3405d86991dc60cc4384870304ee2c1c2e7847f08e611e418e96f127ba0d9479a8eed022a2bc2776cfbd05823dca606c0290f4b13a42f6433185ca18447768277160e1e9419885491de20bbc7bc433184ee2c1c3d2823b047a0cc460684e9005200ac79a813505de16a47bc956b218d3cd6b698ee09dc71c2405d869908fe11e43df93df13160d9477185ec9ddb3bb417791b28f4b1e947744ee388f211f4aad856f29da3b762298888800f16a40034ecd82fa5aba709c17b1e252fd67a382bd1ea126a602182288d3302ec7a688450d3226a4b788fd10f1e3e94566c56f0fad26a656689a917e9303638487030e0e3bac177956c97eb17ac7ac4acd88fe11cc34c831d108a2b345c5c7630ee21fea566c0bb159a2c1e11d823d09ce011c0144acd9e9a11fc2398699063a211438487030b9e3f44a7185f09353145c34c8f4d2de226a47e849ab98922fd40628c0c935321143ee847308fe1a6418e97028f4b0bbc7b946999eb608f411d93c90e121c0c2e782750176011401486991e9a3b7c11e823b04ea011401493c91eaa1c0c38385a90a662e3c7a482b505623d847a885832b3619ac7af8f130c822e9a34cc4e91eb1184602296d48663145cb7840bb9c2602ec76683311e9a1c242f685ef0566273c7c640bb908a3d34b7b8e1306622e2c3c7870908fe08ec239823d0176167c30896f30e9a17b42f794e3063a4f24b7d89cf0d3216a41598f888d333bac77187b70d311d3611d823d2e024f24b88469980be148415982bf059226647718ee11dce23a4acd949d011a3b6c0f88edc8c2302ec2cf8f4d2dee384c1988b8b108a1c2423f823b08e608f475b85a91d924f2418e87a4817721147a696f71c260cc45c5878f0e1208ec381823d01761a6476093c90b9e541cb7840078a6600e430890cd1356001c47680c88d330cc470987090bda) (ReplayFast.packedGroup 6 0x1dc77f8423024604943088ef0884715ac3a680571eb63c0c7d08ee71fa6070c03f8fcb0cfa150c7bc803103f2016ca6f41c38ad61d3402b8f5b1e063e847738f7900623f4c0fc805b0e0e52a47ee86a70e72070c470808d0a62150c9af8fca838719fc0fc805b282623cc48584231f963eb4509832906920fcc77f94fd03851ce602b8f5b1dce08dc09187391dfe04940968ef11f9e0c542e280f09e0708ec383823900f64ecc7cd4f0182961ce2773c2c71e8d1d3602b874d17eb3b9c5fa8f749dcf3b1c7808ed08e9b015c783856b1f120c3c027804b001a00ac02994790e9a563475f80571e0e3c0c7b680591dce3f4c7d98ef11f7a153c10180ab024a0234ab988e11f9623cca8c8fac9dcf01647dc82cf1e363b9c7d58fb103fe260409294ae8e9b3c1c00694791ecd15ae02b847308fa1d3478a856b0f363e24187804f05160fac44b8f0727ba3dc2783cf071da23b0c15c8ec69ee31c243a6856b1f120034a464f6d9f6a0b3c7ed4f039e160b3c781456b9e2a1d3402b87091ed24f747b68ec71e0215ac7684f6d8e9a015c78a8f6927ba1c247b6856b1ee93db63a680571e2a3da49ee870917ea15ae4e4856b0bdd3da67b68ec11d860aac7634f158e9a015c78a889d1ed13c5638487031f120c3c02580531e293da63848f5b27ba523438494071eb5184611b823d0c213d9e38493dd0be13d7e0288f8c9eb73d9c7ad8ed08e9b3d7c30e8f871f2e3d7c0a88f710f363e24187804f0e9a227444b96fe8e9b0a2c1dd823d04764f243a68f551ec23c4c15d82cf0aa23d247a894a92d8e3dac7b488471cc2234e46994f29ee33dc47cb4f879f2e00347c48f869ee33e2c44e8f709dff3c2c1638efe9f433cf41638f2e9f2f015c75f4f91861e1fea7afc0571d7e3e1c3cd8f89061e013c14583a508ae11cc23e83eb112e3d441678f609e0f3c1c7af4f879f1622742be8f7193923db67b882c3056e3db27b8cf87055a3dc27c5cf47058e3d827bacfb3058e3dc25fac2cf17e93d9e7b38f91055a3de27b3c2bb058e3db27afcfb305763e1a7adcec3055e3b02798cfcb0a723ef2783c2cf056e3e42780c2c5059e3b025faced105863de25acc1d7045127263df8af08e7308f411c83490241184618a80ea812f1e6c18d828c80af18444e4805700de08ec11c873904ee4ecc3df9421160e3dac4c58af11ece3d543d783f30a62160c2b780971ebe3d640f295cf0cf607bca6e8f1280af27243088b5900ae2fd439cc7391e912fd678b8043047611cc11b84790e0611f4383827700e21efc583898b0856222c44883e90cd206ba5acc05708f211f44e48f2d0e723d2413b80710f7e2c1c4c5842b15e222442b782290661184639c8f4900e2015c7a680bb0c222fd239cc0571ea20ac4155873894f708ec11e8b5916ba00a24e4c0571ea23d8416282cb0e733d1c78b8f4c80af1c1c02b81ef043a088c10b8f0114f609dca548b070d4e3c1c4e4935f0e723cb47ac8f5f1e263d547b58069119d272613b8b07042e088c10e823b047a14c404c916b0052262c27483f31e5a3d6478980691eaa3d7c33e89c89e0f1efc229898a94f7015c10b82230e0e3c1c53d96f52ab53c1e53d8f011e0e3cfc79880569e7f05040a380ba9e63224c10b8223043a07bc9278f2d1e923d647af8f131eaa3dac0338535119d3c1e78080570e1229ec2f7878f08fe11e42c094e10fae02ec3dc845b02a60da41d14f0180da01c40398f0114f73e5c53d8f171e8d3c063848f3e80af1c2402b8f011e0e01b4038807300de3cc479982b51eb53c1e7808057047608e405d8041014645ac3088f071e5a07940f1841b012d3c1e78393db1e5e3ccc1608f3c8c230c6c3084f5b9e7a3cfe77985f49e3f054c2f84f019e2e015c11d82391e5a01bc0f281e30836105c7a38f0114f53c5e0228f889e031c1c04b8cb1113a1a8a04bc7070ade160c351405780ae00340158047008a010402180bb012e1db43ae87651e2e0b9476f8f471eaa1e347808f5b0b523c7c1408937277e565c08185310fae3d8278fcf130e061c1c1dd83cb1ed2219c44d866a9e2f3c5c02b409780ae025c78bc709008e1c0c0208043001a02ec7808f158b9e1ffa780c1531e0202923fec78f0ff932c63c7958e812f015c0068043008a011c3818097014a3c54658961f28ae4f7c0528f471e2e160c53d4cb1814a14c400680410176010c022804707460ca476f8cb11e2e15b42c1857f1eb23d84a268f5b00d21eac77e8129299d3c5e7898f550e061c1c33583311ebe15a432081f51eb62f9c674860b19cd32c67898f551e8e1c24239870308fa1c1c9d087f90f2e0fbc3388f69079619143748cb103ea3d7a78ac0970eb6029402b80410086011c3fc940f1e0315fc2b483318e0e06cc35287030cd63d647ba8f5e812f015c00680410176011c384870302a6025c1cc83950b9e0cc4770c75b0ff10cc602b8043008a011c00681b308e611e423e93df15e21fe43cb83ef08ba3cfc2188883085e3c5478b405783661c2438180571e020cc44ee8ee10146278c78f8f8b0b9e1a643fc4f8f83520fba34cc23b047a1a627c5c7070af615e458385650d4a09dc53d80029e3f08ec11e876f0ee200a2770c0730662277402b8a2a94f73d241578f608663015c7c58f1f1e02015c0d987070146027419881411dc23c1c2b785830d4a))) (q (ReplayFast.packedGroup 6 0xc6e1fa833a8523012c18d8290881b165438585bf0be1102e206846308150a9e153826891cb190c1e581848493012412494ab2941234e2b494e086331e6c18c828c8c1b014430648cf8ef654da462c0711421230eaad856f0f26505c437916c90e31e4c2b1957b00fe144c9ab886f8e5216549e3484580de059410881e8884708ec11e8422908315142a88fb6843701f4a80821a901701f410dc69704351f6630a945a8f6701d40f647a980da3cfa3aac1b91e591d360a085ee8c230074a1845bb83fe24e22afc55f17ba05ec5f8455f82fe05f45ea442384ea012c01441c38efe13da016c55f2dbd00ae7b2802b03863e5c79c8423012e02ec03f81c31f2e108c04b80bb1e7201dc016442388463e8c1638f6e88470b34b72402d9f2e1c242fa87dd038611f43838f390f8a108c9ed8611059a0afc7e58f0b1e7a3de4270805f02561e6c04b80bb1de20074006802d0156508c147828d07ba0f7c1728f2510a207c40b195170652040447a88f711da16ec4c988e52dce1d54aa8808d0b3e3ef429893c08c23070c2118fbf1e663e747d196cf058e1eac7b785210f36025c4cc80bb108a3b94474800d005a0234a5d81f11e31108e21182cf059a3e62211d4b51f45070e02b87090f1e070c04b80bb1d7e1d343dd84230c2201fc03b87a90fba2bc43fc86150bdd1ea60e180970176015c75f84230c2201dc03f970c8e9f113422c81e68e9b11e445a46118c223cd47c2461185660adc7cc45cb8a52161a04bc04b012d070e02b81c31d8a3b0402b82bd1d8e108e23c87388387015c0df87bf0e121c0c38381c31ede5c24a4e8f2f00b6227444c88930d4e3ddc7bf8f8103f219fc57885310846159c2b9956d1f4e3dca211cf770e0646cc3a188410e7a3ad20e1c2c3057e070c7cc421388fe11e4a8b96312951070e23c88b70f7e09dcb82889d177506fe7ec8f851f263dba015cf65037e00ac0e1821304573d1c1568f4884271e3c1878eeb061e3e24139804b15e21ffc30a940e83871c2421189c90e9a070c12b821283871d34115802b10d2224c44581c31f120c3c00696fe842708ac3a68fcd00ae15ac4e482131faa1c2421187030e0e3c34298802b0b965c047be8611058607e45d78fb48e9b1efca3c834b003a01ec60682a08c23016477a8fdf024a55bca4b45cb8f1e1efc4e4853108461c2438187071f120c3c0278273001a0a2ca4a898b089a3c347ea8fcd1fbe3c9c7e08fb500b2080c467422b900a272421187090456095e2b385f08457108c1154213846e08f418a821302a2161c02685cb01e508ae38488050be9084e11b83150c2203c402685c50b0d070e7be8fdf0586224c7da402b8f1e015c23e8707005609dc21189c90f7e3ae429881c31126527444c8ed91d7a2144030821307e6284c4c582a11d96007477983290f6627443bb8ed513261f644fe880a8427015c0e188931db200ac44c8ed7108e527475e856b0e0e1a9c4e485310846084c03f88711d95070e01589c900ae108c2b5870703863af403d93b3272e084ea4a94e30e124f442f841c380561efc21187090386284c150834b0be9070e0d9847908fa060643e842a8057015c2b58ecf08f21c0c23e87071d86060475e802b1d7607d40e18ec71ed2109c11582ab07f63e2413996db0cd6190465f41c39d7a3aec76781f51d8611e423e870711261a9c2188ed9080619fc1138cc08057015c0c08ebd1d8615ac767847908fa1c1c1098f6911261a9c2188ed90f6a100c33f802b14f63bcc45c402b80ae224c76c856b1d9e00ac0288ec903861ea20c0c0571d86095c0c08f690427013c7c4418180ae15ac767823b0472224cacd82131db23b043da874d07e61d3c7648181038600fc00681e50cea1ea644c886f1dad1d3e11d823700a211340d3474d8e0e08e49d781e700fa1a8a12bc05708f2095c1398f690e73224c45a427380a63e2212bc0571d7615ac7678ec90386095c44c8f691f1200344458ec71d8608ec23c847d047210a476c81ed07fa1ed433a874e84af070c02b856b1d9e3aec01e84df1d8609bc3c78ed70f1252144c189891412095c4498ed90f6a211ca7988c507961f647c88ec084af015c239847d1ed20fac118c30f2ba9070e02b856b1d9e14c429a8cb11d9506fe7b2856b00ae08ec11c874d038609f43cd8f89061e013cb63800d00560a2c1dd81bf218e5b6c7688ecf1d763b5c3bf854d2a8619044c4890927722824a7494f31d7a211c76c841b03c607b40f793bc837f3d940e1879b061e0a2c1dd874d2d8e15ac7c48053009e19bc015800d009609f41b580570e0e3c0c21194a90d4e1ce412b81bf1e163c2477d8f0f1e0a3ee4118949e84af3cf479b8f111e763d0c7a0877f2b7e190442394d6837f01640df8fd31f763bbc7918fd71f7204940f894af2e1506fe0df867f1fba3f14795877f2b7e08c64fa94e8837f08c411b8239037e09c41398b03155e2b6c24982572ce106fe0df8f2b11863be20dfc0590cde08e44698f251e523c7476d8fb90f52527c31f886f09be02ac4c68da5037e2352469c8c31de23bdc7748fb9293e211c46948c383f2016409280ab24d63ef47e18fb929ce4f8404647398e0e1a9c01596db1d9e3aec75b8ebd1d723b6426f94e90c82058c05580610cfe240c5db88c28387070c7cb4423a7ba01dc78041c380ae3d6c77381c3001a) (q (ReplayFast.packedGroup 6 0x283e72c84c71f2e283ca28ce0307463f0aa18c28303320fb2a13c3a31f950bfe0cf82fea1eb43d4b4392709f1703e42598f8a8be75a1c2f9540fa1ca5a1c8e1540b852a470aa03d68527f3251c49153ed9eea34c2956d2ad11564ac29f0c72b26e54f760c7819f00514d2e9a582589f3b1ca47ce53d1895612b46b54fbf81f236ba626d3a7189a3efa9dec1e904d1283ea208a0f00ee099a9d0ca0f00ee4d3a7a1c6d71e853efe9ec8fbf01ea122c45e8e1d1b5e39dc1bd80f9116221ec75a873504be4db69a4897926bf10ec2664c4da74e3e1c626435d86ba283c03d8264a4d70a54938516d816e2eba8b5c7c521d701ec9ef4f738fee3dca626c38b074645b48b583a3117a0e2c6d78e1d01f249ac4e78c4d21d549ae87a843b189a39da8b6c38b1d7a45ae43e9635117a43ae70e8e7721c30a5421d92709db722f476d50df99d6070464150cd88f611c41f450c7831600a2855c26926ee07a2739ccc31ce606ec6c24fdf8e3222b27eec3b110a125fe1f483eb009e0a3248cc91912fd3b6e5e78bd30eed378e3f68de2823f13147cb82d9023e3b6c9d983689fb721ec9f34fd9875e00a2200c33b080209627ebc72d04a51b960ce86e49f0f3e1c7c24fcd86c23f341b245998b2e16641714fd5a41a46cc15791c69fa712b42548d849fa30dec1c38db29f9f012caac4fbf89563efa7e6c07713153f2e701837721c63f167018e592d0e3f0e14a837723813f0686f90eb058e0abc7f88fa721c13efe2548df89f7b0ec42404fbb838209627dccf6f07dd3ede240937f05ba1dda3d2c4eb0f493ed69a584cc899f127c1ea84ce9f63007c0f44f879f0e3a5422c844d199e39641c78085274e3ec27d9c72d04a217148ec4fb18746380c14a8faba04247047d3c07127953e8e16c849f00564db418e4f878716113422c848b086622f426e8e77095213344bc93491296257c7c393a71c393e1e7c382951b5e3af407a8869100a101c7d0c46906793e7627e85cc9f3702cc1714f9985060c82372c4fd0dca19ba7cbc4c711713e4e0d182529f2320543bb4eef8e563bba7b6c7f11ed93dc63718f709f1b21f4a824f8b8e6a097a7c3c0f9037209627c2ce2f1f0322f47274f7f897e12027bec04b28e53c262508f089ef3070439a825c9eef06743374f758e425ada7b9c4ff0f453dc627e866e853b1ddc43b829d08513dbe23d832491030c8419282d9074521de43b88810eed3db606182fc8cbb0eb432e4f6789424cea7a1c5270d513d0625993f89e7f3b5cb244f3d8a664332472c03b11c91bd62c08f208b77153c2dd45a18dea168279dc7cb2b153ce603294e49e6f15348554ed98b2a3b6279ac4b91d893b063988ec0919f1e9c46748719e0621c2444c4c111113b362488ecc9e6718dca65425b8e6a096a57dc12715f5210642096f89e5f1284b104f2b891e57fa794c7932b293c9e03495029e4b00dca9f4413807a550a16bc16b082509c613882d69e47124c77a4baf892e2eba75dc7251d75234e03988d29e3b00fcacb4f1b80fa5b7278cc7bd29613c562a7949e9cc300f47304f0f80de573a786c4952ca93c2e25195de9e131cacafa431780960c5a4e8c07d2b5d208603489d0866720843d883330fb62022782c49d049d0a463cd82908c1b1e743064f0389d25342780c05328fd3bfe2bd916c9df701fc9af4ef980a6514277bc4b92d793bd638f96c49de71c7ca8896c49de31b843a34eefa676094405781909dd71c640bd849704853ba62ca86170be13b9624383870999242e38f890a9db7130c08f82649db356042e74ed781ba59fa76ac0df032d073e25f83ad039e112c0c04ed18e4a185c3a14ecfa7da0972765c25f2ba204f2005c0ab006a002a764c73503760972762c39909b13b0e089934e9d831abc9b84ebd898e22d275cc1cf097e109a60dc36106ca02bcb054bbb893e57f41f44baf8e42091253dc81310f222c2479c4bb14f639fc2628dfd098e362461f80f9094e306c75c8e7d0e6a097c49788fd175e1d2447985f702752ebe25d8c3f18362ebc53d8e7f08da02dc75d8bbb1cf13aee2ca86170ba53ae660d84bb14f657cc73f4cbf8c0604ea60dc4bb14f639fc2628dfd098e362461f80f90982394425386ff0e1a1c9c3928d351cf2030424b8245123a4d2412f82590e6a06cc0dc8e7d198e1b545dbc87b0d4d2ebe25d8a7b1cfe13146fe84c71b1230fc07c84c11ca2129c3f38baf1cf22edc38687230e4e39ec69a80c1092e091448e8927269228a412f8259115a1cd40dc885310aa39f46638e290daa11645f8c87b11452ede5f88bb7181b21ec4584bf189762ebc73c8bf1097629ec3a48e7e97e3131c25d8d89094e13146fe8c3f01f239f439a825f125e23f423685f711e62fc25dbc4bb175e39e453d8e7f098a37f42638d89187e03e4253847908da2034457881311e63a043018bb71cfa1cd412f892f11fa2fc609d80b7177703041288d34976f30fc73c8e810c0623cc6fe8d8901f22edc38585db0bd20e8c87b4bb796d62d9c31a87770f1e1e5c369889e975f12ec53d8e7f16071c9430b87489207240c2f84adb80a21964b1e4aaf8e5a094253dc4bb142322ec74049f5901a1dda49cc4970489242e06082449207511c03c85ec91eb21e4a5948f391e623d461f837f1d0123d61be837b18a123ce7048c1b1bf90fd623484a9099a) (ReplayFast.packedGroup 6 0xeec0918f86816702cc3f150d1810a31d2851c45706b93f9e7f390a3024a04b486842ff8e5a128417f56858c6e1c2aaafc6151df552d61d684c129693ece4968c4d922a08221aed743189a0d723cfc3e70f3e0faa480c0c30fe217f42788901027d0d761ae97431fa25c940918dd107423a543f68fb32e8e0e8470196852b5a557aba3d1af0ffe477a7d9d74306ba374474a87ed02460e847e897250942477c3ff872d0b2a3ecc12885f70c1220ec4818e7f23ba1f549c3573b8942067c1f6804b04950bf624a82fd28ab51544564f7f875a3dfa7e8cfd12e76380ab65c7350d665b2aba2c71d0fd622b2ba1d72509425882ba0c93108d525fe1f4879b12fd5cfe15091c2ae7b010c0d4573b86f60dc46e85739a7f20bf2b9bc79b270d5cd603a81e2ae670b4c17b57318d9a4d32b97c8691d795cb6026944eae4b5c74b92972b9a7622f46ab5725ae3a5c92b94cdd1117a37bab93d447001a513ab92c35d189a380c6e88f7506e20b4c05f8923128e281474a57238b4e3c72b90c7290b995c7e4908915040d5c7624c9620ac9312cc4a5964906815c6e9fc82f6863724ac49788cd12a20c6ab8cc2c524f15c5e05f8138a06b411481a82c520955c5605f82fb9246251c17d5711928e0bdab6ad6d52046470c15d91eaae1708bc11286db03d93b3e39a8ecea67b4cf409f49139226083ab17c71b2e15577e1c5838f1d2948f623b827927d227d27e5c0412bbd3f1672c8e031f8a3f2c7e180f9279636440e68266a06f40dc91e962f20b540de81b82bb058e48aab86c71b09125c2e0bd8242ae130abc8e15707902e262c1af555f9cb2557c66756ff893e0f54b7f5037a06e0abc821570582f65ab2b81c015004e06a2501c4b909ad095e12b85f486bb280c262835cab9f125c485540f85920b34159928686bb048c50184bb07763e1cae78a030976380c2638d9101f2130472c829506ba503c667435d940612ec1dd812306b95be618791cca6cb125c9b24fdd8c6a21d442d8fdc84e309c446556cb8c5a3b3a501d3a714054ffe36d86a8a74314dc83f4fab875a109a501d5cf2d963eac22b8a031f565be422693a09407380c1bb8d9101f2127c0918fcb1e9a438c1d6844b0902333c9ff8a02adf3573cb7c8e031f565b2c2268fc31cb15c0630185b49fef05ec0de8ff6adff0c2424056fda0c222ac82e56fb84d201d49a756f988ae3eaab7bc49f033e038c12550f780820272851cff3214604cc87b56f58e0217d27f3cff31fce04a482b56f38b2a17d2b78c06f03c55bae29385ecaadf23fc5d7555f852a10fc938542788f60c727d5d5cf2d96509c24f84d31c062e04091837723a63d347d583ad0902557c21587c927be01dcb5d90e301f23642aafd1d31f560eb403d93df0f7e477416282cf23564084141955f2add3eae14982a11f561efc16791dca84f127c26994271c055b36020809ea84f127c2698b8102460ddc7e191d31e9a470472c82b7075a109c810806f2ade0724a1356cbad9a115cb6556e580da048400789dcadc71e3c3c88fb8adbf0a5473b491791fa245ab6ec80527e15b6e0b893ec82732ebc99e813893eb29ec4fa88b6adb35b6416182b723515b6680f82ab20395b56b6a82b9056e40b2b6ad1cb059e407ab69c8ab20dd081624b820526c95b3e4af891c8d931e3436456cdad96127c26b56cb82460e8ab63c6db2af5503e72c843f281d55be24f806f2ade0272b62d1cd1156473aa81c2692a064d3ab57c2c5235155be141956ead0b3af443e8806acfb0eb443e8428acab1b6c1165649900a22dab18c06f03d1588625d84d6ac1701eca3c5427893e1204a13819928692eee1428bbaabff58d4b4e88b2abfb0d941af87c52beb01c44c555df802e03b2ae7c4c9189956be4af8910ab5b21f475e55979c1e0a5473455958d7e083a9b8c6b326e1562e0dc84089f271cac7c9551b80f6546aac0c72d2a4155eeb4e93a5279601ec354556f80860f9aab6c4470876330aaa8c08501123362aa4c3af02ca0f9aaa1c3af07d14d6e07a8ebd04d24d3c4028869036603dc9ad549f88ea0ebca4f553f88c21332a9bc863033a0fb2a8cc49f1ede0f9aa85c81527cd540e0e38116a9fb131ca4f47e58b3620343f254e78a4e161aa72cf8b294a242aa71d5051f9a1f241b054dda3da46b417a90b6a9af21a4a824807898e4e8216ac2d5100e0d02a69c4770649534607c8400a99f1224485418794261aa20c1c5fd09e216ca002c187000a060a7d2c43b1f49532e37f87050ba952ee13d8fd8a96b21f40d9842a823f206408f54b38db610b47d694d2a9630b7424054af893e0a1443083e8880308d49a4894b080225aaa55c1cd2a9152a603680a0a9431fb416982f8a93f045c9a754979bde3dd46ab4fbf9f7e38727ebc0e91fad313609183bb1899523645e8e1ca8ff131ca39c0f7269d509e24f848107ce0a0ca1a53ed850a21841f65379a6f224ba46ec13b11ba25229a5c6b126e1046e9f68dc6822f046c08b4f8d8876502a7c2d34b09990d766268f851f0e0d72444c4b304bd0d7674a835d1b22509c7c683ad11123a4439a84c11c060dfc07c84b304be24bc4a8887d08520a4c1a188051165509e9d39426823b0474a85545784760ebc9b346d98db208b2a13c35d1b22380c07c9426a8a30cec507c469081d0d769a993a91cb2131c507835d28a1))))) (q (q (q (ReplayFast.packedGroup 6 0xe8a198c27b004a006c0f2843085af1e7443342878556471a02bc11b09760e4c16b972b00ae0c3c18088b504ea114425d836708b6079c219835d10d221cc44a888f11262b9c4fa849b09760d7409182870f420cc4571858b0b1e2c7e2ef93f095c755441dcd031115640ba198d76f013a0ee40d3807309020cc47964057897622d408d839309765cac22895ff08b610cc16b836709360d744348873111e224c573805702462b8cbd489f495c727d45718b1c80af015c3f190d1010a554424b8f731905015e1ae81232dca02947e08fbf1ee62d843d183052ede015c58f4b61824602941ae85030aea06ac7ea8fcb0c064fe47204b1f87721202573cae7167e2c7c5b08bc70966346216bc4bb06ce046c1c9849b024608e475e80f52b5a201cb9588951126116c9da96fb04d2178c2f581e905ae0044240809d060216347c3572b82365ca624d9620ac6f0efc1d05445896210dc68cc3a92c6d09060b5884e82373464b948d1902460e9408d972b274e0904a46411b81ea3af468c811b06ba131c11c93b526a609a405981c7094a5112427c84f07715de61df9616aea30ea4247823305a6571ab92c3a9292f12c4b1b4d19824634640538f83a74e0e7a68cc45b0237046c45e94968237046c74a8d3b1ba20d74b8a8e2e82373e0c9d3811a877b1fb413f91ed2cd646b208dd72506ba12ec091839f014e136424188b52a2e046c6de8d251be235dc1698f75077a247208dd49702460e7cb928d191f8635f408d549786ba33bc7278445292d3e0e25d82692df64ed407a8ebd06ba273c7c183bf014e106c1b3889303d2504400882889f074ed407b975101ea273cb92835d097609a475e886902460e7c053843308363e0c08d8fc31be15d46b928d571bde5d44b8b4f83ae4a046c1d48d19095e0a54b0d8f8312c223fcbd9977b1a21346668c97151b655c4641788ab25ad525eb928d5719de393c6f794972f7e125cbbc80bf124611a4b8857c7a7963e9c03d822499ff08cc11a8cfe849b1cb40c9824caf8b218cb064fd789463f5ab8ac38f04fe1fb4b8a533d81824cf448557c38972589aacbc4b904d1429e07c8eca9f97048c7d38fcb220e429cacb80c11a320a546984fcb9f96278a9fccd5127f231d26a8c1791aa15f0621b940aaf7f09fc6f75693ad26135a26ac4b509a95ef61d48ceaaf7712141e8424d81ca0932bdcc8750c6a1a8aa0ac72b278d0cae19584048f8f1f1ca0a57b782fa5ab2bdac92d12c6562abd9c2d3091a2332031c49d00c5562e1d484392b155ec62bf94daaf5f12444565765aeca17c2bd6c43907a15d4e36688a29bc75d4c3f58de2aea75d4c6f757ab886a3ed2bc2c21904d15e0e21a9782a9cb217cbc254d1863a1f743cd87f899d7123ca68977c990733846528c8329ca33aa571d37f15c603e477e57a98042006c09057a789825e5c40688b8a18721ec86157a589365802bd1c43908115e8605b831caf375e6c1e6579f895e0ea4492579d891e05e4bbb8f2aaf2f1ddc43b881311714e2e247977d27165a6abb8c46f06455c9e1da8428879f0ea41e756f38ad2027ab41c63910a132fe1bf8cbeacaf1f9c42988aca6eb0ea421a93749aa305f46a844d588a21352aafc469074e5e5aa68c17f2ee14f461d9842aa1871b34a404fd1893613624b6d68312d93b962ca834b2de6557c2f843c382fe429a1dfc0f506a24ed21dec4b301f20d74a68964909823892120cfd102463d2c169835d017e42d4b9390e301f235dc6c893d1078625ec77283bd04810bde237842a848302fc249823304820f141df90c305ed0ef624683bca7f305e40bf8ce69deb595c9fc8ef4af3725644b643c3892608cc47f8945119a09041e182f6989b3134490579985a637e2a46d48d1c050d5e11c84c7276a03d41b382692df607a40b5848101670d5c05943bd923a248c4b5894707795e5e214829306790ef623483bd05ed5e56446822eaf2712b42665791863a5e3e3cd8342af1b0c7cbc5c04b2f131e54147446590b250da1a1c045051d0cfe1a18465067d52ce44181d729655e1e0eb9482af0b141c3d15783ad8626d2b4dc17f2d355e0642f885910215dee390977aad875b0c266577f90be22a2bbec48f0e3605fc121577b9e563dd464b4f7989623de2bbcc4912ef23dd2b8ac0bf05f63dd208dc35d1c4a34c473b8dc702361fb413f9714a9e3014ca78577982f25dde4908959079958de0e08735081258dc12e5375899a4dd41e75775aeea38942228cc2aeeb10fc21b8cb4aee75dcc71284411cb15dce21b843b1c5d5dc69c583d0aedf004400c809caedb217c3bb576b8042004c0765709ae1247aabb4c04b00920f9abb3c1b91cb15d962fa85270c515d8e3ef85f4aec300340d44f91a7f63e42bafc3eb009e0fa2baec017001a03babadc023002a03aabacc0412aa95d5e7c8804507cd0d769d3835caadb079c8aa4ccfaada396421f8ccea18b12648625755887e4552ba9c7f11d5d5d460428ceeae9f1e543c883ec9b5706f40dc8daaaba3574412c459d80f60d8a16fc2df0b395d3613c827706c15d2e2cd93c6ae9358dc2024f9187ce1e7c146429d875a218442d829c902320447c841dd83ba076401457478e525cc2ba1c04900960fb2b92c383071e37bab83d70706c9428e3e2898aa03b1ca49e34f87aaa21f8e816901f055e40721aed0a306ba) (q (ReplayFast.packedGroup 6 0x3dfa1f2c49f061a0f92825d5ab061a17421f2c3e5049536ae8258daaa5ff4bfc98885392649503e13c831ea10314dc84052ff8a8a154497f4e838e221c3c7414fe58c6e3f92939c4f124e549169e0850d118e1e741f6516fa2de143a918c7930a2545ee8bd8ccb0d6e3a2a8bdc6bd0d5e33326d8c0531b6145be250819f009a092a825d40f20960ad41659044a097503c82582b120d5431ea2086a2a07b2bf405f8aa28f9311d41f742a78f92510415340db81b600a281ac79b2b953f961d795629ad70f746b5485d90ba50da7ecd70923593f06007800d02413ef67cb84c72a0209a27dbc49f1f6d3ec60e482249f371e642864ef58086431c051488589822214b93405583320152762c12b024e3f92739d0e523ce04a485b4e4b80e6389602280a09bf3068412e4df1808a52a207fc3ad01fd371e11383dd045936f66de8df11b8e0abc16390349be336f416782b92069371e81c82bb245936f66de8dc705560b0c81a4dc7a50e0ab48354dbda48a48c415b903c9b63127c02680511f7136ae6d5927124f20b3c8214dab9b56416c15c90509b570aec15b92aa9b0b0ebc6c2469b8d3656726c2c18b02dd35de15591aa980b0dc47004a01980a28026b5d3c107be19ba6b0d34927e534c625082371a334dfc7ec8480940328046d88383183130161c58c04955f037c5574cff8342097a605c4a1046e1db47cd8fbc981312bcb0d4c0586ea0e0460446838e621a0a59cc0171f6128061bb8c0a935b1cac7854953aefa253ea528f7883a3044c0e8494d803200340d74945896608d468c48cb90b25db2307c59501c218649ea42fb818a1fbc17d8f22878312fc76143bd82264ed2182c46d1169098606287ef1de900de0b393a7180a0c1472780fb1b7a00dc692849d2cb21ffc6f190f10976127426b8451077903ee25d8ec4806f4e9c6f893f1100a12ec45a8d7d1c4a0d9c7e28d7709660a5420d894b1402254c498894f12c625344a282d309260de459c8b3d10d2392c0e087350816103c13083ab01ee03ec07e87ed140a528405b8037018a0b144658e41108626b430c945b0c1e055c298842e860b4e9c60284bb1afa0c1424e965927460e6487887ff1bc60ef625d849d09ae4e9caff8fc5116a0d9cb46889303ce107c8bd916f055e4692182d3a70976301476293a7180a3f1467f84bb1afa57fc7e088b506ce0c1422d80a709ae0dac2418d61077a10dc6988dab1bf2371c39084b304fe1fb41e043bda74e22d443483671ce64e9caff91c3052a0ef46e34d619ac235ac6c2827f05a61fb41d484af2ce10c16434977503ce107c7398379060a45542689152860b21a426b8893083e079c8a8830522be59ac157914e9f834e9c70e93f1180a3f146d784b3097622d443488051afa39dc7e084370752586c4b28951083637bc762c49b1d89106e1b6841a980b059c6308c2106f230bc25d88b510d24fc44028d7d187610dc1d484af052a586c4b28951067a0cfc16882d301ee304c24d95d7180a0ea4a4b836718b9575e11c90df04c928961cc93a288370b4c19e43c1a942106c4a383c1144a5ebaa93c44519dd106e24787210fda25acb388a1d078e5eba031c41b00c53f1625c8ec29a334d244af896b04b20cd4202416780ae059c26284c114f60a8409184c507461304aef8fc52381059e02b8123274e0e8c68c405780ae127425d966f02cd43c6a2f95d704950d5e3f68ecc860f1e3c3cb88a082cf12ec02b849d09b212ec9d38d7d00ae127445a8123073e549c0b3845b10d20c1c1b3889307e20c1620f835722be20bc8b04167846e43c4182824b02ce1202739cdf11ad637e4b928e18883f107c73956df89625ed2aa8c72b04a1549e02b849d2c4117362ca86150b991846bd486110eed523603d93b0a1bf090424047b395ce1eca868cae72e6936aebcc8dc6883f36ac86f435799de393c73b8daf1d6a0ea421c9496860f015c20f806321a2131c13493b51d7a08dc183835709420654b3f845926fe02bca55974300825e527e0d6df1c390d5e02b8ebd01ea131c9da841f00c643441838269038e09041ab84832b5a06cc43493a71f813f16a62829529193f06aef8fc5117a3f021abc23726fe1204a9380b2860f131cad68057083e018caef90d104d25bec11b900702d60594aa884a106ae1204125923d060e21841f75551999e11748e94fd18ec21fe27c3c2d32b89107e7c384c700ae08dc091841f2c6e4ed413484a31fa24dfc8689527822e4fe607190e38326092a868cbd3216b22f45c0441f898e015c20f96fb04d23f44803c4c72b5a0d9c0f44fd1894608dc0b581652916092a7e5c7eb1d99107e7c381232c6d090620f82409f8720bc8474fc19cee3a547278fbf89525e0a7c3c057093a280c22b841b9d7a127450184c704d2106cb7d93b501ea08dc12084810166522c125836727993dce14a833f2c0a102a08dc85502fe401a02bc11b00ae3dcc26084c5298a29ec1508fc329193dce08d80571a3322d468c95df06ba21f444a889308ba476c8ee81ef1ee63e1c8e082bb204208740229109051e3cdc3d091d49f0f4e9ca8b4f73a3ba50448d59527058e408268cd5df06ba474c6be9772990742d4810812521c5046e02b811b178f12ec7e84b61808a0272573c01f00320482308c611004604821dfc3bf07452b8e2f585e30b09015e0918057274e) (ReplayFast.packedGroup 6 0x304c62480a7073e12dc6188e3b0112240433795e7254648ce05280432d1a379caaa91b9252e18a491952a39c7630c47278607211e4a66be986289203224444588930faa1e543c78793182631247249299186238ec0448ed112014a66448888b11261f543ca878f0f26304c6248c311c7602240538e4f0c0e1aec93192f3265a426415586292dea4a6a890c3c922414a5e7629566a1df43bc93149019862390c6df8e3b1c920e0c4804c499892029a648cce31932031463b4c4987323244bec9297213e312494c92a319b6498c928854f207d312671d8cb70116312484c52a3a53209fc64c5299989211149795297afb20e5c1cc97e9029a1d2c94c929725464b442228ce31932336c13f85f923654b467218e3b196e17e4360932ca547549c7275297a5e64a5c96f5299afd21d2cbeb808f083a46e4919d7fd24664bcc94bd2ef21a61cf42d48eaea4674a8415583c725364a5c39e8e4e9923029c648909f2fd205342e8509f845a4ecc6f5cdd7207e41b4155904c9baf375c16182b72465375e92382ad251132460538c8f1baa5f8461d8c912fd23122648c5d1029a3126817820323d930ee6748cef0d76336a609c7930f1e1e543ea889311164b446248c132fbe421461d80a52fd231562e8814d014d30ee44588930f2a5f5c4488c491da25fba609cc4925a21e4c3c787950faa224c445889118aa375c60995f907263b446f588bb1156207441a8c91184221f461d969d052a4a3c94c92a30a6a177c9494deb9122312476888bb00ad304e3f68ed11176304a6f3c7290cde3c140cd96b51d8a0282609c0571825375e6ea97f0991f1ca433487052e4205442ea4c558fda3154bed8dd51bce376c64786b70d7a3764afd8dd69bcf379c64b86b50d763254afd8c929bcf1b0435f86b91bce57ec6f54dd58c4a43ca669c8ab103a41bc820909f05560d2c8274c5598aa22ec7688c9180ae313a62ac0a51baa3b4445d805717d5312696887930f1e1e543ea889311162244bba87eb0fda5fcc62a8c91014a60043f58cd318920214455906f10fa10fc72e5801814a1fac6ea8be50c120224455881d213e41ec84885350bbe421a6eac08b115620d483d90910a6a2c7c8434c91814e579c1cc8ddf1baa1afc6484c558fd622ec6f18c552ff70e64afc57f38fd65fccbfd88bb18a94e469c884faafff18143058c4898ab015c62a57fb8fda1fac05383991bc6375435a887b1bc15fceb2f861f2ff55dd696887930f1e1e543ea889311162244bef90852eea5fccbfdd3a72ff54a8697c82ab25415ff696f82ab25195feeb0b97f9873e5fde24d97f58976589abf9d7e90e965fc6beb97ef917600dabbad7df210a0294bf480a70e96051c45d84bb10fa21ec9da84d7083e079c24c977523255fa60a980a6afbf5f7c928924724de22ec2a7803304064cd2befc2c3055a00c496f92f92512153c45d93b3266a07e48c95085a13a41e481f906d117600fc155904d276640640fd93350a6a4214a9dd4fb1df54cd631f953aa5a31e4c3c787950faa224c445889125a25f7cbf09334afbf5f7cbf3d7e52fce4992968c78f0f2a224c44588912fd25fb493192f32fba0aac15e909925365bd496857ed8f1e1e54449888b11225f9493282bd05860aac84c929d2dea5fae45592d2adeb1eec038898b1106556c3c9878f0faa52f4a1095292dea5ad2bf4c88b0f1e1e544498891266a5f9493282ab253a585cbf197e785864262bf1c071083a0e5cbf1526591564992bf2c8ab25e94a76455929cafc71f54449889113534ecc4d49554a66b1e3c3ca87d51126222c3dd889124c64bccbee82ab057a426494d92d1297a50840389335131610744148883072e4cb4aad86292dea1d1abefd7df01495f8693192f32fba0aac15e909925364b44052952902a61742befc837115620d4997815325a55f7693182c325e55d8600c9760abf3126cafc57db81c20e6419057d98932572c26b5315a62a22ac9895099a12e22ac84c57d7ab965a22bead3950e7d57ee39495faafa74e9c30c839ea86f10fca1b534d8e461b2c9a657d1a6ca5f3ea52825caf9b3caca528ec8af97186c3a2560d875a112cb0657c9891e090abdac07727ad4aee95d85510a8a4ad2bacc289051600343ad898aacfb1134b3e4fbb89623eeaa94c14d2eb13bc63918ef09e6b126c79a42df891e54a208cc11905bd5a0e1db9682ae9b11fc01587e708e60c8a0bbc4df02ed2506257894098375d3460d5625894658929c6c0652719447e03a911e9443137c5104ef389263bcabccc11302b92eee3c88bbaa12b1a5c7f84d619ac2275a83ad0750a924252bcac54720495e0e1f4957f07cd5dee2498244aedf11b4215576d85060152bb4c6ef0db614baa9bc4592a6d5d0e00b800d01e53f960c58fe4ae571e7428a5727895a3b22444c0f911113fa67f3812b024e04bc7f44fe1826e04d47f04ff180fa14ba762c017001a03aa641cc831d8a3fc409890a0a593419429b9066a5774aec29c92c8ae134b7429c92e69b6336c42875081a5fe41d48409094a0b7416c829853720a95b963ad852eabbf1c14380866cab9711d423683e8aac70654117401f803e004407750bb8b5a42eaa27c1690351503e13a940ea8671264a195441aed2513a7c9c4a11f2550de045820ca64b40848ee82bb238121761d8885ca60f15449834f7f8472))) (q (ReplayFast.packedGroup 6 0x247c9b244078012101c7188c3b12aa1f5420390491c7530ee21d887d1c4d25563ea84071c761e4c449888b083b323c97044079122222c44987d50f2a1e3c3c9800910d2124461d8e81088244846ea8ea110aa4b84924864124de21f443d8e6509520ea41e8895512be26d4203867d055a4bacaad841c9bab22fcaf38ea69877224444588930faa1e543c78793001230ec337924b1baa48cc4559247086e0f1c72d926311064a5a923d121248e151c29a854f04fe4bbc974906d1ba601cc469804324c94a660a980a0a46748cc1e388ab24a1375694c8dd4a52f3a4c35a95e71d29375662491211baa4b8474485350a9e1ca4b9092eb20de234c2ea524b9122222c449878f0f261104890929725c214d42a7924aa52f110482452658142054c19050499122222c449878f0f26448445592df0a6a153c8244c8f9122222c449878f224214d42a792649877323c448888b11261e3c0048c3b1d1e4a5c94cc43710fa396a94bd1210d7643567688e949877224444588930f1e1e4c0048c3b0882448429a854f21aa4996445889324974bac772906e987730ec747844121df48cc9704c8f9122222c449878f0f2600246478e8f1d5211046ea912121de48ce45592dea2435f9497950ef9122222c449878f0f26375429a854f21ab22ac824d2e920da3b9643d955a9bab4be497a92e10a8e14d42a785ad25e24bac83788d321a9323e42a8c3b09e23a2422092f50d62492a61dc855262a4b843588441086e3a4c4418e5a98275efc72749a99ce213c4735441da0ca18fc837411b8556412202bc1710cdd00263c9878f0f2a1f54449888b0f762244609811b001218f464780571352585420e8dd50d7e30ea6ead7e524ca0aac15e929d00e24f7c1cb97ea883b5fecbf4808f014e0e5c0a6841d0ba2378c35d97e518ab4994155929c9353015c4488c13023600244d492332fd926a600480571122222c44987d50f2a1e3c3c98c130236323c62a89a909e202946ea96169353029492a92e1055626a49474dd598aa222c449879511221f543c787931826046c0048c8f014a015c6ea97e524ca0aacbf1929c9bab0294beb8e430d623ab487788831bca39ac13f843724913156455811a80af224444588930faa1e543c787931826046c0048c8f18aa029402b97d710aa38ea62ad7e92ff637743f88c551d35015e448888b11261f543ca8c13023600246ea805703365fb43148901265d37567688dd4991f5f9c6478ee52466066c89052338d76448676880569dcb5f9c6f3863f1baa1afc27885350a9e338c84395010459379e455907b24aa0b0c9704dd59d361fc46ee849b2fb2580471d8e6510aa10dc8f74c8fafce5fec64796151bc61aec7724c8faff65f9c31e8dd5191e3a9c6f786bf187608b4bec95011c9e448413f90ca991f1aec0cdc6af24dd002608d8c130f261e3c3ca87d51126222c44880092fce066cbfd8c8f050e3a846ea8de71d65323ebfd8c8f246658ec6f15233991e5fecbf392330fe23a6c35a924b90f63ab2647cc8f014d48ce6ee86b510f637b2772ce9b0fe237720cdd7e7033619bc0b88ee52a6e3c14af380570e2648cc71d8d470922090c4908959249549be43d8ea4a4971244455887d2c963992919cee52bce015c11695012766448480d90cb0c5e19a43948629120241241559068a243153c2a192d90586492a80dd01b21960aacb6950cb9156410280dc8ab20f6413c29a8efb210d3b9643d8ee52242406c67686b52195406e455904120de0aac0fd904f2766406a890ccdb1d4a1adc865d5e700ad427e43e8e649dcb3b94045808518a13b965f6808919b5066e7508c5b01124264750819b00ae379e35a887b1d61066eb948de68013046c60987930f1e1e543ea87630ec2224c44588910012066c02b90ef2bce379e768828683375fa46f38ee50e963aca004c11b18261e4c3c787950faa1d8c3b08893111622440cd8de71dca3a8467486c12fca10fc2228e711c920eb40044ee58cde010c0518019014e0534bec81a7093a55426f3d7e9011e029c1cc8147029a1744143866f2756312405a847708e2135a624c7050e0219a2143cde90fe23aa20cdc11b18261e3c3ca87d51126222c05297d7189212dcb46819b1c920a1c1c995f8850f354c62d8de9252e09fc05f88ab2195066e3ea80a5096e5a3439b811b18261e4c3c787951126222c448866f0336427ca5480a12aaa126c0538de71d8a4a6448091b3050e315c3f88c14850f0a1c7394c499126312484f4a0394063126053849b073d046e60987930f1e1e543ea889311162244624811b1dca43bebfb80a4a13f224cb104ee591261e543c780a702360e4c24d8deb2c025a7208dc11b1116224c3ca97d89203240462885f918ad240630386011d35046e448888b11261f543ca878f0f26304c62480a712023b9462480a7073e12dcb2d811b014a427c4a6968ea13f08a49d985bb23da0f1c89045bba54249ba08dd09f035616ec2228bed19b631dc6748089023516ee96f913925e616ec8364ee59122579c4488793111619bc1cf84b70f1e1e543ea87630ec2224c919805721de1ca4b5a8669009218cc317811d1dca37aa877c62921dd015e02b8c60a1df4a8c13f90eea54737946ee8c150c020224847523391221e4c445866f0f1e1e543ea889324652406448888b11261f543ca878f0f26) (q (ReplayFast.packedGroup 6 0x19ec8ae52ad88ee134a94ed2ad253a4aea966d1e30996475295dd2bb0a9a14d42749204a57713a427391f90a8247ca956c7610a621da43eb84e723ee4ab429b9214a55b13a490152a3a5fe150c2ac854f26014a8629a854120ed0a0601f8280a53b14c43b087690fad4a5e2a690829fa31dbc7e85293837643ea948c4c3269d4a3e39296be9eab1dbc3b0801509ce008c11b8f5515424a3c313862101da2a9c3fc8edf0b5a3d92947c7031f5149be27484e724de47cc29e91f8a4df14cc2a49204a4cb15449d049358b62573a276c4e909da24d22d8c0c10b61497627484eb24b9497e49089b30c91497608985eea4b3126426c52558b5647ea27dc64509f5040e081854924ad281e20a95228fe7053c87b475793d227cc50387f30eae215a928c07129a948ce3228e6107924e6a82dd2bb20b5379e3c28de6a41748cc90a920b0a7a480a925d15d0e7a456a874d0e90e7a439a33dc67b22b219fc904467b8cfa19ec8b25249a492443431f9118a493190c32091fca48f4f040708f00a46748cc9068541240148ce2a9853b2409448629994ad2e4543be2bd879313a9435601f84f89e07014c78196c8a197014c3d093c4a13f3e7ca7f50998446028a279c4f3273227a433b508580de5472837c56902a6392a79ec06502523cf214fc417053d4126032950c9bcf00e46f3400193d2279c9cc94130001406e0fd94049f9f52b47304f9f809e5662772c153014938a63ed881b0fe524fe49f82989c4b284c7cf8efa8f8f13a43e34de78b5a13da6ebc87f0d45375610086c489e71e0c31f85a709e5334e0388e24991f1d04ad34c558fda1fc462b40018a66169c3c28521000213da40fc81f0fb60bd43f946718e5249643384c3b8fc60b1c15d91a893e33bec2ec93c6938712b424283a9099a25144bc49bd82f63134b1741a5834a1eec3eb49a9898e5a224c5c4bb116926160dc93f308723eca3c5c59527850a063c69390807700ec3c582808ea7501433e87530d8a215c50389c2926701bc021898491af11f423c84268ef30c34780467983f219f436245bb861a3f3a2d1c9bd0d1910763db942c877f16b401c89f113a5066e45592cc801306940cd87930f1e1e543ea88931116224420e80090cf20efc2a790852036432c44182bd05565bf44558cd32af6413a1dfd7e72fba4262004c41d0f1e1e5444587bb112200242d18c5524c60aac94d4009883a066c3c9878f0f2a224c44587bb00120efc92897fd0b4701c443e898a877f22ac40e883724aa4b0498c82ab28424a3a004c19b083a06943ca888b0a6a0024455881d106e3b9492f92cd26520aaca1092928013069429a878f0f2a224c4458009264e0efc2dd4009834a14d42a3819b117a107400487930f1e1e543ea88931116224431f8ee524ba0af415583c725964a442d18153263d168eaaa80a5074a010ca18866f1c55107644588930faa1e543c787930336224489081a521de153c20e85350a8e168c77292e88b4722ac40e92f125f6177c975441dada64212203d1ad23860ab481143bfa9f6556a0d2c19b00121e3c3ca87d51126222c44881a5117a38a4434887d10f6394473e84370752101c2638ec3187e0e3c1df92ac880f525c6c441a58ec61d841f68171117a21f472888bb1cfe21ec73e81a5080e34d49b081a3198e39ec21f86b322410696ae58ec3034a0e3c61f44079b1212c40e087352fa10696ae58e5107da3b0c1df92ad087e331c0c5819929f9066e00487d503360694740843b213d06960cd84071122222c44987d50f2a1e3c3c98009083a4c5443d81a5088e10ec3bc88d70d6a168c67495e719dd168e448888b0f1e1e4c44987d50f2a002420e9315080e21ec0cd81a508761de4a9b85a291af3ac4a9b8cec8ef31ac443e8e74834b06943588e928cf3379c92882c320f110760cd88930f2a222c20390cd07da22443ea878f0f261d8c3b0841d09e219e429a854f0d7618fc3bc9087213a410480d82ab1106284c82747798ef201c403992930556497a3bcc04301423bd446880cf029e1d2c75746798012224444588930f2a101c0cd841d0cf221f472d843f19a25aac69e84f11d120fb43bc887b02e221a474990d50c5a1a0c4dd88ff26c91de6203888b11261e541f6800911221e3c0cd841d0cf221f472d843f19a20664ae587630ec214e484c821110f63a4c9d395031c0a5a746c98295038245e233cc87d087618f44d488bf1da2531220ec8911116224c3ea87950f1e1e4c00484070336069420e95370876168e43e8e70883b224444588930faa1e543c787930012101c0cd81a5087621f42238cc4834b572c7479537034a3344045843f1cb6220c74986b92132028c03780711f55066e20e888b11261e3c3c988910faa1e5400490ef2242101c4348e810ef23a840cd8ea724de427c89086b319b65aac6a384a90c5a1c6424583ed02e218fc97c85a31da23a6a2d1c2330fe2168c2d68ddd048e52bc48e83a712be25c433c8408883b222c4498793209210723bcc8910f26101c0d2888b11261e541f681a32a6e18f43c787d5224205c41dd877918764b8492488d70a6a153c975893320dd235e01f848b1a8e13e44c6887d26ca235c73288ff050212a44bd8381099930ee203888b11261e541f681a32a6e1e3c3ea8171115641249378cdb1a8e21f473281bd232608149d98dd692ab) (ReplayFast.packedGroup 6 0x2a8456884ad03763b3c43488b09543008c07a4a9d8efe040a546c7412879112622493ce95134744913833921d929d606e831c94bb0b647e64a4988ae06b200ec087027d005600e80150afe027a2d0ce970b420af416082a9250d16862d082ab2e312906b4980a6947712ec45943bf8f0a0efa4f6c53d0aae41c23fec02327e11dce5709372804f3f4401380150dda1b7c0d4476f897e09a23b4c6df1fa11d869169237056640e22d0d271055e4aaa275c6ed1fa1139e316817b0b4225c2208c29522a1096e7da97268047008c52b40f38b52169c85f4023804617dc53a84e9004e007427584e725d21044079876115762a9c54685fb046a2a842f786eb0dba1b4407b8a5d155a1ff40f28ab304b61c5c8ab87350c5a27b449540f381e64a3a3b0ca750dd229d401184110ec21bb497484e909ce1da42fd86df14925c0c8868533221d1da653a802308221d843b98b8f10322c641308af901f622f45b54761976a1d845d086df0dda2a2497484e717865c0c0bd93a08ec32bb49748027003a1bac36e86d12e062a245e181e5179a05ec949441194ea009c00e84c7147609a2079c76f0ec21f9c3fc872500564dca011ca9d0ed229d400a84eb09ce008c52b92e9148203ac079862508212a763b4876f0ec21fea520c76f0ec21fec52087250e822bfc9074a418ede1d843fd84eb09ce4dcc2ea8aff1ec928ee37690068ed31da49748a568ed3295c5208a3b14ea187c2738b170ede1da43b087f9241e20bc37487d72419290651d8a7514ae290425d88b5093629ae44a84d6908321045634a41948222f454e4a41804e007400a8a41117a35f437686e90dbe1b4c5a681e914d65c0c04f8b6b16ee2dec0438ff6948322f45204a3b94ae29d440c8b1b0bc61d0430f952726e628ec77e4b1b8ede1d84274801509d6139c2f78b1b24ba549c3929439166e2ed258dc4eb09d217bc273941b162e2c6c5da876f0ec2139c59bc7f9164747d485d920e96370504ab386e917412c5e07093b69627026c0ae4ae189d2139ca914ac79e623b8a130c49304c1097e9bc825e952f1274af84a759fa2295e2768bd294772c8c52b44ed9476131c1b38a3b2b5a28ec26384ed004e00749de4a518e2a50c251dca3b162e4e9c6be84ed14ea294425894ac94eb22ec5444a518e66262c43484bb06ce2944496896311b229d456386b703761a1c76086f3152e22ec5a34a97af9a562c54b93c316ad2b1e5ae958b166d29469f98ec916b929160dc80f921b51dce2fb941a8c535f54bbe44ed8ee613b431486ef0ede1da43b084e9002a139c01187f9148a28ecb0b87d7073203cc57f90bf240e47ec90e853714a129163878a3b917622fc5c4470f89765a32276c629216a0ef427686ef0ed21d8497d87d724dd13b6373870f0c521ab427684e909d618642f685ef103203dc51d87310e7e275c9a48b171ef2097c2598d7d162528ee5708b1b0e6612cc67f873e8c531bbc37384ed0e6e291498e941b0c5250b43878a3b11762f3251dc7310d5a28ec39f470f8e2a1c3c5564a3b93ae4d2458b8f79158e35f451d541b89d200742758023283617b258bc8bb15d92b1e4eb9349162e3e2c6be8ac6962f2c5c43e93a716252c5ea82898b117e2c5a98ec6ef276a03d42f1957b148a131cbc2931d09da2e6439886e7172a549c38686ad04d206cc75e88691d822364afcc9db0e7d29165228a570c0e2e82522c60b0c0a2912480c9010bfe5ffa98ec4e909ce4c74b5985372b331514839557b91223af2ab3c4e909ce48048fa853920514c7627484e725fa499498e4913ac5e05ec48944ed8db613b2aa8d0072921549e11c9372aa475c3c75f551d82fe4c9aa7fc4c706cd53f63718584a9f74d247bc54c5855a46caa56c4b3162526160be8984a8631cfc9ca82de8343068439f542d846e1cb49b953e189665f329e2c43f04fe0ea4bce50a78966429a7bbc8630dce3dda325d77d2c56192a9e1c23727c14e86278910ca46b48d4b84906aa737215488c539190aa46f2997c295239942d63b7876109d6139c39680df0baa3c2c3fd4bd397a64c6485a5329837243ea993d24922254c6697a8036a62b18640af52ff8e5a037c12952d1898e5af2964c72d2d4106061d684c1030148d696485450aa24b62864d1e5204615148f550418a7240b25d3d02323c614e48f24b9ba48248d41599040967f026c1174b0f875a112425a8426961712e4b374a7588ae59ca528caa1171e031457c4a49974e05ec53a47fd94ba2acc0dd8a8c8ee71dcc9688b3f07761d8400a845b17360a3c5248fd10ede13a4273816714a2026c05385870b160e6431187fd1616378c13f91b89493116c25d84d7093622ec5878b3f173612ecb46845b09ae126c45d92ff014e1d8400a83bb051e09fc8da873d23664c5452b809b0c46054452490c917694c5609180bf2eb642c297fc4bb2d1a2aea5cdcfd1253a2e6c97dc8bb17414be6b6c8406967f1dcc7e88b3f11762e245a392f589322e0622b9620967f2e04b4f8b3e8ee73f443b787690ec21dcc45f8edaa5e71304b3e52d197123f4445d8b809fa34a749788ed1171e58e4978929d154258545228ba1002a008c2cf80c101da3f4496852f18c361d2a975c5e30e954ba611b872726e54b8643388a896472bb407c8b2295ff2bfc5da87f1161d2bfe3f587ed15fd4b463f590bea577)))) (q (q (ReplayFast.packedGroup 6 0xe0c739412182460fcc09083831d7219f45514eb982421dc43b182751d7246b417a87fb23d93ae6091903d0186048c009801b013a3ae425a84d12042021475f937ea04302dc852939314e53ae609183a48243048c009801b20423ae409091a9013a29840428ebf074a12d4268937ea353048c81ec44f274e0e6a090c0b702461d8c13b801300361dd413a840702420274b3f819715e6219c580885523dd3ae609182770026006c13d8275207a101c75c809ca07b12fc11c812326fe1344b1b502182460fcc5518e730cfb09dc8e08275235609dca08801300360ab4810939d28d2028404e9253249e454c8ed8531043a475c8ea80670cfa44243c68a209ce70e3c5864aa384ee09d48d691c30552474a547c12304ee004c00d82752db202845518a8f01822bf418994111aee160409a82b1238d0c4e0918013003609d413b96d9014202dc81e81230026006c13a82772db2028405b82ab058a0c4c8e54aa38706030c05f8d771ce62a8a6bbc27704ea35dc8e04e738246004c00d827504ee5b6405080b71ce640f68d482b9236e0c4e929924f0b020c4c2e84e738026006c13a82772db2028415582c505ea472c8e692530b020c4e1899514824302dc09182770026006c13a8021235a470c7ec84070552494c92780a123a6478c2c08e7323ce04842d483512a2a40f2852ca59017e29827fac3a92f453fa621a97249fcf10d4bde4fe19fce3fa47f08ff5026242928c8cc55181e1fac60a50ffa85a40548c881fd21fd50b6a168fff03ee44caa16c1f303e241a2a11c35d189d41c69509070a837005c00680ec8fb3149c3ec53dd989a4d929e1cf77278254da9dec3ad08960faa9d5d5eb10cd49be38c896ea1b7396c45f8e771cb6497473a8d8724de585461e93ab1f16436a9d5d25d1cea49bcb0a8c3d1f0634cc49588ff299e3b44735526f9f0634cc37686df198a5c9c738892b11fe5c3292ec87b0da622c43a3874b0dfe49ba7c1d25d1cee3e0c9bb53a18c325482261c11304cd0996261811104c94dde45f8e5aa6e721e4a85525da4ba58e29a8c0f90366096292ec6ed198a3e0c72d86df1ce21c9c92e87492502361a992c5f70e9148f61508dbc9f074c9425d8f83093a4d427c1cf831cd612ec61e931d1b0e39dc300870f06ce331491e8e749f07127425d84d926863e0a9a8c4d713162254b1c532589761274b2c8e6b09b20e646e487ff0fe24c746c3870f06ce331473a81e70376458298ec49d1616018a5bbd34f2df62dda97dc63703b61a9a974d6310022503294ec6a90d4e177c949c6ff0e854a3e05f97392d713fdeb568ff71d911e9616c8365072a0d7c9be87a506394a069da85e301e949be2ef86a2a4bb497449597270da639d292ec6ad095a23fcb868d330e4e1b4c3748e751cca5c9c0dd901f125a21a448a88b508da4cec0b89613040e021c61e523d8e2206ec35b8db90cdb12cc86d46698cda5bb4334511f8dd24bc286dd3a71bf543562568fb39f66097285dc7272be542d636996148c971c6c32550398c4e1d2a325c17f0c95407e0dd96ca9fef26cc4964fd1902620343bb4fb7882e3e9a7cad667067d28ae1ff83fb25010ff68c683fd22e50d3e0b38a4c862743bc3dc878f1dda1f74a60856f069e3e5400d8a2b26fe0c4c3fd4a2ba89a28aa7cac7dd0eee16dc7ca83a2869f0d3c25d83a29f2b3cfc1a8952a9eab026404980289e7f1fe43fd831528053ce6aab93969107220c0eb93fe9e631eac3bf85370fa113e601c84f885e70bcc0644ef5815e012400a4eefa69e11b41284ee38f1a190486a412da42643b4096903280174d940058bae9d9f131c9bb45018a0203942e74e978c5a1cc43424e138e4a18943a44df98392074c0674db98e6637e439f459b8b3620342f84d318f8a0d2c50382a0802b00549a84d19802a3eda67fc0152975306e00a8d1897a700546984bcd802a3bd25e1c01527b9232e00a88ca83bb00540ee4bb5802a52aa5d0c0152f2d2e6600a97a6853b005414e4811802a20425cac0152f0127d600a89f4971f0054a814b89802a527a5bdc0152479047600a811c822f005408b4b77802a3bba5b5c015183523d600a88f490ef005443b41df802a077a5aec0152755064600a819096af0054ae14b4d802a59125a3c0151e7d2cde00a911e96370054a1a4b19802a508a3bbc0150eed00a600a8028962f16549e04149829252a257fc04700e61594297941710de144257cc04f29ed098e03d826308424eba4e2c661042a2712576c0470a1d2b86412810295b70e540504ad195a23e546dc4ad18fe21fb47214ac78f7e57d255dc147295123260a388c895670534a494aad829e5b32553c16926ee11b499d4aa18c5e1b2c33445d38ba62b6ca014a8d88f611c41f347bb8f7629c600487d681b702ac79c40cf802a033c06d4a57802a035caa347fda2aa408c0f8910a8f4b00543cd96e88847005421180ba8ee70044a354769a3f619149114759a64a1d6481682b323951d6616682b5203d13b6225956489d71a0490144e984da1e3401f8758804f085c4534015802a295a011c9b3134500562758a571fa2008c2748a8d1fa213b49b98749046e00543b487730dd2009c5ca8f551c2629c21b2c2d9072a0d92276ca5709da4a74b0980230e821e92276c7fd004613b45e98fd10dd21b4c36f86ad16d629c45cc8b950c5a) (q (ReplayFast.packedGroup 6 0x4632090c4bb024120061b689408eab1ccc44446dd8dba5f2a178ca6d161a1fac57e41a7961222ec586412184ee09d44008a33014e1d541788499093a585c09088992821048613b82752822006c00980a3034e09d444e857b145e39cc090866f23522b5a178c755100209e413d848104ea3d1c1788f4c8eab029c13c801b004a09ec5398455268e12645308af5090208e455e81e30ea9069e0098025043a069a539cb0d016222ec5844a6d8fe21fb45d84a33900228cc0534a59887e2a8a519c8ab04ee09d41e188990fc528be88482f122090f0e5cd83c324fe0ab48304a2da0a20ab493848018ee21d8c4008a2d0ff6477a516c7710ec609dc15487fb2399200613a87710ec61fec8dc43138ec61dd4433831287870afc154904e86270c4c13b827525f209d413b87e3113a0f0c8de864323690f0e13b83c3239e0ab481843c384ee09d432187e3113a4724156902a862709dc13a9107220a0ab47fc40b186265944189866501622c943b1877504ea57ac43383c314c6298481e8a768787009400981a70ec61dd44338a6d0ec6004c00d85310116028c2898b2a862702c42038b250ec6004c00d80250eea28cc24e81a706261b7c3748867013e29b42898b2b0786021c51743c3802600840758025034e298c5168a59214a0f0c53b4313804a2c940098407146612740d380b10ee21d8c3ba93ab2bd61d1c392943b100229cc5318a5914ee05fc1894a73a1fa2cc45548179062528ce203827914661c0c525c27b149528ce3a38b250026009436f8a73035a58ca058ca332c5202c2519c407093628cc5398ed115231dc43b1827904ea5dac3fc832494e700945928013034e101c3b5876304f2006c3ba827b0dbe1b4c374886714da14bc289809f16565c3c525c4bb090128ce203849b0ee21d8c13c82750732503c18e80e10ff11da644e87e2880f2c9461d8407147a593c5338b270ec6004c012877510ce06b48818b72880f2c943b88763002600943ba8275080e1c9c3b495eb10ce06b499d84a314664b244008313149629cc3f88a6102fa2c02539ca7302fa2e8a525d1b90796488a189d1172232215418987f1160128ce0098025164a57ac0d687630eea219c3b484070e4e30ec5168a4b146605f412a8abe946f1c9cb264769880e1c9c61d8b25146e58a4b268af30ee21d8c00980250eea219c0d68b3125922cbc28a88010fe21da488b4407964a1d8c00980250eea069caf5886720722b4c5488b3102f63f9c2034ad395a605f456bc17915512b4e00d8025223221546be8fe703c62d4c9948ad6945f28dc5178a4b02f24e6a519c7270026009459296390dbe06b499d84a30da622f45198ad32ca228da569ca530e4e4cec23692c91d862b5c5698add0fe23b32519d65114652cae13a90251ff251848188645166129b60098025035a1d8c3ba886714da2cac5c8910382fa4e6a058c7272be608dc5928013004a1dd4af58749035a285c31d933b094602c438550fda3524c9a81ccb25235e29da61dc76b0ec630ec88f87d69fcf006c01295509877048c5928013003602747f34b258026006c3768b2502461d2c61d861b014130ee61d8fe784ee09d43f14c3b8dda1d2c3b587630c361f5a5b6c76b0ec609dc009801b04ea02843eb87e296cf1bb476847e398761f8c8e582ad236d2c9659286ed0ed61d8c3ba8b67147a116cb2f8b6d29824eac4544b6d964a2d9c51e845b0dda1dac3b1827704ea08bc6de8fe72f961f5a5b3c6ed20722c9487e845b170a1bb43b587630fae2d9c3e7861f16ce2e143b1801316d943f63b5876304ee09d487e809b0fae16840a9965e96db3b445068b6d0a222dcc2fd84f1261143f6376822f28ce3f9e00980250e461c9c0d74b258dda22f45928d7d16862d8caf583a9086a4e2c5df4bc9917a294a592c8bd2c722ada588ca5301f22c82561c3a927152afe42a8abf04ee449c0f7801b004a35f40f18ac3220606f42018add10f6453255fc8550e3207bc00d8025095a3fdc45e8bc91afa1b4c43d88b103c61d0c2ef86a895331c8c36f8742880f46bc0128013034e101c54c88bd156d101e13b801b004a3f9c5938abf09125c34256891d11fe4d244bd8d7d164a078c0dc840721fa0964266832f274e2c427f3c8550ec61dd431e8867003600946be81e3220644ec0dc8fe7159144ee5a4844308ba44ea8d7ca6314b2299c42a8fe71afa29928d4c17b02fa2a4286ac73503764352810d021235245142a5913ca35314e429f913ea0433ff47fd85331ffd3ae60439594954706e433ec29522e919963749038880f101c21c843514cd101e531843d164d0e0e009802504f609d41f483e710c606a2090c7ed168503be0918121070603bc1f9845115ee0e2c33e40ef84ee004c00d8275004246a407580ef0e5a40847ec840715463ae4ac4924f0cca594a810c013004203ac0778277003609d4b6c902121ee2bdc8d7844115e53ae611b8eb8a04312d4b2d4383a0420484091801300420e0c8d480eb046e35dc75c83a49aef35dc55151a984ee09d485890b3055642da810c12308a20fcc1c1867d874a19f2739c7ed15092a3e7a382f51ec90c4e59788551745048605b81230ec609dc009801b0eea09d409096d9151e0274b3f819710ce39cc189902101862cbc5d1903d84fe4e42810c23715e6110457b8eb9896a12749bf4e739aee) (ReplayFast.packedGroup 6 0x486c0ff82bf17c646fc11380532b0d15de28b8f6b0a6215ec2bb9033243600bc15981ff23a2023447094130a3e19ec03d949d2b4247c415e91be918b06142fb92388f632314aaa815b2aaa01c43df82772bea028c2298df90451197e0c287931ed6197c2bb87b1162e40cc4619576962f061432f87b1162e55f42bb87930fad46f6ab99226962f3dac3de889d23e20adc16191d12b7646fa4c7d225115648a23d8c89d23e21ec48198f290f7e257615b91d08f6315dc3c994190dce3b9232fc18521da1e4c88d8f6b2436197c81988c3008e15ec4ea9209244e138403287b1120e568c37a8153218247440508035015609bc03791650cf6058c93349079ed6230c3c9857b2aed197e90d8185223600bc0ff865f21da1e4c48395a30ae6275478c90c1244e48242a19578920f43b40419213025a15543c18f1924111e0e02c808d11c2504ca17957323a25254913465fa236486c0ff802f030a43b402c80830cbe459403e807b241247442a18783025a52623c1c7932b4615cc4ea90c12af2489a32fd11b243607fc0178185010606cc113921b069a46fc2678563855a4742267d0ed00b2020c3df807f1e52482433d812d0a86537a1a6c00d0106486c87685bb218204941a680810d5219ec3df8be91e52055a1a6c5bb1f121ef42b1959f1e5256ac58b93d4830b446c267800d00ea01b403c807722ca40cc90491d103e2058c0179327237e0acc8f095592f12061490d91bd0a860d344c7841c830b0034bc483bb2ab20b947c492250aee523cad593c1231a48a431e859f244e1e0c40e8185297e257448344cfa4da46fc02984cf243615dcad5865f24524ca48f08f6b2b42474444e9391856247c29bad09923e14ca67c4893d91564892267cf6b24da46fc9bc92092b424744029911b265240cc01781ff0a864dd48f095592f1224f41a6c05d1ed60adc04691f102460d34267537980a6158c9ab959f10de56aa9bad26d237e4ca48198f6b2b424d6e15991d0a6531ab4029857b01460d0cad5845910c6228a936d32723a24ca4a5e91e126b60afc9369032a6b752f48f0857b057e40ca9a3c9cf244d4ca608a97b4a5434a848f8532785524784993924f80da051c9275327855a40ca930c04724c14ace2a792a1913a486a932c897245149860398565014138a616790328ef3508491387a723e20b148df8f17244a206c3bc85790ada15fc8ff9209242600060008f308ef30b148df8f17244a14c4a109227101215d43bc8f01119e484c86082e513d216ac4f98e289013486c3e6853123fe202490485850f56054c8ed91d12842489c93091f1058a46fc78b9225119e27a44f39399282626044e6911b210a4592930d421244e1eac9308043223626044c19413139a52dc8b290ed06923eda930d261273a07bc10e9165280a190488d522380e20114ac251db8f560abc15c91bf23e2011478b84db273a489491491650c7e2734a02899103ea4e6488d8de707ba43041869388901314c42b49213101247443d682af057246fc8f88f1709b648942799228901301cc3bf94211f5a489c19488250f4e040c3e890c113d2279c4f1939913f62604404911b0fb6087491291f1012e472616291bea37b01d403c867a8c6318c43c551b980125dfa2dfc5110a2616fc2dc91b58ca21c2a8d7c011001a07a2410c821291239828d4c0452a3d46363dc93e2a13f136c84f47a584762d34ba643b5897a11bc1d983b5169a1e928b7c8051fcd43f624290fc853b113414e514d9dae58925c8c36b17210c1618280b09d2f1abc74b45018e5a1402585c499161513ee01e84faa277150c9504e298ef638a2893c54924c9413e1b9904e9e831ccc7a046dd8e461b72842c04321094466365954a889312d42244aa18e462a82883c5832a4906062268180a09314f4824403b879600ea699cf831a650d0e3ca8342a20712bc9ad431b895e0c6a855d6fb2155118e231955e88bf12bca2843f588be0fd20bbc03d02ed43f62549374853b12f414e4db19f3636c2825c30f209520de41b97109f7f12147df4ba189822e82852c4972d353db624a8f6ca09f1254a5050459e1245ba5ddc78f177540f622c97c4a07312c4ac54b8984f62e227f3c5950c3217c27c7c4bb06cd3d361b88af49e7321a44c5429784f609dc14b4e73944625645a94b1d87062c72564c46d1d85292e36a9614948b09e45254a2b947a299c58a801b004a13045158b4903c65ea45228ac894eb128c53a4ba3970a22ec5be80b10c3e1d2cb14830497371bac3a54313802600941894b9184ee09d43b082a9057e41125b6c4ad2f563de2189c1af06252d4e21a83a92f752cbe9bd91d096570dec57a4b258e0a17943514b11956e5ae45864b0996222ba2580c5271e712bf6328869295eb1d5407c937895e7085c11186a695bb114ca594ad38fc6227497c433182f24f7214bc33108a610a2138c295052e09c2203c7030e8d0e0e2648407060a1d2c30f861b16d90c163768ad3060a0e0a569c013004a09d437686df03522b4a1c1c3830026009413d82750dbe226c7c74ad787de226c1f34ad3912a22341f64abf8dda4baa55ec62d0c952aa607a92eb27692a8e0ce83e694ef044c9b54a738e664fca530c36f099928ae11c8a2a946706e44de4a2f912a3af2515c4c726fd0ff65178a2b07fa45f2515c403145649c2517d2b31456))) (q (ReplayFast.packedGroup 6 0x4824aad978716ae234201ac5170a6a1aa471b827f1bb100c67b5803500a200c481982032412014c9108793293615ec90d957f245201ac8e887bf2aba1bd4928807127be57d48df921323e2028c49984ed11060f1c29d867b1c6d01ae01a80532442526c90d8031206615ec1019209052601ac3db893322ca19ec09391e1249e43bc4838a891dca087429291f113320fec49f4127806a014c91082a9237e566c9c84053806240cc02985750406098c09391bf05824784137861323a109be093937a84c7049c8df80312066014c16091e1006a014403682af028e474404e821d0ef1049e01a81272b6e48a2093c0530a62080c90487ab006240cc2bc921b024e45944e6899713de15d49098f450cee20fc912827323c1049e3d080312066014c298820324121eac01a80511ed605940378211279202a409391d1013a0a3414783e302462c6c1ec84810842098c7d390ed06525bba093c0350572049c8f84203806240cc7b588c30aca014c9104031806a09bc9108031237e566c8f88f6b00a2080c8b2958712b9080e01a826f2442526c90d8031237e566c8f8820301063dac0d9822d056e474457c8077069a0afe16491e0806300d4028826f244200c490488710ac500c6018803504de4884a4d921b0106150c15f82ad058647848e891f1297a1efca4e90ed1e52459409681f9099e1e0a137c30b006a09bc02984ff0ae2486c15d91d1066648243d585310f42148c7cf95b300f647c431e901b22c913fe13782bb23a20ccc02987cd010600d42c682c70cc256cc8df426f80a600d427f82c7237e3e7c13745238a460b348f04523806a01447b582cf058e47c4ac291be86673dacb64830b858e46fa097c2cd28f24782029c03500a647c409391bf058e0abc819925123a1049e3d08f9e80a700d402882cf058a0ae481991bf23a246a43d095ab033a0a3a01ac0352442049c8f0812f00a647c419982cf058a0ae481991bf23a2011ca3e91a90f4256ac146828f00e20c2c56d960d1f4d0cce02991f1025e00d491085791c5106163d583332411014e097812723c200d4910911b1ed606148e88523206615cc01791bf00a61e84ac196c92b0a3df4146920900ee01ec86083010a8a43b48b28d31024a07c48de4573830a47440978523206600d416392208a47011c2bc82232a3d061601a922126f6014c09391e11f121e84146812f006a488415d90330af25064a49860f278104be01a92211ed604bc81981852412148c8df96c905764742291c035244204bc28ec2c720650cce3d687a723a2489c03f9478830b04bc819803524420614137c2cf23e1061601a92210f56446c90d812f2066156409391e11ed60b1c8df80532b2648a43219465057645948e8807b2b0904be90d812f237e0614904803524421eac1378781024e478416291f10666265c4f787d1055e4744a109227104a233c909852324490cce01a92210f56011c09391e1139a4594aa0939d0aea051c14fd213209243b20c2c12f237e00d4910812723c2011c2b28185053e0b148f8429f80e602840a380a3055e4744a108efb036a2bca137c047024e478401a92210a6215042a99209242606160399298825f486c09391e1006a488409785410aa648248379212825f486c09391e1025e4824837856504dd04be09391e11e2e48943d08f7d218204bc023828f07760a34172803524421dec88d87ab030a484c418829f23e2136c91486430eae3d1214fc8310f561dec3e889e913ce27cca0994bf2092489c87689cf05724742137c12723c23c5c3d08f7d2b56553c9e04185806a48843d587a1024e47847be90c1008e446c2ba81530292334c05090ed23a201bc137938d22c904be2cf85ab278215d49094127806a488419991bf024e15cc90487ab025e19d40c2921b0a8215dc2ba9213107e0a7c28e4577806a15dc0c2c12f030a43b4093806d066646fc3d080530af2506436780a2825f00d49108333237e014c093818521da01b409785790caf0b2c9ba412f8ae6049c19991bf00a6061487680350cae15d49099221107e482490d85410f5604bc8b28f27053f265c4f78f452452136c14f412fa44204bc9ce829e825f04bc14fc2cb23e104be04d829f025d195e01a8577824e0ccc8df87a100a656ac9e08577213e4f4c1474577866646fcad5863d0ae6482401a9221243615040c290ed024e01b43d080530cae48a43be88a52a820a3c0519165077607bc3a94573824e0ccc8df87a1006a48847b58aff0f9604ba093c12720650cce01a82c12441061601a9221030a0bce16091be830b1e8402980f706d600d49108f6b024e40cc0c280711e0653d490487c500ca489c17985312a1a2a0c4c990c113fa025c199922485e74f0466992472cb9061601a9221025f0ad48e84127806a0b3491040359ed6197c8f080352412230c819935b1ed6230c819807f26f20bca01ac65f23c20614876911b025e484cad18573218200d40938eff278240cc179c2bf237d049ead190c10156049c2b987930b3e170491282f311d627ec4ea8333244d04be0c290ed00ca197c8f08793223617dc09788c50aee238402385130f62474415491bf06863bb4431898e8f633bfc02387b091c3446c32f91e1030a43b4032812f0aee40cc29f82b323a2238444e8b17859247c2470c1850cbe17dc0ae903323c243b4097911b1ed6) (q (ReplayFast.packedGroup 6 0x47840a994c124a61e4402192292492446c1e58280807f14c40029033007e46fc0228059241201cc3de97690145016600391d1113a47c40029033007e46fca3b916507f6019cae682e5008a1e54298803123fe14cc3db921313aa05249138a89053224ec4f982b123c216ec78b90c1244a16b43c2881d297d00fe44e803ba3e2001c15591d0800b00c48ff803f23e24acc01d800523c100ee003935a800b001c8e8803f23e20014acd82ad237d001600391d100b200c48ff8005244a1e1488d95bf1306504c02e82ad237e16ec860803303fe2634474808d024a43b4099803b2425001602c86ad007e47c400391d100ba00c48ff8033055a0acc8df91e12b36025c118830f223643041dd83df0c8207fc914866f1cc226244c6890911d2001404680bf0246324c22a83a480b34a8401fc00712b900ee2f08035a85e4822003c007206600fc8df8065007e46fc01d8007206600d488d949d0202227444c91651312486c91481631212239201fc03f000e40cc7b5805923c204c409590c121da012c03b94f680b300fc0039033297a16ec8768125218100fe01f803b000e40cc01891ff006a446c01e87bf00b652f48768059018e238c4739399277204048f882c3237e4f8c298857d0ace486c90486410cf255cc8b2960b244d031e01891ff011a14c42a793e3243646fc44e8065858647c202dc03b000e40cc01891ff006a446c01e91e100ca43b402c805b131a23a404682c90a9e4a8202dc05b23c1019601f803b000e40cc01891ff006a446c01e85e1241214e402f808d11c64e6402dc0072066040458b403f800e40cc909805b007e47c403282be80d71bbc1174065806a446c01891ff000e40cc909854b00b600fc8f882c3237e00ec01e94bd0b7643b48608059015616a404688e3273223b427b80c70ea205da02dd213206604dc09694bd23c100fe0039033293a459402d803123fe152c01d8035223600f404688e327323984093403b800e40cc01a911b03fa07c48f8949d22c9001e01891ff006a446c01e87bf1ed6557403895f5237e4f5c194803f2182001c87680ab0076484c2d4812900ca4784a10922700d6032417a9225139214c42b780db241101ae2d4878d11e223bc4fb8987103e3c9491285311391019687690c1242600c48ff85a906d60bbcb73815b11de0af44c391f11e4a51a42a3921a807700c48ff803d0b022bc491285ad05ea01948f096e7007623c490489f70bbe274c91340658b0200c48ff8ee52982114c3c891f124520f14322828080770bd401891ff0b5a00f457d96e70a6a23c490d8937112e00ec9144007807e430401891ff1ed655748df878d00e24f5c3df95f5006a446ca5e89cf23c2489c00392130b0217845789209244a16b41df89d30a6a27dc90d93bf112e13ec914400785de00c48ff8135105a001c904955b0ade53b4bc3811500ca486c11182bd23e101962a38c4a807f00c48ff8f6b2aba46fc3c6807127ae1efcafa84bd07e600d488d804100a600fca5e89cf06a605045b592532aaa027490485310b06072490d916500d20192029c58129c100fe876804100e21efcafa8035242600fc02992092ab615bc0518453138d014e8b28061006247fc7b5955d237e1e343df95f507e601c401a911b0a2e14cc032921b0b06426402980a280cb19ec51040539ed655748df8035223647c4114805324c900fe020803123fe3dacaae91bf0f1a1efcafa8071006a446ca4e91f12b92482429980650432486c01f841280cb278c0354053806247fc2998e61007f260c15e941323c252dca109226806b1efc13b80350cea00fc819910700e257d4021955b24364f5c25e867b042242147878b37269d00fe01f9213006247fc7b580830066152c032916500b6014c8df959b15f256dc8f88077245207dc0968789011a238c9cc84f70b4e16a491280972181014e01f92130586014c8f840658f7e019201fc0350f7e00fc81982030afa159c0fd921a84071efc101921b112e48a4578893c840700fc81980350cea3bec3df81fb8cf60196a4e806521d500fe01a8675220e1604aad921b126619ea01ac035007e07ec819858124a107ee01891ff293a459408089892772227444c921b2452153c0fc863f0d89040601891ff113a226490d8f15245100fe01891ff006a566c8df803f293a45940809033220e494490d85310ade4824034851f13224e64a428127913248a2080c0352b3646fc9098053806247fc2a5803f293a459444e889924361cf491481f9266900d60298035206647c43df82c301534f8c8df4053806a40cc8f880a92412014c7d640a98a6200c48ff8035206600cc8f887bf0a2e017c05497b527ae43ac15090ed22ca5aec0fb8101025a537a080c57d045a1aa46518c8101f218745f440a9806a40cc032d1f100a73dac16182c9237e478402795592f120d1c1ec9366806b09dc038804327ae0ca401a893302ca4214298856f0052048c0839209015243b403294cd0a3d00d603893d706521efcafa84bd1ed655748df91072436010c8f8827722ca559421581fb076600a405480350a6216042b79213241201a402990ed297a01ae15e91e080a700c48ff851f1322264c4ca939911ee4ee478e81010c021b1a01ac04304ee01c43df95f5076600a423d93d7097a3dacaae91bf220e486c01891ff2aaa028c08383b5006a) (ReplayFast.packedGroup 6 0xc48ff8f6b062e0a9491387a7000248242b4856d007a484a000c00524421e9c019803123fe0004909857f0fe6486c0f782170c7e50148b24001800a48843d38031000247fa00bc033006247fc00292210efe005c8e882bb055e0ae481991bf23e2202402284db044615b42bf89dd2452482490990ed1062169c8248f3d132243049cc830d28be13ec1ee911a802f00cc01891ff000a48843bf8035002e00fc8df82c72066202403894210446278c2bf92272182484c40d8102802f00cc01a803123fe0014910877f1ed6005ca3c92270f4e206cac2804b2182495c6f34035800a48848f887791c51005e0029221006247fc7b58017001a01dc038807f21da40cc90482cf23e2560c01a830d0602430469880591bcd00d6ac18289051a0f543ad875d27760a841718a06806700c48ff800524421dfc7b58035206600cc16682cf05760b1c8f091f123a246fc01f80532426003c912805d0fa227a49cc81c31bce167c860804b061a0544bae958480bb3dac0029221059a478416791f10576474416391bf001e20bc912400f8f360c3c7c4828b001e00341ed83d52a264eec3b282e3140e4f2a029c00524420b1c8df82bb23a20b348f08053104a20c49139225025e00347c4405380ba48240029221059a478401f803123fe00cc3bf81031e6243044f4805327324494912405d800a488416791f1059a478401f82c7237e0aec8e8803123fe1dfc7b5807f1e7604bc18b922715c24302029c00524420b1c04b91be807f00140c29220806b00fc904803523a20014910803123fe01748df82c1058a47848f894212a52489c86080612436088ca9a8ee500a5018601a91d1000a488402e91bf058a47c4928911b05824784a109227007e48243d5803123fe26044c19413139a52dc8b288c921d9017601f9209006a47440388005244200c4022805d23c20b2c32b91f12436136caa092510cf619bc92486a91d3901766698045000a488401891ff284254a44f28153244e4304029d0ed2426209479e403f806a47440388005244200fc8f0805300b70b0432b8045237d014e01f91e12436014c01a91d11df619d40388277006247fc00292210efe3dac5098fad07e612f405180a103ae5e1c276811522ca1a9c87680610c6e2884014911b16ae0462029c00524420114179403f806a474477d86750f9601c413b803123fe0014910877f2a520a8c5098fad21da0fcc08c8039243600ec88d803f008a46fc16291f113c245940308a20807f01c413b951f0052075c1d996948077010c499802902d21a9a01cd5291f5a04641a3832914261f2c15190ed1df601c413b80052442549434b911b22ca058c030803923e238941d98029008a472201cd529218202ac01891ff0072137c7b59223292646fc091826d245d00d60029221006247fc3d68035237e011415c82b523e2478426d8f172452489401d920900e641bc0519213044600f6279921a807700c48ff8035237e001491082b523c23c5c912803b2182379c4c19413008a0ae48f8954122ca1eb44e6921b292654d40a9829e807700d48df800524420ae48f882b523c200c48ff803b1566053490491db243500ee00292211c96053415a91e0806b00141579220800f08649744005806247fc00391d1000a40cc01f803d237e0aa48f08035223600ec10e805329aa02947728073029a484c90490c1285e52247924053800e474401e91bf055247840029033006a446c01d821d007e00c48ff85810ade484c904942f132244849cc92251e3a3c942cf90c1029a448a01dc03d007646fa01ac00723a200f48df8035055647c201ac00723a200f48df803f000a40cc01891ff113a486c77189832826014c2b7803480a700fc01e91bf006247fc44e921b0c8205c444c92290cde0f2c71a84571cf622f4750403d80a6486c44e803c80b327ac913403d800a40cc029921b28ee459402c911b02c600c48ff803d007e47c40f9923324c90166002903300a6486ca3b91650b06573401f800723a2566c10f91f1085a02941fd8cbb088e0ac4728839923c1014e002903300b24824ae68275007e001c8e8803123fe1ab4029911b2b3656dc02e92290cea1aa43c4863f083a01bc0b2908513222d349cc80ac80a700c48ff864100b61ee4913800723a20014819805924121edc022803f28ca4594037808d00ca16040a48053014243b454490c10246036a046c00520660164904803f000e474401891ff09b6023202dc00520660164904803f000e474401891ff00b6566c26d808d2235016e9f1805b0d5a001481980592412573413a803f000e474401891ff23e2024c33a86a9083a26444ca9399277202a488d95b702ca42149148b4d0f1218fc056c4f9218102a63208dd481270014819858100ba019488d408d9f9e48a2032d1f10402484c00391d100ca0ac48f04065806247fc320803d000a40cc01f85bb1e2e03cc39e80ac80bb47c400391d1000a40cc02c92090f6e57341a1849f007e00c48ff95b7245218fc80d9165108a3c3caa68f7e80b7001481986ad00b248241a183bb007e001c8e8803123fe01bc04991650cf61aa4a178991120a53a488d959b24b647c202cc7950f7a2b3201fc03123fe14c401f921b0a6a48243de80a9000a40cc01891ff007e486c29a92090a8e484c46990c10a621ef457892250b5a001c8e882a905ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6c01084c517a500d6012803304f209d401a838b07020dd45778a3514ea22fc58e4035804a2c541bc8b84804b009401a84590162025a01ac0331aed009601e803f0066004c00d806700ba00d40518025012d017602e80611691019e01f80330ed61d8c13b801b04ea025c01294d50fae40da012c013004a1ba4be586dd0e4e06a2030c43f14cd00fe04b803f00360094058806108b2113480381e280c302c4019827704f609d42d083e707da11b499c403f84ea09dc0199411006609dc13a803f113a225c44883ed085a0ff405880db169100fe019827704ea00fc896923b24ee460c15682ab20b24aa406388990a6215ec2b792d325724b1c410889325a900fe0199109006609d40309167007e019c44c924080cf07d40b1889304ea00cc13b922b00ce06dc92187b5108e243a01fc2750066459c0fa9237007e0fb492083c9015901860198061019200fc0fa820122f9032613a83ed01920f2c056c0b1015900fe0198277111610b41fe8a65169200fc06dc8bf16bd0326019827724fe0aac9584061806609dc13a80610192036c44c83c281b7214c1e5827b04ea036c0758a63117e0fbc250838314fd03ae22c803f0159036e5338459164d03260fa81ff2019018613d8275018e15ec03088530796190c3378b3116e60fbc25088bf070622f45e74061818e15ec29880331132462c960806103ea1b22063c76b0ec61f5a056cb27117e2cea01ec4c1007902a693480a9253e0ab484d40a9858e0abc826405389422aba01fc0b126c20e0a01ed3f510fa56b414b4039890a2db2019c03f0ee21d8c01987f90ff618641cc80c6806702a401f836b012e0e5c1cc93f1007a069c4028033015a120c24c8037117635f45908ab716862d8c1698233128100ce0548097007e00e43b5801b0c32014ca90814d0286516c01984fd1f1e14ba019c763002600943ba85130fb218ec01985c880a702a404b84bb00721d8c009872900a6144c26880c9007e186401c81470aca516a064c27704ea4be2054c039007e1d8c009943b2c25024e07990b88073024c01f80390c321654581807f2ca65c842e880c70e0605345228499006e0c4c45d8bbe8073024c01f80a9018e0e5c1cc80ad0932134405881a7006e35f445d8b2116862d8c13f8038818f025c3a59651060902b601f8399015902a601f81530c3e187404b8399015202b61788f651489025e3b8876b0ec61dd404b40a98ed61d8c13b827509a21f5c6de4093807e1dc43b180930c321fe204bc0611db62df2049c03f17160e643b8876b0ec61dd404987f900c21c9476d8ba281271dc43b18f3e811b0314a038f22806709dc13a803280ff186406f958080e32c8c079925480c322fc45d8b8480bb10ec2238a6480b706e421e8f8480a71c0c9bf404b893e03fa01fc04b007e122c24b8495170a2adc586934300b500fe025803f06d601745e78053170a0e0c3938061267605c43938b8518764d847848a85177e01c46be8b6280e312a421e84cd12fa245475c8b9d00cb1ba4be54061870612840584053809601745e78053093202c2029c04b0ee21dac3b18775148a08e423c806107261844584805280c308dc3b88763002609d401087fb01d62c345478ede80bb012c45f8b85007a012c45f8b85007e09e413a8ab700ba01841c98b2100ca02dc19280698fce00ac5224065975e24749a4875515d208e425c937e80c3012c55b803f002600840758b0d017e3b7c522405d80962adc11988bf170a00fc3b8876304ee004c13a802109a2126424d8b430ff603ac0778b0d16222d8c05f891d075242fc85890b721660bb41fc896a80b7012c01f87710ec61fe45d8803d156e5dac0608edf217e2914536849b16190166349870a80970164025801304f2006c01088bd11760d3c058849f274e016c9b08a2b17a5016e058849f15220c147684059874a012e0258499117602c41a740539dfa4dfa025c03f1176059c0259620807f294c01f8bc9147a22ec526804b88ae02c201fca53007e22f451e403fae3a294c05888bb149900f611b849d148900e613b8275052a10dc916403584ee09d43b08b91145900ce7a38f49055a3afa018cf01009e19ba00bc62f0d9a14ac6eb400fac6a5a7445840058da21d12000c03123fe001491080010a6214dc2a485510a9a482490990332436003c8f0803920de2cba007c005244200c48ff80010aa240cc29b920900e6153490d853100b500060198005244200c40009225002e489c0079033007a209c41291e1242615fc404400f806a474400292211ed60b3416782c723c247c400791be807b0004912803523a200cc0029221006247fc038803d237e0b0416291e123e220242b6857f0446482490989e321823c9479e898321da504c1a4950d1f6e01a48b2403d8002489401a91d100e200cc00b9227000a48847b58f17012e1e6c022903523c2430414794f506320c2416587cb23e24824b7f8a0715063e9c1ac90ec806b001491082bb055e0ad481991bf1e2e478200bc0052442005c8f0803523a20aec15790331e2e46fa01ac01723c200149108f6b006a003ca10851d237d005e00292211ed60b3415a82c1059640cc8e891bf23e2011418c82a480030014910803123fe005c8f082cd056a0b041658833206647448df91f10002430457d83bf268e43b2000c4db245201c401980052442) (q (ReplayFast.packedGroup 6 0x9cc15982bf80462ad445d8ab885670acc0118ae5057b22ec57542b38e32137c27284e11d7a21a415988bb117e1a0c4dd89b10c9205f45c38b0b16890ace0118bd1056622f40318b7e8567008c1ae83bd149d0a060d9949084f30a54205402385020b2413c802315620acc4c584bb04e9008e140898b09760b2c0118275912a596a011c28104ea0af44c5886904f20afc88f84df09ca13842718a9f0e322c0c5528ab90fd616bc011899f134621544dc899d13662a4c344855d0c925a7c0f88a5a85970a0415e84e10e962c7c90142bd84f20afc88f86ad05661ac4b1c8a9e856709e41649639156109e614082bf0c7a0b2488f82bd172e12ec13c86ad05661d1cb4f96270e4a2cd424d8bab2bda2c1213cc2bd059a0afc38d84df09ca09e416542cd85020afc164817b02fe29f4b4f8b3485970af4164911f172e09d426f84e11336156c3e78bca857b0b2c1668735057e1c6c1198281057a262a166c281057e447c35886b314de5a7c6be8b2d12a62d3a165d11f05960b3456742cb857e1c6c13a828109be139427084e30d620b2c166898b10d22c0c56a8aeb0fd616bc011899f10aa26e456086892d3e06f452f42cd850245c488f93f1056a178c13a84e124010b2e15f8275050218f488f84df09c20b2c8b895ad27e20ad45818fc50bc62d445b28a390e924bf43f580c10b8e0d6c86b42cb9afa2b12151c6b10c9109d613a870d264909d6164911f04ea2e5c2fb874b0d5a0a044c5874910d21c9c3928a9f171a08cc0ee8735159e3f1415142758bee09d43a442bd90d2077213ac72505da09d439382bd0bee1d2c356828105ea262c43482cb03ba291c39a82cc85eb1c9417682750e4e0af42fb874b0d5a17ec2fe8281131612ec4348a551d862bac39a81dc85db0b245d585fb17950af61198aa50bfa0af2140c275050229a415f82c916f2447c5b486b109c20bb411a8acb056a1bb47e342ed857e09d41408a6905922de488f8b690d6213841768acb276a0ad41de8a3f170e182437680f50bc64c6a176c2bf0e320b2413a8b79223e2da43588735051607046be8b4a850309d41648b7905da2a6c15f911f16d21ac414042f38e321922176c2f3057e0b2413a8b79223e2da435884df09ca13841768acb292206cc38c8649135e26e4b97868885e71c9c15f827502e205f47b38b2885db0afc164827504e62de215fc27505da57ac15f41dd89ca13840ee42bf85e22aac9f8823305922ee4179965f0dda17dc3a3872517822e9415f873515b2178c8b842f394f20b2488f8b9305660bc4555872127e208cc5dc8d7d16aa06f4145873515b245c4acb8b0b056a2c0c50c85e3235e2ccc0d5850f02f24082178c49d131612ec535963885df1c9c50a823727e2176c32a42edabd62dd2171c71d05150b367e28ad485470a8c5cf42cb8bfa18245d942c98da60b2209ec4af037203e409e42bf89be1394271871d057d0b2613a8f8f170e3e3c13a911f16d21d1c38687270e4a2a6c5b785fb0592585451f42c989be138c49a42c18b2e00a215fc7eb12e50af6119823514622a6c7e28a8a85171394270828a856b4ed42f58fbc807f041401f92c8852716549e3862f047a08ec14981d50a5a5872149c05d004a142433540c7898e031a13ac8bd04ea2c0c5d94275852658e413a413daba204f213ac8bd223e2e7c55c827514aa0a4cb0a42b385661afc35c8bb8856729e43588a7c856322ac32341dd83ba56d2149c2b10d5a22f437686df052509d62fe827485631c9c36986ad117a2f2c6be86ed150e0a9457580f5098e09dc2ed90aa85270a4c55c42a98a1e143400696e485272a1c1498bc08047137c27284e30e2e1ac42d780230c8d0a9639a823127d65c9a151c5fb0c06290a14fc869292d0a7624484432a223caa14cc1bd1f7d0a5e097933a8527137c272828d8e3605ec92f970c851707744dd868485031c8426f84e502f609ee92f8eea84f326c432442778e4e1d2213ac4df09c6533c38f85b084e71cd411a84e509c61acc93789bb046109be43d939684c7026c0ab42518dd221ec9cb86ff2f9508c627284e103761a12107c085088a083a108c64d0de6193a101c419069622e20fdc085041a245c09f41df9e565b3c7fa41dd89c613944b741c38c2e516a03cc07926ad024eae58faa80e301c404941b78b823e6a0d4c237154e1c2a0d3c0c305a60dc446e8f6c8323508c71c4185894609420bbc2d906d1058e08883628293185ca8a4137826e0524637817f19a905260bc817d1a8104de68f8cad02f638d209ac7dd2ec504ce0a090f680771e5c3ef80288027004c01d413180261e92097c0131de904b60098f548257004c7e8412980262dda093c01314ad033e00980ce802b004c00a412180262f3208ec0131785046600988ca822f004c3e3410380260772080c013176903fe0098ba081e7004c5cc40ef80260a72075c0131021036e0098b948193004c4fa40c780262e3a058c013023902b60098116812f004c47a4069802621da033c013160d018600981de80bb004c5ae403f8026064201ec013169900d60098b468067004c59b402980261dda012c0130051008626284c10541006e30e9274802700cc0098121093601a4a074013812e006c01a80250ed61d8c3ba827b016213140098b85060a0e142038d1915ed006e01a809701620e0c009c01304f2) (ReplayFast.packedGroup 6 0x3e40dc8259125624bc47f89511eea2ebc9b2833f06820b5405c80bd02e609c21a5c2752b9e248c4d2891d12be4d24060898b10d235f425d872106960fec2038d691b5a09846af43fb873e49621a5c98b10d235f413a834b07f6101e20386f70816393481c8e7488171facb80440791124fcc6fb43fb9ad2360c6ba84af08720ea4b0d4359827a0cacaf5959722e212e413a93f1131635f406485e3235e0024401874b2872143c44a888d09ae126c3ff83590f46248c13e894700e23ab4706904f1bc101c60388b2287ab05e40bd8e4487a31c6442a97ae827b0cac13a8d55027a352c39283d107aa33f21e8d3f122e2178c3a4413d9afa34bc1e88cfd07f6180c1bf808502790f4658595eb1a46353c248843902fa0ea442a83d1270a5d121ead3a71a2e35f41ec8d2f07aa350a1fdd3a71a2d0fe61b882d31ed90f7e13a83c51a720cac74983df16063a121fac1b907e705ecbe843d98e4a0f621f1d33f175d0f7e39095cf0182180c3f5891d12464d2447e89a50b6a16cc6be86f709de395c9d393f31c02363c1bf80f51d7a04fc40680970106021c0048e7d07b71ba430d858e878b0f14177832a878f1b7c52443c5878a0cac9d38e9304ea363c3938e011afa395c1e38e8507aa39f41ecc6211f510f561bf80870c1204f21e3c37f0c0604f404380651cf904ee07c813b11f223ec9a489a12bee22221e2c32b07874a0413b43bf8e423caa195c32b06990ed62548df6870754fc1a0432b86560cea1b4c8bf1d250cae13a832b02cd0d4e1d48c0886570d4c9d4832a86b33dd4ae78de086a70cac98e83471176262c43495ad1c3639d458583331c9a24741d4843912be3022199ce4d05be3552195c27502ce0ccc9d3832b077d0cee45f8382865709d419d87330e2622fc70087552692275c1958497092234e471693431e123a148bd83b4865722fc70087552692275c1b487330e260d64195835326863a143008af50e7e02dc8bd872b03090cae3aa892b11fe1ccc16f890b2c5e090c7168e851d1605c44318f710656181c73e4359917e0ddc700433b84ea22fc6e78e0106b20b4c3aa80f9096624bc4a88341067620149ec82951cad0efe45f8d8e876b180439f438391763a4a1b4c8bf19990d661c38c0486a722fc69c433386660d360b3827486674e9c13a8343068e0d341a7873304ea22ec1a9934306663ab21a9c2750eaa24bc4a8892b096603e445d849d046e08d425d8ded092a0dc47a082d31d5a23341a09393074e201405b84811e9a16642fb8902869b0d1c1a6834f9176386a1a6c71311761d546aa892b11fe5ae47958ded1c9a0d2e24d8b80868f22ec6764343917636b2199c601065703e4259808506ee3b2a18cc29508090bbeaf08727046e4fc44c587492c72176c17796770e150c26495892d119a258c19542cd852a10ec1ba927084eb09d41668c4284eb0c6425d898b061209d45fd430986120c644c584bb1afa30e41948333093657fc14a962108ae223caf58c2d239e215462c43339afa30e4257832918220b4c1cf84970e4208cc25d8d7d1872585c5f49259185a0ea44928f2a8633317445d8c5e862f5b7c9f940c9916a21cc064431388b24fb20b5c16b061701ec0f4427584ea58e2184d3a7183d00c614495bd00610c161c9845728650b3645e8c5e8517049c87142818f2604aa094c79d0a19008e01188bb025109ce2db80c9237222d2094c2cd04e6008c5c38f8f17961cc4182886905162bac14081288517008c39884e509c20a2a182c27313162e1a166cd7d16c90a4e43f887500510776082934e83471b3c0d1402380460b340119318825304a4390823309ca138427185a283471ca41494129804604a40d18bbd060a2f140ee86b315022ad438782cc85971cb41654305804604a47c782cc8597188c11b85950fb214043858109021e18dc01241a3834604a40118ab50e560c14094802305950c1650a8b7e834704a40118ab5034600dc16642bf8c2a3e72094c129057d0bd643186e4851707047bc93eb0d19039606980e5004902be39685950c2a1f6428096eb00ea009409580af1db108c627e86231892173a094c1dd046204a414582f50d7a1adc7c78bb885eb29e47c786af14f90a2e094828b117e29a2145c6bd051504a638988bf11761cec5c3849d2c022a1c27284e30d6e04a47c78adf16b608d437e93f2846322fc387823085db2b2412742e3894658620eec1dd004609cc1718bc51f1e2dfa171c2e311762f2a171cf8f046109ce45e8023117e2f420edc63703b6063cac841dd857e077438782730e1e008c16642bd8392074c09342b5820a099a145c8bf16e9042e323941d1e1904160858105004909ce45f823191762e1a0eec1dd00462a0445d8a8683bb08c40ee81b30376524415e41dd84620a2c0ee8273263a0af2145c23104e60a2a152c3f508110a2e45f873109be1384565871305163d5c7a98f5d0ac20ad201fc03f2769077613981dd117e2a6a0eeca8b0e26138427287310d0a27044b495ad13162a5443481dd08ce3fd45858a9284e71cc411a8713051508c61398023156a2ef43958f09167a0bb45728235054a1cd40dd823116fe270450a891b02e20b8c1078a4e85c712740118aaf05c62eb2176c02302520b365bf82cb917a2f4201fc10b007d04a624e84b902510b2603996e5282d0ace039957084e7))) (q (ReplayFast.packedGroup 6 0x1bc039961c8cab149ca95464faf1a0c8a326d2a9259e0ae493b411ba366046c83482ad2509046e161811a8c8f21fc538463f9fb218fc15c96ae8c7f46dc15591ca8c7b011cb95462983ee3fe2100c2951f2907ae0f58ff92046080481546218eb646ea30ac75f0c271d9c3eb4187a7b6061a308d5db0641182e9d296872c6a4f2cb4e951a83431ccc0d087548b6f212497045b1ac7a500a013cf8f004d16be8e394c52051168e37f855b2c061a8a2ccc3230f360c72068c02501a202d22b1c7150d7618a22aed6612f5d0b5e1d481792f590a061d484372715039e2ac854d20e502be3608db8804f009c056c8bf1176311a013c0ad117e53fcb52836708f2158c057886f0e260a0401340af90f65a94a7f87d90a4e1b5c7a1807515ce511c07340ad815a1b34b52887b06ce303423a846d08ee1194095885f113e1e3c3ca83a3063d02b616b8fdd117e3a0c2ae93a729fe21ec1b38c0d08ea04ac2cc94af11e611647a180af01590b5ea7f88bf1d061574013cc0d101a0d9c43d93a727ea166447985270dae3d0cbdc826f09f218dc16b80272de1166645d8e8f1b26166435d87330341166670287551b25161669e8e8f1dd633422bece8f0d7a33422b6ce551ca613c472842818c16181c74041e38b0a011c2c640ad90f63f742be86d704de18dc43d8f430a4e3f742b680ad03c6506c03782808b2f127c9b745639fba21ec45888b508ee11d424f8a7b02561494142851d0ac64d122bfd46d27f515f61d6844d295e03ca2bbc50d0f3a36c22bac62f0d4601f4a404573a48a478a2b6c5270dae21ec9da84c72d4a3d0c97d96bd015915a6433889e804f1b6c01393fe8abf217c09545058a0a157c29b90408abf48142a890268a0b47cc8fc85452049039e35186ff2f7222c407385048a2b08ecb4245058b2a17b476c812a85af227c16b858a89ef10d456140e78bbe178c07380d589ee035401240ada1a23e5c05685e3101a04ac28284f90b09142e2af8bf917ce05e46154297ab5658f419242818746320a073c0e7102621ecbdc86a30256149428594ca830b1e4c28a40e38a4e5baca7382810b1902be43d84a30dae149c9cb97b90dfe18dc057818501c60a5c36b85272f7221eca6387372eca203409584f910c2227a2b1d48b098a0e8a1c8c37b0722329a218c9cf0861157630586011d11156e37f86a688630eb421845258fee1fd401444f789ee009222fd62308bd148e1f7888f07cd147ea578d188a3b11dc14283a306391406b5991272b324bf227fd59d0d4913e63e987d5005113de58d957489d31c0405a44db8c6a21420d6c1d509d1034606884da81c7128c37f8637030a4cec07181ac89e701ccb79409f813e5034036826689db14b435444e983960092272cb1b0901138e45d8d9289c35cb4b2944df803214ba0b5c16b06bd136e071802489a321cc0754467909a05b431d4461889a55921efd45922150bbe177836b0046585c1ef4407a372025a1efc2ef04ea0e2c13a82ef071e3a4a1a6c1c704d10bbe1a6846105dd0ed6023822e8707228c3dd88a885df0ed420382ef047e008c13a845b270203c41ef87ff217e0e0c2334407880e0d34230cb670045101e1da834d05de101c011965f047e09d425d93f12d3e589caf585e3093603c41ef87ff08c2428485f80f90706386a230cd9f1b4a35d4af68d5e883b597c2f193f085df0d340118b67076a0bbc25b802304ea116c9c0968d2d12343c07883df0ffe352c3f890d31afa1182177c34d00460ed413a93f105de5a7c68b8d230922107467e8235096603e4177969f1a464fc440284bb1afa589c697849b07523e1c687441d957e45c21dad3a7083a0d34011827509a222f43768d551da235f473a83b509163ab4ae788ff1f49134620e8e931a7238041a680230dda09d42688ed11d09134639080c10fd6180c0b983e328fe363a20ec34d2c12008a1a6c34d117e1072076c84701d90ed625583b4899f128c9fc44679d5a1fc46f6441da74e1072230cd2f086e348a20ec359080e1074011445fa9e2175220ec45b04ea12ec387816708164e7c20e4421852a0cfc22f880510d228ea20ec34311761ccc70d8ded1112104ea5296b8881722ec6aa440780460fee22d8a0287bf0f7c06180c11a1d0f7e6f080bf1a950f1645d816687071fac3f68de086b30cec74842a5854a0964434892f269222c44a88979100a0e0a152c4ad087a06e412c892f125a4d244a8896312f20a9205cc8f911f6592447f84611215008e05c8023117a33b216ac85714120b52011d3a70045016e0b780248047016c581832a8017008c005434b804613a21a0c02311a90b5601189ca81db008c436405b817209d4195805b117a122c7568e1b299e12ac1bd88ff12f613346be843d1ce9016e07688bd091636b470d84b301f20dec6be805b1a6503b66be80ed04e322f46aa40ed898e1c9c13b90ab0bba4ed205cd3a701720cac6668ced1606328c13a837f05de31cc3908cdf0fd6180c0b98c8122e203dc9f88d7d161603b44028cc119665d4464a40ed8936565c8b8827518e6337c0608ca3161657acb008cb319ca06ac6608b39235e05fc0769687052a42a20b9c0c1027502e61e280b907bd04f6a9881e4817b19443c540b181ce02c205cc32b16064e9c09e8359004609d49f88d7d100a0d2c7568ba91c1a367c733837f0966) (q (ReplayFast.packedGroup 6 0x4442188f23123a248447f89b91366276439f85f70bf217fc7408e5b019206f400484e70d163a3c28b8174860b22ec69e4111815e078c19d86b70e621c4408880ad0c021cfc4ec88ff1176573c69e4111917600bc0578ebd10d2078c19d86b72b5a34f472d81bd061638c40888e05060a1614747891d13723b02182d5ad1cb60cec35b81bd061638c475e88690e62131c3888863060a1cfc2fb85f91d02044c06486e304ce0024281858f108a19ba182c9d712be1c32057c02f263a22ec017871103c602bc3ff83050e621adc19986011f8a03c4379890117fa30548c8891d1242031486c89b309ce1b8c62d4333ab5a1adc39887110e7e27644ed88ff122a1bd47e287830de50c167e282ee815f00bc25c81e30e6e3cd419586b7015e18045fe8d7d019230f40de830b087e30c49ee84572db502be39b81e3005e3cd419586b70e623af443487110e7e275c4ec89db12be23fc48a95ad015e06f43c18bfd14a210fc6188279060a308a057cc3d2b9e34ca017c8bb066619b4271823503c60cec0dd86b70e621c445c185a90ffe374c24a87f11afa079c72d91a31ef212c4495892d015e245446c8e81274e1b8c7028e8f05a618b49b88e97119a49bc43583f70b2600ba2d4c3330cda138c0f1833b03761adc3988711094635f40f38e5b1ef212c449680af1b72258c7408601015a4e9c06e8e05096210fc14a8301001e3ecc8bc9175215a0e9c0b886e308ba16a456b95b322ed19b645d81e30cda0d0c37287ff0dca358c3f881e32cc6079c7c181bd22c11b9635b873109761c445128c070c021cfc4ed89150f0635f46c3466d9176127425d81e30cda1ffc37286b70376598c0f3898b0f4a135a37ec7f122c11b9624e84bb05de37b4af887f12c02386caff91cd052a39d2336c73309761c440f18737144a0cac0dd86e5274e35f44c587531f0619b4434843f125a258c13c46e583761adc6dc84b11afa3e0a360d3a71be50cce19984e31176078c199833b03761ccc35b87110dca17e47408d7d03ce19b48ae892b0dc61b02372cdb9096235f472d43338ea21ffc0f183330d6e1cc438886fd0dca247449088ff1366276439f85f90bfe366c6808d631afa1fc40f38d8709ce06f46d486e323451b9645d86e48dfb0ccc3ae92f50df906069ec92f322d6060237ecd7d0df91d7645d86b70e221cc439f8d7d0ec11d460f183330d6e1cc438897a525ea1d443ae88ff13b21cfc2ff8d011af21e5c6c3475d91761e323a8c6b70e2206ec3a886fd8e6217fc336892d12c624ac47f87110eba4e9c21f81bb0dfa262c43482788ebb34cc7958e268cdb4fcc3368ec88ea336e425984b1117637ec69983050eb90cce25d834306661d4445d87848ea324749a48d7d0a410cce1a182ef07325e9492c8521294a0cca290c73327e61e02199c8bb06650d060bc8c4c85ef1264b00420d892a1d420bac50329f9017e25d887d2c02114417b402f84120834017817500be0d0429046fb937e1bec34347b1837a06ec6bd47ab86da5cca3d3c4b31fed19f621f867c8f4b22548ae44e78466139a0fdc1bd087e07ea3d1c8552f6d1a0e30086830f051e5e0de830a8663079c8ae430b88720cc2019c4a301ba00ca088c4c704720b64a2b839502224da4133830b06bd01a611c804b089a01a486644319176374a1eac1bd03762ffa18cc3d51a4605f46a74033a9224ed48d7803304950c06257831882070c045464069893e3dfc16d84c1075a08e4a588285050601a40818f970862099a3c6cd011e5635e226ac49b073213523c2cd551e4637b218cc43f06311e0e0de877a8f0322ec73a4091821e02423bfc6051cf11df613f83850fda48fa3bdc085087e083200bc01702311de61c2827f247d0246048815c8eef1fc46b14775897a50aa3b8cbf3018634123b5c107021a00923b1c61d16011af639986bc8ec3275c4ec934911fe4fcc37a42fb84fe0bea3aec73314a21cfc6b08e268eaf06e4258857c883712bc14a841a8e3f08cc38f41e39f1e078a3a9c5ff0c02308a3a8cf23018a5ce23a2c4972fa22ebc0b880b707d6595c19146bd8d7a261239dc233124a5ada057c5f9015d1c7e16988008e1b10fc13c46fd9be60b7c68d46f7810200f237acd331e463722379cbfd1e463052372cd631e4634020f1c8bf03c5034658d80d084631ca4118428b80220a2a101c4c504051b4611b941485af123c16b426f8dae09ba2b2c02705dd0b262b282c8826701b409944fb8f1213ea364c4c722051b1e21a89c289f3124c94744e98e2a1cfa0f1c4e903c613e473c86051d1113e627481e30bf217fc74041e389d217dc29386d72f7221ec1378f43298e2c0431b96eb01c601d440684f903c60094084809c8afb05e4be8434186822662274c8bf0e2653fc0cf84e306ce129c606887b27ea1b140dc8db90d5a29ec406857d0c5e430c2ba81190d464ebc274889e8afb22ec2be46c59176436a360c8ff0b0913a678c866e83b705ec715419f91763342030c1db033e035c065810500c2099a0cfc1db033e0ad4030810509d1067e250819f049513a69a7847709d23bba014cfdd10c200a233bc02b0cee5d32344d3a50d121a9232fc65f0eb11aee56e96c68d1b4fd400744e5909e1392344d3a5218d1a0e48a95f88cf31e5c1f746778fce55aa335c05d045d197e5b0941082df11ec0b78b1a8caf) (ReplayFast.packedGroup 6 0x125c42a977d144e5d120b9c48902e50b6e16d88d087231b3caa540c59ba2031469d42fb8c36149ca1e8004854735f4281428187164d7a130c43b088232a2100c4ab0cf1069e42a864a82e712ac1ba936d1ef104fe062971b1e4504ee30f811302b502e6984932b0a9e4232046d17f0cfe4b0a044d081254641c2032cc6d199605fc65540238b1e1ef42c3401f803e338467787eb00ca059c5f584bb00461ffc64b808918ea127454b9601194a57fc9978cc2811309849d38ca4804712ec0b38beb0732496401b401f80ca007c6be8cbd05e231c497a95eb195e0a0466e401f80ca008c3ff808d19321fc405c8bed0186022485f95e1093a007c0248a41078e58e205ccc990fe2585433286df19b633a427891fb2ca20d6c64890be811b1fac04682f1011303c485f808901860304632408d811a4fc44c582f1100a02e41b5813f2a2e473409d8d7d02e6098414a8c6a82e70a54645413ba5ea04ea09fc4bb1ec6135c8f68483093204ec6be813f04c20b4c634894118d504fe6448437191504ee6438c6705f6326a05cc98b014e477c41e88932439023625b8397014e477c41e8739243902265ea80c517b1008e01180fb011231f425c91710936135c9f880b9131502265f28ce327e2587c6be8f8f100a328465e8cdf06fe03e409d402385e203ec0118bed093631dc0608089190a12e48b880f709b20dac1f185f70bfa1d2c3748cda811303ec0118bed18ee573c48e934917da262cb0f8ca71f1621ec676402381f60bc4011961f09364fc425d898b100a02245e384d72a2e0234631917101732254975408d86d6180c3f595cf0182248c47e88db027e210c04187cd05765be43f1408989762f545eb95ad25ea57ac26b8bdf17ba2f9c2198ac28047587c9f884bb100a023405c808906fe03e46be8f8f18d6008c09dc2011ef102e663395cf1afa3e3c48e8c9d29f6328a046c98b10d24fc4402825517b612cc6be8f8f011a2f7ca04892f125a0de414a895112c6283c19e408d9afa3e3c5ef8f7904e9022607c837f018202e465f406589ba02346648cd10fd635f41518be10c06019463c84c701ea3af4281880518da573c060892311fa269446d85b309de4e9c0648c9f00120dfc09f8843010615441ed8cc680cb2f8430187eb0e3a09549d38c9f06fe03e409d8173016e31b43938065198e02240d38ccd07223232044c60306fe03e46be8cb909621cd40448eca8723128c3938253046e35f460686d310f60d9c2f48743164a51b434e86d128925ee428e812a854702342c9808d19a233243f582a3191a1ffc1c88c9f04c25944636439184aa35f465c96a50c223332151c08d1afa32e412a96470c3e047c66681e70382187c0468d7d193e32e412fc5f30821047e369874a811b22f46718d7d011a32142818c77077a2fb4a678923128e047c64c83f9274e329a08fcd7d0a0631dc67183bd17da533c47f897b198a12a4245811f07224d7a046cce304be1ffc64c87f1193235f415196a50da6329c046963918ed0a8e12a8cc50c2233b212fcd7d198a12a4671871d09160fbc5f693a70722329c07c866d19da1cd47bc8039125632dc47f89b1093e533c63b872700ca336c2fe825f016e094c7c98171054633a2336ca7b1afa33142548c0d0bd21b4c43d880d036609643639349196e25e401484cd0866228a1f7c2551afa3314671871d091658a463b866d194e19f47bc8ced181a0d9c30f880d08da0fbcaa98cb709ee33a233ec4a9269225e433cc43b06ea1332336d62918ee35f466284c505b20e54b5296a3101e22d4676809710d23de47f4892b196e23fc24f82852f420912308c1e703824582151c62d09e20a8a1f7ca7b1afa554c60685e90da621ec1b38fdd005215fc23a812b113e1e541f746018c2211ec33c450381ea53fc39385028bd31b4c43d929d181916a643d8c0d03664a722c9c3bd18f10d06120802f09ce35f4336859325ea0d022c9c4e7263a164c3998f39062d164e45d8da28a07131c9da85e921550906017824109cf22fc45d8e88890310f41ba96c30e19090697a82408667581420d424189021cdc0f1824106561adc389802f2b5a0d043368439037a0cca240d2f50e6e078c120832b0d6e1c4c0178d7d01fe1804017873703c609042c9832a848316a458585a9292206cc25d934f1e6a03d405988051d7a57a411c8713005e078c1208481090656b433e86b70c02140a199c33309cd19f66a58de11c1a38fc38f8e668b5312ec01781e3061616a422b9259072e0604aff81e701fe19b445d867d1c2119b645d8e6a8b53078c017830b0d6e1c4c2d481bd0c03139c1a085b588720cca2d4c1e3005e0c2c2c9c6b70e2635f407f85039c4634b4222833289cf22ec6a643419176390a199c3411e550c2e45d8eac81ff06f40dd8d7e80d301a4690817d1a9101a60bc817b1c79012e22683ad047201a402582dd295e216c07f4175ab5e1dea088cc37017e3712017c8bf005d02be24384ab14c100be45d802f015e044419981e3067605d41858dd2866718041de80ac86171fc411f95ad1a6606f475e88690d6e1cc407a82390e221cfc4eb89d9137226849b886871d1e1be4315872b0b6a1c2c05b85e91ddd05d60f180af0676044411f802f2b5a34cc35b87310e2200cc34180ac822302bc017871103c60cec2638ebd2b5a1cc435b8869060a)))) (q (q (ReplayFast.packedGroup 6 0x234419b815688571cb478543118042174c1ce430386063e02165c72d05950c0e010844106060c44a4886f902963af4ad681b310d221e443988bd1bde39dc29283a9136a0b044b08eb312ae4d0c8528d5686230c0c220836b117a37bc1ca8d7d117a36bc2568485099a25ec4ab8e1d21b60ea43d28cef0d8e00e40d98eb5218621ec36d8eb3214a156c7858d5686070b943b042cf90aa3f7a160c5d127aa141c16042bb81ce1e120f6c011001a07b20a5c14b276902ce05990de8407051c9da4021877a0082062c2bb018a0ae4167904c818b4a7c15b909a804300dc062873900420e543ff8de30e3e47b2010c021040616ec062814d06061efc3a8430383de15bc97c4203818a1ce40f78021029a0c0c1ca87ff1bc6517c3f191ed04061172181c0c503de05341ce831106060c343f1842b28c6281c22e442b9ec23b9c75f40f3875259c2073c0f301ce02e2079c5470aa6155483b4021818a14c439c875300420e546f191ec80431d4c2d68531073a03cc9eb87bf21d6003415080212f1221f4215846f1edd03ce1ce87530b5a14c43d684c110fa2214aa6842908de0c943ca80f28f5b1d4c06287390a620dac3d287ad0fd647b23d6ce411b423a1c70785931cd11e9674a8e1d1b5e393c2c98e768f37485c81781ff222d16b63a980c50ec21ce41ca853123da42dc8f5879b1f5a1e948f3815328c64324a7891e30b5a187474c47a5906216ac757479ba3d65b548e1863f02a61eb4a7891e723c620c454e42bba5ee41b415d92888f1b444c87d81f91ff11e1683a908a8ef701442884765a12e4ccc15d929a8ec34e9c1ce475d912622c2298c5310ea7031438fc1ef0adf35f422e453182461ffc1ca830f018a18840f787390e3e2bc43c785310ff21f749ec8c0d0542107c0f39175232a42bc8b482ad201e051c2b790dd1f5e463a38fc7ff072a188438f87519afa0a8238fc71f0ffd1ce622284471c5d1c7e187863e8e3b0594a12470d81b23e6237cc14327691bd637a838d06ea387237ace0306f23a52372d5b300e11b668d794588da3045407583628d0f074c0e4803c85d706b435542e981365b82173d7570449041e08396c085230ba417582e7216e47b414891ac84af114c12b468383463a32165c2cb25fd142628485ce8cfb3be4b3585d48cf303dcae2466dacce514a2e9c1150cd90b2e06f82370b2a186416585d28cdb20647f346118d6626f22c9c1b90d8d05ce080809502e5147604d86d88837398c0e08ea2818b031475788bd1d0d0ad61ca82d92299041608282b5039a034219bc10f00490c561d68aa285fb187458941019d86130c23b81c7039a040401e88d084af075cb2a41738986044c0e381cd026b00f40aa40c582e63a543f5801f018a0ef4b238d911c0635f472c829506f2095c28e96471afa0bf4b438fad054204d477042fd9d2a591c70183791afa4d6472c4257803e05cc0628e950fd6591c1de8d911afa380c72c82950b26095cb238e031afa396414a8e95062a0c3c17e809501363e9c55d81531cfe166c2fd87cf0ff21e3c94a42fd9cb2116471783a9092210cc70183bd1b223a543f582fd1d22182c19b950718190bf614a84b3046a070417e9668866f1e3c3f142fd86f20a5425981c1080a25944b388db12623eec07b833702ae098c2fb8e7f0f9e210a12bce952c8e380c1bc8d7d1cb20a541de8d910fd60bf420d861104ae147628e927a8c23380c72c829501363e9c73f93c30aee49cc74642578c221fe43b287df101a0a849388dab20862bc4161861d0dde095c915815f1b8e04bc11746118eb61e6c3c7923c88375dcc8e942fd9d2a1fac01596471c0635f472c8295077a364417e841b0b27473428ece590c160a842f993cb1d221efc30e807b038239fc3e791a48837127c76b9647062a0c3c16d95370e5e106c3fc876d0eca1f7c40682a10e16147404a809b15763c7a28ed5371b7a2bc430e86ef2dd608b4aa4863a88371d6c189878f05420fbc0478dbc85fb5dcc8f68e592ee63a54b238e03052a0c3c17e87f90eca5cfa17ece031cb20a543ad878f05424a1c6de87cf013639fa16ec14302a254f2123c2dd0fc903169d38e951c0635f472c84af1ba20b4c1b984950e3a1fbc1de8d91046a147469d80c5140a0bf4ae089431292214c1d383a912964d04717824708b205c41f5846d116e201420d451d892a1c743f7851d1c5e1164b3f80b705fa570442983a71e5d147624a87ef075257044ba80b71452065cba288551d1905ce00f85930c22591c3f587e7115614746be8e771c3a12ac245843b052a0dd43368d5702e608040d88a7b1d6a25e40078c0d1296473c402833d005204642348e4f19d63aca336c4a31dae03741258e4f02e22d4c4ab897b0401184645e96470c21192e3738b3e8c2338741ba86111b5e4ed4a4893531d7a03d407b81b31cee21a4402843b1ee5184670e871d091635f473b82950c22355c0b982011d6a25ec007887b0db6303450f91cd101a22b43fc88530f1e227a308c48b135a128c76b80dd1d66393c125885502e239cc4564593a74e164c6f78e1d06de378c3ff839d23bd164e9d385928b97023c01245b381361bbcab145939bc61ffc1ce838d23bd14761de8dae81231874048450388b201ae04d806a89df1bbc2e543f9801e49aa1f7c18b03320092131c61d04c50f6e07596a2878f) (q (ReplayFast.packedGroup 6 0x5e622dfc7190f4512f639484bc857b3b5c15e450981b214220f1c67503c50d06087860485b707bc1a041e9877607a2013c3bb004d00be2cf802e819b033416d424183de0902184c4af0611004ea7780128ae315c42df45b188b608b2084c5950e52186425e81090b6109ce25d845b0dce09ca293c7711a590a9e153822e88830ea469943cf9ce209fc21b91ad2eb24e24aea96d4849b1cccbe7977c83a70e5ca53405f90fa4f6402f842903a651e2096c48d04fe04b2071c6db0a4e5ee4071412d886e0f3a03fcaaf08e24b240c4824d01be3b5430c88d1088204b403f46838c32042233ec3a92e823de2338c7eb1b9919ae1d484af0e750fee9d483fa8c9709fc3d5419d833a192a32fc11502a916ce22c85b2897b08ec31994f88827104c7c540ef832a128411b83ad097a03bc9de42bd88960af2014c4591fba1b6c43d8fdb102a203c07580292e9e22922cec0750b39172e42d85ca82230304088462987764e9c0f4437f8c0e0dfa2f8c4932e725dea274c62327ed0afe2ca82be86ff0dfc2744089a1020224951913b252d172e43080eb01e903bea5180ee8b8b225c1f6459183e618a22c2c15d0b8a05520b5c47b02d514261ca82d9093e5b42122c11d0495090e1bb8af483d34bd40f441098e5216540878109019e142401241e9804e0cac00e8243033e0bfc25988bf05fe3b244968915125623fc0dd86b70682091418288bb0b0a218c9b281711ee206040f48e5a848b26c417f82350e623c24074872d1fae1c4c0b88db9117617dc747862d24de19242c8963e8487009c195801d033e172c33a86b705fe12cc0dd8ec9125623fc45f82ff06820c143898497048609146dc8171016e17dc2f888630ce235f426081e71ef602f492545f1917616122e5c5cb033f22fc0cf45cb85fe12847848d7d117e06ec1a0867503ce172c1d08a0122a5172e0dd86b709663b244988235047e1cc497f81711f6622ec6998e8f1ba6125480f82d307ee11aa013c0272d3e0074195802703c622ec1a18ced08ae12ec0c095ff03ce296473a45b1898217c21b4c61906d113b646881ac89c73f940ca967f0196035c09381ad011e08921fac37128a50da61cc80e102be0b6c165c0950b950a9e097822c83c73e3c01340d385a60db4b32407f8e5a01fc06f85b0804f0cac00e88bb06d23f740f188bf05fe1ccc1b38479181a21bc25393f51fba396c74780271a7a0fd41538cd0804f0bfc43d802701a63342013c367181a4fd472d8805094e29cc49789510596009c6238a011ba603e4a2942ff917e138a0f1c1e308b203960728c0c854f1164072c2a70a45034e36d8fe509421cb417f819504a6034c07281ad09d90b2e25082ca81c71b6c137861d0e0a038a318c0e1064117fe2ff877e8c0b1864b48456f838236e2173c0e105d10af61d684a1032a59fc15e82e681c7026c0714185830a1632291c6db17e10cae19584f9a5ea0ada195c8bb1be5007645f801d06563f1413c432b803a0cac60b8df30e6e0f12195d2f506550dfe9ca96b88657007415bc8bf04f322ec70240c7996e00bc721401d877a0072025c49b2f85007602582e3003a012c45f83fb056d007602582e3003a012c39b80c71d7a159435b88690e6e35f41e28e27087e06f43c195af04f10ade39b82b6803b012c00e82e3917630c200ec04b0e6e0074063c3c5196d007602588bf06fe131c1b387370482073c19580c7003a0f146df401d8e2a1adc39884f9017e5ae43f38923124223fc47e89b313b2007439f85f7106a38ec17185951f3a39221bfc737263a309415bc3c51c61031e45d8d26803b031c00e41cf86fe0dc46df40c78c0a181c618404b898e3b0c0e780c70095073e02589a9009622fc50083a1039e201c29181cf08b24ed407b91c123a60c1414a82b718665c5c6e0452388b2131c9da856f1816218409580f480970ef402542a790c204aa0f4d4371d01012e97a84c729225bec1538027093e012c0f483af02ca3af406482850a450a9e26396fb07423af406482a70012197a2ebc6af0d6a39ea252c37109f10b8e0bd88ab2d5902ce25280b2820b0b8c78584cf03121c0408245ad9f420c020e6c45907cd071e0e881130986071c0e6861928b6033ca6182632ae115be797973b171113e616984f8818f131c06483130332031a196c8632e8d0c4611a81b906120964197832d2cd10c1e183938684b712b412d40b38472131c07a8ebd276a02cca4843038d9e19aa17cc3a9095e5ecc2eb429d8e420a72160c3a9095e5e6a02dc095043a016a0a5d45505f10356a2f867c804300dc181802101aa0c449a18d3b072a380c0708e2f1d7a52440a595ad10d221e443981b31cb25dcc13c8525075225841608957214a3a32298c60f0c621492260c5950e524f54a25940281ab008430c80d4840b0704ba48fba81ab0c0c1888021268634ec3908d91072a380c2598e2f01aa03dc10284dd077e5f3448e8e9126924fd4bb38258840b4d0c69d8e031b2238bc6be97731cb214c41d48e9127161a0a06ad3431a761c8470184b301c238bc0ab808301aa137439c81792f9a081474881b927ea396206ace03012a023c06a81c92ee639642988fa7052a3a448e1887b0c6e2bca0e4c4c110fa114c0e493d08a6312cc71797731cb2141e1d482951ef20704ba442cf8922215438c82cf0c5a1ac4b2144418c32) (ReplayFast.packedGroup 6 0x102c02f834705be24744a58713097611141b693c504fe1e04bce845127b221f4402846280bf038c25d8f8f0016585c22d9689072e135c1a7846f00be57fc3c097c1020b22ec726402f81c63e3c0058105061600bc1a3410581c612ec7c7800b0e1e585cb44836b07320e5c205834f06160934169820d020a2b42126c8bb1bd90416169827f020907a60d696970049038e005833b2d4a038c013819f83d2230427e40e3917e002c19d94ff05fe1ccc1b3846d27ea1b1443d80e3049a067c9f986bd1256117c47f90c30d9a15d416f93af25fe0c12126c0e300160cec1b384a708da53fc17f8c0d10f61b6c0d1845f155e0c1412681b30ab61a9c31a8637025618641a080cf1db1038e005833b2d4a09e4a7f93f50d8a0ea41dd82ff0e6608d41b384a7181a21ec15e86db04c60c1424880e308ca28442b1845f0c5e430c1c886890366177c2f5825d238e439c498833508d5098e005833b057a0d9c23696a504c61b6c1b3847710f63c2c06e84cf09da156a131c4e70ffe0e748788262889f5ddcbe44411896215ba1edc4c51eee54dc9f487a107b507a645f8e3080c732141d58d86804722fc22f400ba74e35f400581e900c6008c07ec8bb1c4d008e0318675001600740f381e9004603f40de832b097657fc208440f917635e207ec8bb196d018e005806301fa101620288bb1bf5101645d83ce87ef101445d81e90862037c1d58c8481fb03f401184bb0016018caff83f7080b22ec0f487311b0e10c466284b3037615f21fbc8bb0cea079c14a80df22a206f464243cf994e346c1d5c6b70f2d0c6e1b68404801722ec005405f889e12ec02f40fd9f8a008a005c0230976585c22d84d708de017c01196170732116c7e284bb2d12018caff8431001637ec19580d31b6a10dc37380312705002e11984bb08b6135c241961707320dacb4481ef081e12cc1e78e27168236fc0e08f79052a0b4c495892d238623fc46688d906360eac1fb8ec101fa002a1e7c45b097a09cc16083ce897b037c6e444319a36349c69980df1a01103e25d96891af2585c22d836b0732135c6b1846f080a017c6c3440584fe0b4c25783a9086e59c4455896c82171c546538dfb02160caa167c71519d239c4085c6b70215034e6b68dfb0656254c70b40b388de5dba011c063060a008c0f4819f0d6e1c5445d88bf1c0a38c408593e11cb656b417f40239afa034c1de82ff0d8a008c03183050e2a1cc433a88bb117e381425e80b3116e11d439f8404816712c40e097d102e23de44968963125e25444958a1f11fe02ca069c3bd05fe1b140e08063060a1c542588db90bee3de449688d912c624bc4a8892b143e23fc0118731117622fcbe88e0502e2034c059c0b3059e101606f8e30859f5f440b884590626127c0648b7b08ea1d1206fc437059d02ce1b580b281a729ec39888b110d23b04345845f0a2e1b9c06f40b3852a201419e8469081e10144348433086e22d4718847508da0c4c1f5885b0255008e6be832f00c602cc17f83050e2a1b147bc892b11fe24e479180b709ce008c03180b305fe1b140e083050e2a12c46dc85f71ef224ac47f832f1e46139c49c80b7117622fc70282ff1ef20cbc497895101a603dc21840238d6a1abc45d88bf1d02008c22f443185fe3de449688d9038222fca61945b0982145c74b845e865f22fc2184305917e0c1216dc6ad15790b3e259850683b701940d381da85831abc08441a782f205f469b414b9ef2070411a8485007210d41d48308821706f42da41098c5a069a059c0b30039037e99b85ed0232577a059c3bb0165018e03180df021600ec084410b8216018cb2c819f274e07a433a814b05fe22ec38988bf1c0a38c4747817d10aa1e9a0a5d4912b5a4b24063d1af2891018e08582bd093a4e9c0f484bb00c64e8c51284d706d610cc45d814b018e0b3c3958491046a28540b882db1932329cb0082d304fe0b04662414b8e2607a445d80c702960b6c671414b892200bc64c8ca719d20b4c3f8827f10aa052a167cc85005e368a15ec4e7005e067a085c07f0e1e4e9c085967f1e120af476b81950b6613e422c9245117e1ffc273845f0862119450887f109e24c2c0a28151029e29ec87c92bd044a0cbca46928c8217139c9d3810b275a1b9c3ff839d006222fc131c4fd08621fc413f8779247e0db4702410b917e042c377845f0d5e0b3c06e84a3099e16dc13142cf89ce1ffc21887f1242d042e45f83bd05fe08d42738711274e13f422f85d70c5a35f450884f1021610c406e84a3099e092c28781710c9226bc00784f10c5a1c4439888bb059e25c47028f830b4a0a54867410b89ce117c31685d70e2213c408545b78e3e092a085c855021513f645d8e3088bf22ec74743698e520e6424d845b09a611d439f847701c20c741b485950022117a274c229045a023c02e44bd9d1e1abc74940238dce008a232c5ff1d1217e474042318b6e184c433403b81c21864394860f097a3b643fa8683012e530c409812b0a6211f423240238136188c27e823109d21744011885900751cfe24f903c827f0ea421b813e8e774f0c2bb473982aa1c7e0c483368df30e649d1847722990cde066833681230ba4048803c840b0e54a9741118246044209fc4b104090416249813e8067041401944dd833e1372069c4af01a51b1e38d970481cf1ab407346058c3e))) (q (ReplayFast.packedGroup 6 0x2c7178e91004235f409f8e870076038430c8e8d05d2057c37a825d02fe39fc111821d0d6244b209fc00b004235f474a87eb04ba002c53d8e911b2239640e08e03004238bc37a800f052a45cc09f927b03da085c07b962305fa2bc481b425d8016396470197730dea0fe2129c0e12629093612193a900160084701817300160f0472c8e2f1a76123c119831b1ba1090e45e8241801659ec1de8eb51c9e36bc1208d7d1ced0906005814b1fd2535c70e420f86de59e20f1d27114264a9a0e7c14f2f21068630f9467022a54aca6482fd02ba023cab8419f90aa0b6a0c9c67b09d600020b3c4f123f5005eba5801681cf170c1ad40b98576039c0b380b90a964c420b3c557260d04460058dd104fe38ba085d1d323820ae48ee40ad8016059c0564105801638bc72c84910752157207ec00b255644a49528f37255103460c9818901a103be51189590259038e005835c815b002c0568c448073582401c40d3850e1fb43f58dde807300e4005802f015b22f463040638fda19c201cc00b02ce002c3878c44806f0dec2558fb51f1500be0058166804f212c31d4023801600da00ec4c529c5002e0058039005e007417f400b917e002c0118039005e067c31480ad0c0e1cf42fb825514224e9c6be86ef0656009c0f186c501f2070487487b322b9008e07780ad00c6034c01c84e70e22038c18293a7007200bc195802703422cac35780b71f26008a071c0d30072139c07780ad005e038a077c00b015a018c314825500721c4c07e81052d4a03bc1ed82ef0d8a044422f4105807200bc195802703421abc22f8f93016e090a07ec0d30072139c056802f060a041406087552ade24aa071c0c101f902b601c800b0159034e01c802f0016018c056862901a6038c250872d032a094c05b80fc81c7034c031800b0c52116401c802f060a1c54071832f0aca04140058629007202b4399837b0342429c35686af01064d5401140fd96560412069c00b00c618a401c80ad005e03f425093430e5a06541978253016e034a07ec00b00c618a401c80ad005e0c1438980e3065e159407e81a1020903f601c86af0d6a117c17a8a1081c7002c01c80ad005e02fc069cf4d0209018e01c802f033d00e697a8039005e103c00ec0f51032007201cc0d3093657bc01780d300c60cac1bb80f900163e3c1778755125e2544496896300725e9401780fc81a700bc082802f01c6018c0e796dd01a504169d3832a81c700bc45d8dbe80c700bc00582e280730704210402fa74e002c017873700c653fc1778ebd10d256b401c84dd015a0adc07188c106f60a649bb40e3805e0adc45d8737005e00e426e800b00c653fc17786b72b5a02b41268e5a80734e9c1dd803900c63af426395ad020a22ec07141058472128cb7d84cf069a1392071c0632b5a00bc9bb83a9100e131c07a8ebd001600e42b283050e2a22fc160845f0dce21e440680c9023200248dc843307460974a084063a74e00bc17f800b0072159445f82791afa037c362403991764e9c01c95ad005e4ddc1d480f5100a0cbc246800b0742280445f8279095e0b4c9da8f4b0cf100e6017832f091a00e46be86c507524e9c17f86c50962002c056832f118208d413c875505a65d0201cc02f05fe35f436293a7005e0cbc00580ad140200e41778c0d100a034c031403989620ea411a802f1ef200e449597b304f1018e45f8e04805f018cad6931d00161cdc071810b0aca04141e28063263a56b4071800b02161594082849b01ea201475e84bb0922587c01786b7041e346c1268d32841f1adc16f817912422454107402f90d20eec6538c77198a0ddc14a802f046625944a0895105a20cfc07b95d682174e9c07180631d7a21a4ad6931d1f1e002c39b82ef020a0f14398810b04821adc13183cf095e0eac0de84391fea344c17c86fb12cd098e3988dc91a6637ec25282c106fe1f9c16782bf1cc9042e63b8c99194e098c6624105801622ec5fe8bed075630f2071c06300160fea031c3330e6e0f147c7800b00c60bbc387823f066635f469983a9274e262c4349445190a35b435b80e281a71d5407c84b30cd9018e031800b093653ac1c9856501a65e941fb840481a7018c39b800b093653ac1c9856506660eec6be80d3078a10c2069c3330e6e0f14005856501a60b041398da881a70e4c1b5800b0aca0ccc9f88273100a034c3aa80f9125624bc47f89512efa0cfc14a8e7080c74e9c39b8333078a04140058f8f05de0ccc3898d7d0216018c680410b8216344c19d8d1a8217042c9f08413193104161998737078a4e9c08240db901e036c20388a2820b002c7c782ef06661c4c2488d7d0682361c6808d63020a35b21a0c27306820cec0698d1a868337246f489531a250cee3aa892b096608d420984412f650cce45d8332866b01bc0f2433380160ccc24d8c071f1e09d4a7583931846037c1854333a74e002c6118c071f1e09d460a82d30966123415e830b9afa30f215ec2350cf9098e24782332d720b4cbcf425d891e0eec13e94f100ae113a126c3a901c706f40714175866600ba088c6af08210416169866a81c705d4180405f8222149a017c43706a5002e02f80e31f1e002c3148105005e093412e93a7069d00be00580e31f1e00bcb2c840b00be0d1c314810505be24749a48f3509aa14841a1425d8016038c7c7802f2cb2) (q (ReplayFast.packedGroup 6 0x38403f86190eb60734b548513034608141b4813e84a711bca1341cd838e0254081875b051e023c0c5805501c201fc30c8595019a1bfc0e682531df61b4409f849b063a11ec23b84d300b7085c02d4253819a165430c81c7012a1bfc0e680e100aa040c3ad828f00fe516c08a813f09360c7422d92ac839b14ac17587c10bd9071e02a8252836b0384ba686190a62149407083b10ba1062e02a82e682070154070861902be038402a86190206062c15895148317033416580e100aa5d340c586330f15062e06680e101360b2c7f2842f2ab6186404a85950592173c37f8d8504325504453415989d6118c20583590d621932081c0cd0332062c165833702b101560708619019a008402a819903160b2c19b815680ab008422c80550c32516c0108055038e06d424f810f028e0894081830f2a925c2a081c0210206186424f80e10c1e17442cb806b052d06d624f80e10c320eb422583e7061e0a0c9d0952b028e3ec419b405580aa0c3c174405585fe008424f80e10c3203340da815709da043c02a83ef19fe07320dac09b011e02540a382cb024233fc0da8d852a820f9a276c1c701c20bfc010849f0c3203340ab810f07de00ec9ec845900d65c2c0818011052d0bfe01080e10c3203342f582ff02ad0fd630c945a85ff026c04782cb1fca55c2174c2e90c320384066860f0ba2516c0ab815b05960b247f2802085d30bfc30c80e10ba2183c17483b1ab5618c217fc10f019a00841f786190c1e038417f850320950bfe22c95188563127c189812b076211644944255811e4f7a120c34126ca24749a48407095a095421882410e6a3de422c97d1296a436a0d4c57b008e144a0c1c54d271e26020b2c1710499001e1fa95eb1c9213b46bc82ff024613b46bc83f501ea56b42638183196e0ac472686b329225bec80381650352349c0bd91130dd2001c71d80871ff106a639382770bb606a217fc3bd18610ac627694ff1af1060e1fa86ed09fa39242768d79030638c477b8e4d07ea12e427c8c310072349c3a3874b0e4a390c060962709361ffc56880f121b21ac417f418389da35e40c192d11c99060e1fa84f9186200e469384fd1c921c6431696070dda1c943a58e43299e03044918921134a26cc30d8e3b0d6213c4158818289fb3bc41fa44f9acf60fd21f9c73503760fca276c3f509f239342768c31006e349c1068e310da613f449588ff299e3b4472144fd841a38c42768c3109f2393425683f52d4a17a49a88df289f31cd42768c31041a38c401b8d2707ea13e449588ff299e390ca8780371a4e24ac47f94cf1c86185c1fa44f989da30c444486c089db083471884ad006e349c1fa84ed196e13e47268ec9125623fcb86964f1c9113e665b8d2707ea579472481ab02f61b4c1fa874b2226189c35f8e3a89db083471883f514960902106c0371a4e04e461884ed1b7e13e4053836b072e37cc1698dbf07ea2c0c7218ad1041913e609c8c3107ea585444a898a89db04e407d8c308017002c6a8441b8016106a275c00b0de900860058020803f002c00f419180160642273c00b1825107e005841e89cb002c6f144d58016333a268c00b1fa513060058c20897b002c6d944af80163292253c00b18c112960058e62891f002c72c448d80163a7a241c00b1b4d11ae0058ce688cb002c737446380163a3222fc00b1c29113e0058ea28883002c755443180163ad2210c00b1b31104e0058da08823002c6c8440f801636ba206c00b1d0d102e0058e7e880f002c74a4405801630ba1fdc00b19690fe60058e4687ef002c71743f58016393a1edc00b19850f3e0058cee878b002c63a43c1801633621d5c00b1ba10e860058dee86ff002c6884379801634ea1aec00b1a890d4e0058d24869f002c70c434d801638721a3c00b1c050d0e0058eae8683002c6ab433f80163aca19dc00b1ced0cce0058ea6865f002c74c432b8016313a18dc00b1c710c160058e0685fb002c6ed41398016393c9f88805006e349c1828dbf178e587c1b58df301f22c0c0058e4f0246390c06083e3027217dc17e80850e961bac65b4305806e349c39096b7123a252c9d38df3096603e41fa4017802e5cc2152c43d037212b41bd80f9054900de0058e4f0e4e00dcb098c30806f002c72782f11c620c1465b8d7d1c4e10f40dc848b095a00dc72696a51be60dec07c8f84806f002c18d8e491c9e0bc47188305196e35f4713843d091612b401b901f29ae37ca18dc00b1c9e0bc47188305196e35f4713843d09160c6c726838b04b50c6e0058e4f0e4e1b7c3a1823710f6430c34e9118860b002cb048e4e85ff186c71d42fd986238ec2fe8e4285f30b64a68937c85eb506ca7042e3910e542a16fd761134d0b6e244825a859f111c21f8c328583122c1ba84472f250afe24495112e190af648f8eea85770de41ba8c4685730a5493d42b7929e573a02fc12300bd0a1ea8284d12d4509e623694d884e701cc297425d801647a48119155045a07e400f41258016408c8f58f510aae43242a8855923ce478c8f496d504ba3bec2ef89d121ca1a3c2ec95a9081a323c32d93c11da6039c92288c7235a47bc85b802122161ff411283cb024a2f72131c5e72b4d097681191eb0aae43242f091e6849b1c9c7b3413f8016090c1268d911c5e34ec2478e911c0612cc09f8dd105a635f415e8e58827f) (ReplayFast.packedGroup 6 0x36c5f7418586fe344c0b98d071c2657ac97a8d0b1a1a3f2c6814173917a344a06dc37f1afa341439a93f3125a236409181c113164fc425d886926e20c5c6868d030dbe115c92c80db073d05660ac8023218a05be22b802282b305bc0ac971d004105be0ac84570041056601784c082ab4be49eb9462828b180c99e41358c2e1c942708eba82631c94b29410d821a44048c981fd20310436086913903e241b2086c1f703e6400a06ac7fd201607f487d40cf8fda342a05dc7eb0fda356a058c7771b45012668987f11a9900ae0dd81bd1b0d00960158159047611cc11c84b7004a1dac08687a90176134c02480cf003e02742289734813b3c4c75f81f11e5900960158473096e134c015823b004a19dc058974c804b00ac22b8025001a01dc0368289037d0096015815908fe08ec383823d047212dc01281450bc2178c1b082132dae1aac02fc0011eb23cb434082ee8057027422b8159072e0d241c9809d096e00ac239847d026a0034baf80d511163c1a015c1310e1211cc11b870308fa4f3c01587e7026a003406a8f691e0217548c8801f010a3b1c75b843f00bd04d69268134826311cc11b847d288103563399756813b0e4c1a88349072e0564381802b0fce0354052806d013a011c2e680a50e121c0c0aa861b1f925f2a06ac2370e0604c406a95eb0e921d1c0d5889d0bc21ba40b781371e25035601587090e06139475f80d50455056622d815882df3d6ca78884082b312dc23984d682ab139401541458176108c23f847300561f9c18f941e826b3da4aac8f0682633da4aea8f0682431dd40f68c1a81fb5bec07e410ba3da40bc080c1fd222d03f612593cd04d103668e192f309a903460f3841f22be0abc8a8409b868e0ae42474095898a0b6421580dd09460be47e640938486117202ac46508be0a542d64035917a0d02009c1350026025408581312c8e036404d8095006a04d401e805509d6040402e80d102aa1a1c090822d028a03f404988971b5505167d6905b17763c82090c49f27820c542bb4101826a13ac04d809502e600d4009805502023eb4b3682a10e7618843df905b065e1084199841b0fd64582080c09b093e025401a803d00aa36ac07e971317762dec18f40fd812a00f401a809b1b560a1408040d1893e033408785e1028a0fbc0688225045e009467f954907d64f0444b905a81b3127c04a8035007a03340ae815f021e036415383ef19fe0fac44682b11161026e01a803d00aa033404d4095806a00f402a80cd0042025404dc19d0c3a01ac37783ef033214a40c284ee812b00841ca8135007a01546be8a7b0e763ddc0078095069a0cec7c68406812b22f41a3848f081a118c20582950fd613c43e7928b15e24a32027c325112e433201ac0cd059607240668095011e026c01e80350042054c0a3812119fe52bc158859b012e22c201ac095006a023c04d8013026a00f402a80cd009e5c4c07e813f19fe52bc080ca7b0fad03f656382d9022a5c1c1b1846d102e4f8c18f404fac8e025401a808f0136004c09a803d019a04fc2758fa7093e048467f83eb009e08a444683fd0123123c45e833a809f015401a809b026a004c09f873b1eee00f404780cd024202547d381010432056427581ef01fa22f421d90da802700f4066804f0a3a024404a82cb1fca18dc01080130a5621fc1754091807a5954027c1d1007a03340ea81d7035a072c04a804f00420664b85404f819a00f40ea81ad012a03640e581d703a201540488155022a5c2c02783210c424ec45788758826b0e6401e80a680ff0d1c14a848e807b00f403f845908b6042c098d647027d042e267803501ba128c39c824a8207127cb71405d866622f4205403d80ba075410b81cb007a01fc0af81550bc63032068c49f0e1a0a0caee976c80bb017403fc45900410176081807f00aa033436d8227021614b42ec85e1026a04c402e80d10c6e1cbc385410b80fe1b6c085861d00aa1a9431b816f03120c840a286f68313188457887e282df1a9431b86a9083205bc01e865f288505be35484190d4a1bfc78587070e0a5874113810f129a5a9c24f83d706aa58d2085c16f0032042a0b7c07f026a1b6c1138dc70d4a587402781af0dfe3c2a09ac52d0bc204d2085c07f019a05bc012804f021505be098810300aa18dc0b7818d0442062439786a503171764385416f80fe042a081c07f00aa03340af815d01b2037408780250262040c085c6db044d040e31b818d04421cbc27f407f819a0b2c31b8223176d004e0668095035a015401a81030e5e004c06682cb0c6e02540d6807f043e1a942ec851480ff053c31b8095011e5a540b7846f039e0c8a009c6db019a02540d682cb0c6e1a94353953b00aa033404a81ad02060b2c31b86a5045200d4397808f02621c2c00985e506c601fa081c6cf09d101fe12a80cd0596042c03f81030b41042e3238f3282075e2c085802309d501fe06682cb0c6e02540d6808f026200d402a815b00fe5e3c009969502de5dc2009c637002501fe06682cb0c6e02540d6808f026200d402a82532d2a004e0c68013043e1cbc34d86a480ab03340c581c7011e025416581a30ebe1db41db8055035a5a54149801280ab03340e382cb034618e402a818b0206023c1db805b0ece01fc30c852f28b6045409f849b2d31068e0c58055036a071c04a818b0206))))) (q (q (q (ReplayFast.packedGroup 6 0x57940da41af836a01ac00f834326ca5c340b881af1d5106fe39081de836b1224035801f068635f4735843d1d5a06f43088ea9036a1ae436e8e9a836b068c072806b003e12247568783123206d20d1c343034606fc0e3806b003e5c3448e934903923ab4b9383bd1b4507260d186d30685071e6a69651068506fe36f8ea883470d0c30f83430346283475441a38686068cb1c8d4c834701ac00f81a31b460d0c6be8e6b037210f424489bd0d7e447c74d41a3a9fe01ac00f83431d5a35f473581bd087a068c75481bf054635342458610837f01ac00f8ead0d6639ac0de8330834757ac1a1406b80d6068cb4f800680d706b4744843b00d5068e0d181ad9afa39aa0d1c43700d70d0c03596091a9901ae1a181ad08b601acaf5800709223aa40bf977d10aa442c4908927034625645148e6b07a60f44b00827d0fce126c12494dd1bc906b6035800706863a246be96091cd635340d684f71d5101ae1a186ed08b25a7c8f48e8906864d846a68721092e11646be8e6b095206b475481bf099a25ec47f8a1f26ca2ebc0b8806b0c86190405b80e5115a02fc3f38de52a320c4cad9828707464a92035c17108b21bb48f4806b0c8215ca0dfc1bf0686116475486ed23d20dd4708874b0c4e5a9474d86b11d5906fe1c580e4835b0d0c37681ac836b12a414041adabce0d0a0a5d3a706990426003817d1aa503962538b03094e03946038109188e53fc13a95eb18b618b462b83c317fa052c401874b18a21ab437684f1051a2fb20a5c0e52502301a084c14b000e04245f680e5180e129caf58c5b035a30f4b0081e1093609d460a8ecd160631520d6c14b000e129c0728c072bd6316c42a931d17fa04245f682d712b625dc2df94ff04e9052e0728b0b180d04260728c0709720424b44800682130394603931d17fa12e425396272bd6581c24d8c5b0e4a3054af68c5681cb052c7c784a7035a2fb40a5803917fa039413a81b50e4a1c8c62b8c5b0212254c61e41b5894e06b4b038bec8297311c0d68bed01ca129c0a582751afa21ecb04836717fa11e40d08c5b0e460e44a41869d2aa5052e623814b01c906b607281ad04ea06d4623814b9afa30f47f4814b10d2541461141b5835a09d439a80e5131621a418b830a835b129c0d68bfd0e4e57cc25341ada7ea30f40dc84b1035a311c07287211e72077a0d6c1ad27ea30f20d6c0e5088612b424883a92d4a308c0b2c3110b2503960038235094e4bd4623848b02ca4d8422c86ed17fa1c846be8c3d035a24ac47f8baf01ca09d439a81b5114622a443c911f14e106d650f84a710a6218c4568c5b0c5a49bc2d28ed118ad03960b284591fba03920b2cd7d187a0594b528c2325ea311c1d18375052a1a348e0416597da09d497a8c47095a129c6be95eb187a316c21e83f30d662ff40b290d4835f218c9a641ad9ef209d425386d31fba303443d88a711461e440954109aba612d417b846f09363b7410695ed0211068e1d4843719d5068626484f729fe436a0cecc511c120dec740419983320eac1be84bc83330dcc1c4834682e74d8415141398dda22a2084cd7d006e0e84084963901b504261d081391ac600dc11f81731ba645c4b0a87470e9603dc5858c150e4a17dc0038de50212030464c968b07c505ce09c8d63006e37b40cc88ff12f612246e483a10e8e57ac3928de909ee001c0b98c9908b210ec3ff84a909920e8426691ed23d222ac35891ef1bba172c3328a0082e712240de843d02e626f20cccdc907424d940cc800702f213dc64c8ef11bd1066609c8d63006e06646f283a1006e3b420ccd36502e2132411f8dc92b9e1bccaf48db5033237a40bd8c9908b25f1c1ce82cc833358ec1d04139806e37b41d0818501b604e46e9819919325c9c49588ff2e1a37a43918d7d1b920674a338c14833b12241d08f79125623fc4858ed11bc906660cc819d0272374c256818501b6122401b8ded07423de421d934912f208042668db50716068460a419d827200dc1d083a50e96187c1d041399bda061406d83a1006e585460a83a125ea35f4af581391b92254c6f44185874206141788dd2830b061460a8039193235f46e482a5033906161d0872728ce00de6f683a10d5a1bb437486df193237746f481851ac6068c06d83a1035a05c40be824d006d06b639a81bb0c5a068c06d81ad1ba65c9c49688d90d0a245449589b1040e14e417941ad85e20e820d1c3f3096606769d38db4830b0e843768ded030a0a8c06d418587421b7c6f4862d0dd237743768c990d5a1c6c0bd9365124224544d9864909e237940c28c15010e081c0de81999afa37220c2ce1307410466317872310f630341b390c322321f0c23c86690fc20462084c0db07420424af380db1bd25df449089591afa06146e441098d5a1b4c36f81091bd906360dd97d0830b0ea421c90a482e71acc6f44109821237a206dc0db19e20dfc0b9917127e2131c0c2843309ae12646818d7d1a0a10e455f8c64830b0dfc0b980db19e20614632841d22e106161bf817301b633c4a7f92f52bd635f46878d031a1a34142488855075216fc0be89b681b7036c0b9c1731a0d036e06d8c6506fe344c0c28d0b13165a7c4348d030fd606343918d0d2cbe3e3c6be83d11a1e341450e8735038226e49a5861b1a110636b03837e830b2c0c1bf40db82e6341c7c78d0f030a) (q (ReplayFast.packedGroup 6 0x51e96d92e50a7241a2092c17b07f1030e06080c301b5044e194839d0309043e3208182820713943ff802123bd037624f83210c020c72068ce7b1bfa34d46c4817b096639f469a873503190336330871c800b554c002851281230984a2e8caa810311b4a69405d836a140489389ec809f4584027902e80ab1a542b093fc809f07c488b403ba2be07c488a40359ff63ffc2a49000800735f401a83950122043c0e48021009e17cc02a8ad30006160c44e811280070e640e38035077a072401d8091003e0e5402785f3021e008402a8ad3028e06bc26a836b1faa000c36686d700ba17ec0c08406800703440014055861a0c3c0818285050601c43718510809f0ef40e38091003e07241cc84d5004200d41ca815302a2187402e804f2796022c0409023113a4f0414180550a0902063b4815480ab00d40e383bd01220724010839909aa054c0a8861d00ba013c2ef80cd19fe015409294af2b1d015644a88b0809f003402a804f00fa14b420f91552016455c44e855122bd015624f8ed3297256949e08fb8809f141444e8ba680770724010849f07320e541de81af0122043c01a80cd038e3c24b7b8f0b01ba092c0c782450e020cdc01d81530c3a4114378860b0a5a5a9c04081b300ba20140b884d5003e1ab41b5804f113a0f74045820b1222252c4af805509e2411c83b82af2075013e24f92352e264634027403badee127c06e824b031e0cdc01d41c9872a187c2f98091021e00d4b2787490da61ba40c481030ed2044a0c4c1472a560acca9e4113a5f218fc0a68eff2e2601c2081c30d061e1b92048cb0302062c0c0488395268603841de80350d5a0e641b581890226183c394856b2d521944a7c4189868222f41bc4113835e10fc089841108c6125c5194113887e1224266897b11fe5c3445e833e81230e645818090821f0e6408c810f117a1032087c0350da60e640e3801f01b20ef41ca836b03ce043c0c496290c3e17cc0898e671a5a0b6c6bf418988261104245825a8227071c1de81e7021e00d41ca83992c52007c08e81e701b21ab48a88113052a359468a8e0d02f6435208ec0ff0372367a089d151052a1b7c705410f838e007c1de8395073210346ff8e531b16187c0dc825e81b3111c21f8e528077043c0ab403581b200d40a9874a806b036410180d90206071c1ca83991afa3e9c01a83470822123c0dc829522a201bcb7881e728da05b413780a2806b0e641ca8d7d035e03647d381c709aa051c0a9859b029a0084087810306d6047401d8035091213344bd88ff26ca05c445e81810676044c43182952d8900ee1cc83951afa06bc0e384d506d600ec0c0c48b117a133419f82bd0681047645e834c82271fe443287990cdd043e24f80cd1e16092c08e80732a55040e0e3839909b903660e3839901b2007c76884dc81b35854089810307320e540e380d9031206041ee849f021e1eec2268a7b116a003c3eb8af108ee1e4c192815100ba16bc04597952055043e1cc8395020606240e3811301b206041ee810f0fc64f2ca8b9479082a22ca087c11302060e641ca81c701b206240c083dd021e3eb43f1410f821e040c0c481c72ec20e64089839501b206041ee849f07ea0174044920b2ac20544192847708fe22dc2ed865883030ef40c084d5204647a40fc91550afe079c9d785750a5a01743dd90c88313040c08980d903120f941ee838283133c2c0898103019a047406c9629038e0e541cc8189039201ec1de81810fc6079c3dd85a28393014c0c084d504b9062606e8103019a044c08e810f02ae3c2c3808053093e03641ca81c903123eb42fa844d2c69062604085df116e11dc0c483248393040c0668113023a3c2c06c81c700f60ef43f187bb089a168c3a7410383a207ac0898103061e0a14141959301b229ec12380970fae227a081c0d9072a07240a8844d2cda29ec3f181030fad072624f81c7072a11342f983bd0fc60fc444c87c91169044eb0a802081b3187406c874b0041036630e874b093e187406681c7072a0e6406c80dd061a050c1de81130be64be43f1889316021d3c20f915120160ab48a74113875a113436183e902aa218cbb040d98c3a055c08981c9021e091497980d9039213549d781cd07c20f743f187d5112622c42f5812b0b0e2174b419424839b408c8f4915503f2137206cc1c9039e07ac25780d925e607320e7c44d09ba073c0e8c78d03a207c40ff915c83a340ac0fa900a839f079cb9a863704dd073614a83da83933eb4bda858c838f004cb0a86ed002506d628081b50a9614cc84141b5a0ee14fc98041af89a20d1c2598410835b1c043a4418589ca0e843ff836d24f504660c2800702323a241a181ad2b2e06cc1788d4d0e4201ac00f83bf124225640d78e6b05ae16d442a86ad2bce3aa20d7d5ad035b0d0c08c8e8905e235344c5886900d6007c6d18185000e0efc48e895f207206b20c2c11925ea3a2208cc1851c2204646a6806b003e068c0728343054635f40da8da2830b06bc75681191a9a08dc035801f034603941a184c5091654144348d7d054639ac6d1843d292e3fa412d83a7000e0e1c9b38184836b0a9473541af8686046485d8d4c823306d411f806b06861b4c0d780071afa04640d08ea8835f06d4035801f034603941a181af124224546be8e6b038e10f4754817b1d72094474d41c78686) (ReplayFast.packedGroup 6 0x164c2078029005e0394a7f829d06825244964803f018d00a620383a106de00541dd802f0206039200ac007002a00741e78d7d067610fc07180e50052115c24c91552d020d346be833b2cda502a014c01d079e35f419d81b30372565c2074015800e00542038029086235f419d801d079e06f421e8053074e11d404a809301922184030840f03ce525c8cb886911560c1c8c94061874235f419d801d079e10c40de843d09523af4434840900c2258c1a6897d015d024e0498052812b35f419d80f511660a7c207409381c603940018475080e00a42188d7d067600741e781bd087a024c1a684071afa0cec27595ff21c1024e00183af08ea14243b5816b22a9014e0298407005210c46be833b003a0f3c0de843d2ada018607181d280a7101c01484311afa0cec00e83cf087a0d3402989792692252c4af9727081e08e426380f51d7a4fa43e0851f07420dbc36440539afa0cec00e83cf080e122c21e84a909d61332014c407091635f419d801d079e10f42548029024e1332014c0e301ca101c2458d7d067600741e7843d095225e44bd897d269223fc48a94ff081e06e412c80f72d4a0d344a283a71fba21ec014833f2e1a0d042508053041205c43cf812b1161014e00e83cf0d5a1afc3b18332805321ec4319752802b001c00a8431005253fc2074029803a35f402983410676101c25480e301ca0f3c0dc80290126000c4bc897b269223fc12c970d26ca2ebc07b833f02e202dc0ad86cd065a037430e8d6a80a7101c07180e500c2103c049805312f1024e00e83cf05825a941a640539afa0cec20384a9003a0f3c21e887b081e06e4245894b2d4a0d342758295128a11a419e8805116100a61d08407091635f419d801d079e10f42548381099a25e4b52860b069a0a5416981cb0225005600380e301ca101c2458d7d067600741e7843d0cea00a400a840f04b60dac275838126e602541d040158942014ca488033145e131c3ff93b5235e2ce400a84e50f3604cc07e40299afa0cec00e83cf037a001c203848b087a0d04308833f0952218c0148ebd10d212040a540298682101c2458d7d067600741e781bd0cea10f4254840f03ce3b2412d916312560dac2758381115623fc26283a122da3e8a00ec08f018a303404980df003a008c09f401d8052007422c8006803b031405a8d7d06760eec1d484910042007419f8f0505da26b41278ed5032e101c20783a108da11c427280b7095208d41b0820f0699007600e86f90241007600e834d005200f42038d7d067621541dd83a106de139c87e401d90aa35f419d80b5018a0eec0108163081e12c411a82b509220ea4014843309ce25b4168801c8243215438c84911afa0cec1d483bb005210ccb2c84e709ca1572062c0c5012700a46be845b08b2101cb52809281bf116401440c581be21a41a68805005235f419d8459000e05d406240df900a3af42078235069a00a46be833b116a12ec203848b08b2001c275894105a6031601e83a0816b02d406286bb0861031605a8d7d0052201c207834d0676116406f8006816b00a46be80b505c61b6c43d8186816b10c405a95e9081e00a46be845b08b24dcc2038021039e02549ed83a12eb2139c1c09166816b35f419d81b3038209942074029816a06841a68029018a0d1401780e51afa059c203833b087657a42628003074200841b5814d068208dc0ca84a12cfe138c11280cb00f604820a6cd7d067612a477985d3034500a60b384071afa0cec05a802f01ca06841a6843b2bd2103c254800307421254010836b029a59fc01440c582ce101c6be833b016a00bc07281a1069a10ecaf4840f0952000c1d0849500420dac0628029868200a426640c580060084029967f09ca1ffc6f585bb018906860b3802f01ca02d400183290739059e05a802f01ca035e97a8020816b00bc6be833b2c2e101c25480e5091602d400380d70682059c1de840f03424d7c014cd7d067625e44bd934911fe3de49b2843102e200a20d0d617080e03940f780d70682059c0d041cb869a35f419d894b08020cf407b916e83430d342458d7d067610ec8708295040258d4af18fa721ea078c4bd92af2556414447f85452af22eba0b3c3bd2c2e035c20780b5000e101c0b384c507020e84284945705b21dac1b2835f101e4fa4b528b192db609020b3d617080e0d341b781da81af02d40038ed71e12014cb3f833f023213943ff80d70b660ccc2878166816b585c1de840f016a35f419d9617080e10d48e940b583420d042038d7d067610d41d483bb091612a405a81c10862049eb5284ea816b35f419d9155039a09647bc80f708621b6c43d8367181a07540e58b2508ea11b423b828b024e02d40f441cd9e9e35f419d892b061223341a68291039906862038d7d0776090c0d0833f10f622c429181df90b2157a0edc0130741074eaf480e4839f101c2568431000e0d0412187212f9a0f3a0e6c2b50741023e01780e480b7023c02d41c9a2b207c488741c79056469a08ac4b7072e13642388114823b57ac2874115835e12dc1cb81150c3e57f40e940ff823a03fc73341af88a206ba0dac773014506be1cb80a6834f1c94a7c418f80060e720c1c2e5030626ac05f8d3e831b076c0d38d1c830b2a84028934c8213001c0bc81088307030c4d541818e464f1a0aace651a8e3a0475084a9057d))) (q (ReplayFast.packedGroup 6 0x123c0e084d5015d004e05688bd00264e9c1a340af981a079c8be882b2329004e056802f0052000c00980af23a635f426a40af815a0ca427540ad82de029c01780d70051024e0f7818c811705e40bd8dba8113051cb5890650a7e4b62035c44d2f050186045801c80bb162402e801c806f022400e402389e2007600e803700c230fc0118e7d216a102a030c037003a008c73e812311e60d9a011cd7d00c2167c33a801d006e102c01180b5015e01ac6c480e91ef230fc49588ff1e46372c30f964715320344b3d8cc680d700dc00e806b077a30fa035c037003a131c0308023016a125c48580c1124623f474093a91bfa51cc65f4061803a00dc73c8037003a2c0c205401d80d6024c00e8061004602d458595eb0159024e97a801d00d6018401180b5012602b436f80b72b9e3b4471940b7a5ea01acb0a8c268127024c00e8023077e02d2049d2f50126018465680b7131621a46be8f8f015e511417740b780c2007c709806a812700740358061004602d463d8eeb018d0076049806b003a24844d9891d2692018401180b5016e03140648d71092e12e4acb95eb0366044c0d58e350206184436384331156135c080849b2cd60b0c88240c9816e115c585867500c20bdc0e280fc816f00747c78e371616018471b849908ae580448680fc803b24749a4806b1f1e007406480c505de02dc42a964f1d3903260308cd7018b3de4062401d80d63e3c0308023016a007400f8cd70e4a57ac3a3819f19a900760358f8f0776018401180b50192565c8b893f12b5a4bac05791af145e10e400e40c980d624844d98f8f1b2e16fc063d5eb1b2902de4908959004602d416b80c4812701ac030812080d700bc19583bd084201ac05784b100c20f040dc8023016a1c8425d8367089e5f34049873507e60c6c49697d1091a126492c845712c605c4431815907d60e9c180406b804602d4017832b0e420ef42108061078206bc18284b327ea113cbe682f70635018603086ed08b601ac45181a5115101aeb4f806100d61e443eb8767275501aeb4f961708b6008c0359381072e56f405b80c701e242f485b82c5216102de581806080d70184b2f96170c3e5fe2030c023016a01ac19580611eea248c4a380bf0322124cb0b864b02b101ae06b961680c3004c17e402380c201ac0119659005e0caa035c037081601865818023806e018420592f500c200dc011840a80c3594439387470d5a08dc01b82f111e630fc3a488b7116a00e440c85e30bb621a400f8dfd276a1c2c6c4862b0d2203e49f782ee806f22f40648037016a12249d380611afa4d7405780b7099206747048c510232533c47f897b099a10f403540c9806e02d424480611afa02bc05b8ed10dbe1b4c3768ea105de03d466d403780c2582405b80370192336a01bc0612c1200dc00f40b780c257ac9d380611c12049475286d32c7202da092c12500c235f4057812d2c5258241518ddd19b6366c243843d04b504b675093a71c1201846be80af016a122407a806a824f111c15f4125824a4e9c0308e0906de122c6ee8a992c523a84093806b99b61bb40354127816a01846be80af274e382407a8ea50da602da092c61f00c10486581801e80af09f43d080570799044e0b895e1026d040e359817b2e3e58ba07ec2f7015e079cbaa40f5837a10f430840378e4e00dc3a340e99cf20adc6c44035806a03a489f8557228103a62a8854b2291038e0e8801e81bf1ff42c880d481bb10fc70f400b80160f141fd817f08d5002e005812506a5031e0c189f8806f22f41e196091afa1b4c48681e7018e58a40d187ff0dfa00da064c8bd019258e436982ef1afa02bc75e934302e621a400393630531032624596390da60bbc6cd8d7d015e10f4264825b033a0dac143936301d20b642518598818f0f0c45e80c7274e3822063cd7d015e366c15280e4816f0dd40358ed1003e35f4af580af087a132445e815480d72aa4b048ed1016a12acb0a88bd00d6366c07294cf01f224749a48f8b04b216a417740b586ba02d463780b71a3e12440638d431afa57ac0578d41026e0ea421c85bf10aa26da05bc0b725ea34d2063c0b71f1e34d205ac35d0dda02d47688d3e818b35f405740b7917a351a05acd47016a22f469a40b5abd6350405a8a2312b235f4057969f0976589c68f849b10aa04b406d40b59a8e22f43f58d3507a25a7c68f40af816a02bc72840b5816e397405a84a51cca0bc497a964f1a5638841e38e5e816f2c0c25240b5815e394425280b505e234aa05acc350e424e9c6fa80b51b8602fc1b882d30be21fb473240b5815e394424d823f186a12947c788f32c4e029465d8085016a565c58595eb0db204dc7fc40b59976262c7c783f1121a402a057c8bd1cc902b611f813726c902560788fe081273de4210407b80f6428c9d993e72cd9004e0178013005302b401492f50809023e16983732b8d018645e801480a748fc4559240807f122c24a83aa8067524403a93b4803b07bc11f817907bd005600e801500530eec011401d8296101c00e8029081d007600a84851afa0cec254801d079e10e41d48164805300a46be833b080e12a400a801d079e00fc1bd80e529fe3af4218803310d206f40df8340807f101c01494ff011e35f419d84a9002a00741e78033053a0d02014cd7d0676101c2548015077600741e783a106de) (q (ReplayFast.packedGroup 6 0x597c3a5801f07e206ac44a90ff106a043208ac49504fe11140be88552c5a16fa083d08d0b563faa056c7731d8a04f200ac01500c2244a042c085015902fe24c84551481021605f849b010a5fd463f4085890602141788cfa810b03ec601808503de36a41c78483092e05144c58d7d01620fc46ce8d811b4a0f640de8147014a1eec80b40bf81f6300c6d4838f0906357408a8c7f010a125417880bf19f605146ce40bf81f6300c1c7848305e235f405883d919f636046d2812d020e02fc0fd41159aba03ec6018da908b6290424e849919f65c546b940fb9b5205642418d7d1b0203ec6ae815b1ae64fc44c58115100a21a40ba8d6681f703ec05641639c261ffa0add2f50159056645e8d8c82ab1f0c7f84153892e125406d414d8c362e6a02dc45b00b502b66c688bd1b51016e0a6805b001e088c76895e715d9016e0a980b100b6085c111821d2ab622643378459112602b417782431d1634e4a8e8e2c82a702c40a6800f0446053c039852f085e1d9c3ad87470e4611642b4414f829e481490a80eb23f1053e0a78101026e47ca0a7d20301e247da0a6c22325e2003a0a5d7cb0c361952065c7010e8d016e0078039043a1c9c99d846f2a72088c0a780cb2526016a063c089018e306200ec54f0039051e3e7801c827f154400e41378a9a0072099c5fd003904b6304801c824b152c00e41138a920072088c5550039041e35c801c820b151400e41038a860072080c541003903f629f801c81f314f400e40f58a760072079c539003903c629b801c81d714d400e40e98a660072071c51b0039038628c801c81af156400e40d18aae0072066c553003901ae1d6806a8193054c0c4406581260192063c3770575031610a80cc81831a7c23340bb8f2606a205cc7272a72010c50b40b78f261dea05ac547003902c692e800e815f0e7400183a2802b1afc00e400f801e0052056c1932575028e36f87412b61026e98e90bb2cc6079a043c0870039025e05d80b0800b50ec002408987160e3c1bb8e0480ff01bc0da407b844e038a00cc0110032028a02bc0890039014e05c858f0039009eace82630ca6009a01fc109071a024a01ec5fb003900d60388119006a477c907883f243900d601a88311066476201ad1f923ba483441c85a7023100c600e803526ae4082010c00d002229dc0f2401ba78256ac2dc901c801f02b40188761015a22f401883ab0fda00fc00d93d9016a00f42588235001e008402984c526e611647e683f702220b441c280f280a7003c0178029003600849f3889327b230341de81e7083e014a010c02f005202b400d93d9181a0ef402b84dd03ce107c010805280af00c40568199005e00a400d8c0d001e116409f88b708da43c455784e50ffe48fc45e8110806300c401780290006006c9ec84c526e62972018c02f0052000c056801b181a003c01884dd08b204fc8a68477116d00c601780290006006c9ec8c0d077a07bc0f3841f0062014e029883d038d014e8c48823230900f6056802f00520ef445e84108063006c3ae800e804300bc01480ad00364f6460683bd03de107c0f384eb2bc645cc45e807e8037003c0178029015a006c44c88930f720084b5293f506ce1a34275847509b600c400188bd00fe49fc455927b0a4a199a018c0ad00425a941ce801b09ea13ac346836727ea22f405b809a804335f445e80210062003c056801b07ee00f427a95d50efa0eaa01ec02f005200f422e4021806202b4007802f00520ef422684590e9e107c45e80212c8e13acb1a807f22e50086056802f0052003c22c88bd089a00c400d83bd09ea0eac3f68385012d006e0078021005e00a41de80ad018235f422c84dd117a006c3a780b5082206e401880af0f9e20ec00e861d230100c6056802f0052000c3b0401b815a00bc01496a50d1a01fc0c7802f005249e43e7883b00360072010cd7d018202b4007802f0052008422e8031117a0d64b52887b0d761b6c03f889f24f21f3c41d882f003a49d493d86232a1100c66be80c1006222f433a800f015a117405a8433005e00a41de841107ee118c0e0871910aa014c20687eb020a00f40884053805e00a4056871907ee215402980b50752008400783bd00ae1f9c41787ed230a0eac0f695930c61015e1fb88550e3210cc1e88105144604444ac9343214a0de2029c02f005202b4007845d004210cc41b92d723160414157821700f60b1c82140318cea35f400780ad08ba00bc0148021016a030421983bd0dce077c44f886910e622bc45e841107ee08d425881c109220ea4204896112ce255c466893105a23eec07b80311daa04fc07595fd00ae1614a724031805e00a4056800f08ba1b9c01e802f005200843ff81110062014a060c02f005202b4275838d070a591c1d540b7815a00bc01488bd0fda1fac1d5840d01c209e205ac0ad117a123a057c1e7083e461204bc1e7083e461a009c7992831003e6be800f015a22f400983ab070a1fb49d3839d00fe58d493d84f52e6e1682007c0ad00261d84056802f00520ef445e8411181a0d649ec848f038212c400983ab070a1fb401f8235015e025c03f800f24fa49ec41487ff0c3249d204bd3d9091e0eac26293731f9a041c9f382d108f611c41708097016a0fdc08880f2816b1e7c43083ef12fe16748c340af815a00bc01483bd117a1044606835927b2) (ReplayFast.packedGroup 6 0xf401440378b1600da075c0eb2056480c07991f681df4d5c006911c805f0bc4017408f8c5a1acc146403d807a049c072404b811e003c36a84531106012c12b408f801e075c30f817d2c1d012e296968f16b100a60148c2903364bd462040298096007c24880291afa582461b8bf70e42039445e8c410976589caf5849b18a6303c8c8885501de22b2025c04b180200a46be80b1186e09d439a875717ee066c1788c408097012c6be8c368097023c614804b003e10e41d4819b18824c745fb80292bd602c462982ef0b7e237c852408f83362c2c620404b83363104047804b181d023e263803917ee08cc24b9353186e4d3c07b819b18824fc4b4f880518520ea4bbc8c1d011e03920cdc8bd01c90666bb094da832f408c44e902a8327000c053414b82962b8c17d41799df605e20b5c2f10051037622380dc82bf4a9c82881052555031e063838d01c9050e001815e824f04b4099811881f703ec95b40eb81d6007408191f2820347f4818801d24310236046816b258d03ee82b80f3258901c674588551c5901266c781b91cad000e007861f1532003cb2880710006122c0c481430202003c02480fb0dd20052024c0710006064c024814306d612b40cb81271d61065e45e800280e3000c024819304e1000e024819300e234e40c480490006064c0388dcf1d16050c24981011b1e1ab46be8e57037210fc4de419581a2060c9f29332832742d40074163a04a044c8164153a00203e47fe4151a22244540688ff8822b054408a8125022641aa0a8d2db20d204fc9764115a0ca034496e40db8da6003a069d20d007603f434b9204812f04948fc4093a33e04948cd4063913a1712024c00f1c2619d4080814303de35f40f380970376000c3ff804900c64582024c00301261ffc06986750202050c0f78d7d03ce064404b81bb00924582069c151001d0126b93892b11fe0124b8680d28127003cb28836b000601c40a1809702a606440c9809301b6347408a8d36812701c40a1809303761cd4be89365096224840b189b30b7e35f472a4193888e096a0b1c14300e2000c68e8db7092635f40c88e1f1c564fcca52962e812f06540b181430202000c00780971a02036c67987ed1d9a593c07d4097800604040ca818d012e064c0a188bd000e3b340cb4193801e04040c98a3701f506560b1810100e2003c0ca815119ed06560b18101001e06540a8c7272a8a05443a44195917a34020b1c1430202058c0ca817b032f064407d41958286125c1b58195095210f44aa84cc832b040403888bd1afa436a0b1c0710202364c0018d590fda19d40a181ef001e35f40c881e70f6203ec359817b02c6065437483d90ffe468a0cac10101f6003c0388d93000635643f68e130ffe362c46380232339058e00780710202364c0018d590fda058c88041938286040403880031b2635641ab8d6e832357ac007418f801a14ba0a1c143031b2c0c007413d827a4c8484880f326190626b0a800e830f1d2c007417f82fe4bba0c2d02f23f603cc9034183824a0444989417fa0da049496f4143803e59ec007413d827a4c0c07e907a827b04940a14015888e0052083c1052051040603893a9015d033e30f800e8093012406d87ef019d018e038800300c6374c3f687f10231022e09e902880d3022c06d400b83de06ac0348f9b15da14343ad800b0202042401e8fc302fe07c4082882f265a4c7c84a91a08203002c576835b1f364f940348061020d002e286879d1f36002c57683b8810f40ac0809026801707bc00580870c3e142a083c107213505fe0ff801d01ae044489f93e5229105968168165205505f637f86d32a6505e65879501089105ce0b9817923f203a49024179822603e48f940f1a5da4b6c07892e482eb50044504173a40247d4078920c82430484007416fad523b64a0c815e82d7416407992b882cf06e404240dd8122517406e415b8bc2056a0b2c137204903ae81380eb2049056e50985df06c5056683e80e921110516987932301e6424a09ed20d027e47d205ac0b50279050e84380e9212104f6812902d01e2409a08fd52d023d03d60a78051076903b68058681204d02d605a91f901e6481205ac105027e47ca046c0f50f7a02d42f080ed1df63fc42ef8363011a3fcc82f9043201a0ce40a1813d069d050e30f82ef027b19fc4499062811b00749ab800d0f7a3fc4449800f0bbe1784774861f2b3e023417740ed81ea02d42f0813d2356177c0a2801d01da22640078aa11dd2061488e40ed8bbe178433a826d112622640078ee927ca4afc95e92c325821f6c3c387af01d902d605a879301ea050c9ab800d0a22055e768800e828702d4007955321e64f9205ac143022202d48294143a0ae007495b413d996203d609e8157020603ac829814301e9055e09e8103028b417444c88ab20c104f607a9055003a4ad409e81438b825c4a09ed2cb1132066a07ac0f520ae040c96240f581ea044482a411f9df610b2086c6db055103268468835213501c60a2800f021a187c0d680030cca047cb288b032c26032409e85ef139e050cb0a86df0ffe01c478093e5131622546de407180e204620a2c003021a003cb0a86df0c3e047c58196130ffe0464332943d05ba0aa4038413d8f8617ac297974302ad04360078b0300061ffc7e2800f0cca262c05882f12bd64bd430f96130192)))) (q (q (ReplayFast.packedGroup 6 0x2ba020c9d128e20aa410d81d70d260684ace403f81b600fc01081c5033e46bc287963d02f900fe01081c5009a0d6c289875f0d26036c2e48239018500c6010947b038a050c02685130ebe1a4c1ad800302ba01d434c81a68043071406580030082017434b8ff100fa3bec0f6875b00fe067c4d38021006203343a78451051e07a40cd803f206d03360018efb1b5501fe020805d0d2e032c00181ed018501060658003043251d4020813b043201fc34b8172819750a40e2805d0d2e5404a388efb10161a4c0d380290115030e0cf81e6812703ac049813f01a2466204bc08b01a2025a05ed06920ce03e4835407b80f603c2027c0cf0006013c07d40b7819e000c8ec91d701d2475203dc07b01d2044c97340a987d60fb424f95cc80f74b7407c92d8809f013c074812520a9013e82980fd2569007688881fd23cd001e003902f003a013a004c1a52b4a014433085c30b7215c4385875f001205a40e0863a809f481c082921c803b00740038184803b0074a4d819f113a042c090401da42e40bc0818007240d006e3c981b30a19003e0d2870b02922bf43af850c801301440b48a17289d001e0038009001e40ba00bc1a500fa07740c581ef0195003e09f921c8013003c00b85df0bb23d9445881b10012045a00bc00f000e0694817801d242d003e8178007024a483a003cf65000e055c0d9800f0b2a068405e95a7038d001e7b280070bb247ec06180170302077c9f2807b113d005e9e0804e800f005c00d930b0306001c98b946f233a067c00f81f7113a05fa00bc01b000e3d9400b80a90302231c9f2933102220654069810c81533d9415480ef037e4cc438581110ca24cca00bd3c1002e013e77d80ef0151005e380801b000e14ac00b90950396569408693e5229607c48d240179eca005c0ce9330802f4f9405b80168037001c7b2907921361e4c00d850d0a2206fc0069357278e072c2ec81a880371e4c7b2817d034e0134289865102ad001e7b2801b20f2013c84b80cd211e001c84e81b3018704a42ec866280f706cc2ec95010302231c03d4007809e425c066908f0366013c84b80cd211e1f347b293c1000e06fc4f880a8800f4f0481f804f212e033484781890f9a3d94073850f118e14347f6800d20061d6c1e581470152039408c80072b7255a4061404f81ae1a5c0f195a5009e04320f1c0d70d1e3d940d340d78f9a3d940f18efb278202a200dd1fb00c2035c3e6820100363bec3b2401b81ae0344100932d1eca006c16392628403063408641e3817a071e0be81a7009a144c3af875b09be18ea086c01f038e04320eec1a528e217640d9870b003e071c34941d98af22bb20b7c07302dd032603081530212051c064415382a63ffa0e7c189014906e6001949282b3033c0524145828a056409280fd2609061e011808e82db041407c8ffe826f31cc09b8d2e82cb06fc0d0835a829306fc8da40bb82ca02ec09f80d723ed043e8ad810f22b104de0de81b919f904be0118d7e821f03a48ab40439e1e211402184bf03b2077207ac0f523f903de8f391eb0226478a07ad2110226487a075d0152022044c80b40b989e62ab400880b8819705b406540bb81760592065c5e10d3a4daa05fc19f014902ee90a801d23f1021e04380d7020a480a050c0032ab601e40ae409980de000c1d2875b0f7205240d781bf0a1a1884001806f019617d401c820101d6000c02d82f51be20e0c440849f046101be3dc875b0ece000c0ed845b019600e41c1806f029217d40f1971305ea0262037c45b07061ee43ad87670006116c11795b7045a032c0a485f503c65c4c097806e813337c4037c0bf01025a22025c23d064d01160e08156800b07040228005030d01160e0806f00e61a9437f81ae800b001402d81c103de028404c8043008a012c898912f226a03d409b9136809719d402591e3021e47a2025d1eb01ea4792022c1c100b6028404c804b008a02ec509863f01eb1ef410287d6817701148d88099009602ec56382ab238902ee02d8099038203d2050c00503820624050858101ed00160e08189000a073c32b9486800b011c05d87a12196001205dc1c1031249848d880bb03820624930805b23c902ee05d81c1031249841629204840b1e4400488a282633a3c0118118801f04c400741398272003a0a6c14d001d026e04d800e8407094400740b98172003a051c0a3001d032e065800e827704ec0074201a87e003a0c0c181001d069e0d3800e823b04740074135826a003a0ffca99001d07ee709800e800b001400741ad835a003a0fcd611001d07d688f800e83db181400741eb85e2003a0f4d651001d05260a4800e8387070c00741e3a756003a0f0d5e1001d077e647800e83b7597c00741d79dd2003a0e9d5e5001d0746a9c800e839f554c00741cda76e003a0e5c6cb001d071e370800e838b1b7c00741c18daa003a0dfc723001d06d630d800e8367185c00741af8e8e003a0d4c743001d06963a0800e83471c9c00741a18e4a003a0cfc6ed001d0676088933282df003c768816f276e06740a095711dd1067600787252d5205040e1416f801e18943928003033a070c0a087a9017a05ba0cec0730592019c05e419b801e384c00f417d9d76003a01ac5d10069052e374800e824f1a8401b40f78296003a06ec749001d024613b800e807b03740484029824e) (q (ReplayFast.packedGroup 6 0x130c06d8015033e007c0a581c51afa03fc01181671cd900560cf801f029607140dd81bd002a00640978084803300c40a580110016067c00f80251122009c00c8057028a07dc2658681009e003c83f40198062067c0248891112e0074008814b038a0064134973d000211d434080a9007a479200ac19f003e06ec0248027003a1dbc0cf801f02960714042802319f2122c00a4049804a0242023c03f0d024b640f9913c807f4b8c0f99142804f0094048801d01b6009c01f804389860bba01fc19f0296007c00e80250062009c0218011038a00fa021c897001600440a5819f038a05c40f9806500ae02a423a8268807f007c0de86ad0ede15b472a8e531a5218b438b827a804f067c00f801102960714356803f0376021467b817b004d00fe0188891112e00740cf801f0022052c06d81c50d5a012469c8e851d1610b4059802302f63bac49089b3042201c4b2084612ec24f5a018c025001600ae0a58172804f06ec0428cf71b1618b438c8eeb0046497a012c0cf033e002c0a58025014a02d2012c0db019e0bbc0cf801f004a06f400e814b038a224401580010d0247940f981f7221e409c01891072f620664903842d00da099c7c187eb01fd0096067801d0016052c0cf915722b203cc052900a803b002c0a5801d004a02d444880270bb622c2013c01d038a067c06d8027007e002c0a58025006602d201fc239046e0b7a019c615014500c606d878f2bb21fe43ef80a2804f009c0cf814b0016007c00e8025016a225c00880db019e0bbc02681fd2062409c81280e11122000442383c929e6282c9df84fb0c8a1e240cf801f02960714223971316e204c400387e905a9009e0a5800b003a009405a86ad23c647940798196804b067c0a58158803b067c0a58025014a009406d8043000600940cf800b0022052c0e2801d00f651dc013806303a200bc03291e5259a03a48f3402fa26644bc0749130803b000c012802f23b2002c008814b033e07140b9911128ee009c03181d1003900be012800b0022052c0cf81c502e602dca3b802700c607442658065221e03a48864027835a1d32012c025001601740d686670bd900960a5800b00ba225c09e88ab000d00762658064801f036409982ce801700940a580db033e07140058009001e00740d9801f15da037a00ec1a50ee6144c287801b8ebe16e402c400f80160694012814b01b6071400e84bf04d24d3c00d800f0b72030a007c5dd001d006e0a581c500350076005814b038a006c0cf814b0016033c01380250012071407381d1036e0074ad5801101b600bc01891af04d2037c0408135003d00c600581a50296067c0e2850f0b723b3ca488033200d00be9a7826704d64a4423a8081235e3e44500839b007a057a013c047013d002e048814b038a002c03093e48017067c0a581c5004e011c028818d0015009e0a581c5031a143a012c027004900ae067805e804f08ec11c814b038a56ac06d819f004e1dcc19a923117e9009e0cf8f5f003a052c0e288d7004e019c04e8120804f003403b81c30a1d00960a581c52b56067c7af847308fa0f9c008803d1ea1007606d81c50296063415440118296036c0cf81c5024200fc00e9597032601ac0188efb00fe01d4ad582a9005e078400888a107da0154034800d2c7a00ac78881c680230aa40d0948f13be55c400881d7004e00947e0407580fe064c035801d007e052c0158092805f052c0cf81c52b5601d2015c031032601ac00e9597007e067c06d812102960714177809b00560f54017812d21fe5d84ab893f08137052c06d80311df6064c035801d007e067c09081c5096a598c0bc842d084e235c0d583b321fe59d40d380288063064c035803f006201fc02e4031806201fe448898a8063052c0e295ab032601ac00e803f033e04840188075aafe07ac0d594250932550a035c14b017d00760cf814b003a029c00180a480d30424285812d023500760cf809b007e052c0e280a700ea000c0d5801c80c3068406e403f819e029c05e849b073e4ea401f404da21a443c0798ff8807f036c035819f03ce1dcc05e847308da11bc04d81c500ea06ac0a58159034a0484026842911220304385803f0b720472026c0bd093601ac03a80db033e1dcc14480cf014e0e7c04d80ad03ce0bbc0e281ab0296056400b8121084a563414d947903ca05840268897246227240038069220a01847f79031200a3ff47f190091ff6211c3d787db01c602ac1a5406982121fb4034404d80d6036c0cf81c50296056400b804d00fd02f603580db033e135cb0084b903cd01fe0a580b480eb036c0cf8b0b05ee079a035c0cf033e052c05280cf00d600bc0b5406b838a067c09080df25ea06aa01fc0df016a005e78d8016806300fc018404d8ee6079c21289df114100fe01f90ff03e207f407e918e807f00c405e90ff03e6405c07c90128043036c010403182a601fc8a380fd229100860e2819f0042031409081c5004200fc035804d03a200c422680cb02aa51ec064404d8042032c0aa81c506b605940e180750099002e00f924500160542018c02128f600c401f81c500d6067c00ec18d0039013602685bd0a261a643af8058803b007c014801d2051032e0e28021008206b42f640c58b8e0372035d5ab018a2714250806a81871c2c50d80c1114101fe0a9816d01a2451203ec3a502ee) (ReplayFast.packedGroup 5 0xda005c00b08b6585c10281f501321f5a005c00b0ace076a005c7bd000a3fc42d8400583820014101845b040a563c00281f90dfe070410186470d450016101800b008a074c02d81390c7a001428b81c1029d002e22d81c1045a08bc022800b0406229c46381268017070411681d5037e18bc02583028013021c816921502064812001c12307360252000c001000622740a580db033e0714004800f001a58f4005808b012e058a005c27300161882006c14b01b60034297818d0c41003e0048001000622740a581c5001e031402e400f80120004001889d02960714009817280130714004806b001e07ec0ec400f80062274007800100550026000800f0006227402e814b038a00241ad814300524804083920c801f003c0008003113622740a580db033e071400a8017055200440e38f5f0139005e00388ab01e900560dc82c900e600d4ab880dd2d9a0504a9e401182aa0102007c19f003e00260d080dd0003000c44a80010bbe22c2000c0cf000622740a5819f000201ac05a8f5f00110006067814b033e02940078003112a0004067889d0296036c0cf82ef01da04840e481050075003e0678003113a052c06d819f038a01ac05a800f034a46bc0f385130a1e08e400d400f819e07140a58003113a01ac05a95ab082e1f8a001c18d0005002e039816f2d9a0732001c00b0022052c06d819f038a007c0018017002a00640d2800f003a54b4039811f29de03dc0f9910d00020ffc223856c803b04540fb81632051006600b80150006067c00f80110296036c0e280dd0046008400e80188047007c06782ef037a06ec039811f01721784133808501fe1ec40c38cf48033037400b80150006067c00f80df003200867a881f71d7d005e0a58003033e005ca378020802b000c0cf801f0296036c0e280152ab64d5c0078023046e5d8406a400f8296036c0018efb112210b49ab955b033e007c00881c503460694bb080a10ffa003c87f4023802a037400ec0030296036caad819f003e037c2ec8032802b000c0cf801f0016052c00a809301be3cb400cc1a501b607142ec818b014605a4b3a8174802b052c00180db00e655c4a9688b08007052c012801d0016043c0188891004a00740cf801f0016052c06d81c50d5a009c02480150032008c1778003007a020c017842d026e00fcbb094ee807f122401f804303e6132c8954043a506244c2018e6c805f052c00580db05de00f40cf81c52352441c0318319088e00ba01ec0570996013a011c1c5037606f4042808f1afa33d200cc015009200c4448801d033e007c00581c50046011c00c865d0355008e06d8042802b007406d801505de))) (q (q (ReplayFast.packedGroup 3 0x2bc81b800b0019003e00081570002000c0038053016207fc154400780b6003a001c0130002055cb8980051126116402d80030016185445a88b12a0a11b423b812b015e193c3c9879514020232001c00b002600040ab80052e26016c003803911261ef43eb879501624d5c03c941b116a22c4a8280810bbe000c8c840139132003c00081572e26001c0c893e511560402008c001029d003e00081ce801b0224063400b80020622002c00103b606d4002815700190016b0b800b00b60014aad820500de5302006c00b000a016c006814f085e229a006c00b03222bb2005c14d02ae002c22d88a7027208bc116860d2a02) (ReplayFast.packedGroup 2 0xe0008003000a001c00440058016001400081cf0006003600080ba801702c4007800103660aa40df81ae800b002c058805b0072003c001800103660014a0d852f0eb627fc05d4005801e02c402d845908a6000c00080bb001606cca7885df000a178477d800d02b61d8403e8081005a18840c7400d800a)) (q (ReplayFast.packedGroup 1 0x40ab8003000a0024008400b94f602c4000815703ea000c002842f00120032003c00700131f5c0008204800f00044534005800600049f281291151) (ReplayFast.packedGroup 0 0xa7b000207d40018006800307d40c8800b14f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40544 : (runProg 6 (evenMask 217) (s40544,get4 s40544 0) p40544).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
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
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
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
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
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
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  intro h16 h20 h62 h64 h80 h84 h103 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s40544 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z2785 u126 126),Z6758,(R u1 Z3 1)⟩,⟨Z581,Z3826,(R (R Z7453 u16 16) u80 80),Z581⟩,⟨Z1374,Z4775,Z1374,Z1374⟩,⟨Z2045,Z5536,Z2045,Z2045⟩⟩,⟨⟨Z139,(R u124 Z3034 124),Z6849,Z139⟩,⟨Z908,Z4103,Z7576,Z908⟩,⟨(R (R u93 Z1499 93) u125 125),Z4931,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2209,(R Z5713 u120 120),Z2209,Z2209⟩⟩,⟨⟨(R Z323 u39 39),Z3399,Z7183,(R Z323 u39 39)⟩,⟨Z1122,Z4342,Z7735,Z1122⟩,⟨Z1751,(R Z5069 u120 120),Z1751,Z1751⟩,⟨(R u109 Z2315 109),Z6122,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z481,Z3620,Z7335,Z481⟩,⟨(R u20 Z1212 20),Z4536,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1863,Z5251,Z1863,Z1863⟩,⟨(R u49 Z2526 49),Z6394,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2844,(R (R Z6781 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z607,Z3875,(R (R Z7477 u16 16) u80 80),Z607⟩,⟨Z1403,Z4821,Z1403,Z1403⟩,⟨Z2067,Z5588,Z2067,Z2067⟩⟩,⟨⟨(R Z190 u84 84),(R (R u124 Z3100 124) u128 128),(R (R Z6886 u16 16) u80 80),(R Z190 u84 84)⟩,⟨(R Z984 u84 84),Z4152,Z7624,(R Z984 u84 84)⟩,⟨(R u93 Z1532 93),Z4970,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2235,(R Z5770 u120 120),Z2235,Z2235⟩⟩,⟨⟨Z347,Z3454,Z7210,Z347⟩,⟨Z1144,(R Z4406 u120 120),Z7773,Z1144⟩,⟨(R Z1788 u39 39),Z5118,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6202,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z503,Z3672,Z7372,Z503⟩,⟨(R Z1251 u120 120),(R Z4576 u120 120),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1925,Z5280,Z1925,Z1925⟩,⟨(R u113 Z2558 113),Z6466,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u64 Z2860 64),Z6803,(R u65 Z62 65)⟩,⟨(R Z692 u16 16),Z4008,Z7509,(R Z692 u16 16)⟩,⟨(R u20 Z1424 20),Z4850,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2151,Z5620,Z2151,Z2151⟩⟩,⟨⟨Z262,(R u64 Z3284 64),(R (R Z6944 u16 16) u80 80),Z262⟩,⟨(R u20 Z1002 20),Z4203,Z7649,(R u20 Z1002 20)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z4996,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨Z2260,Z5974,Z2260,Z2260⟩⟩,⟨⟨Z380,Z3521,Z7251,Z380⟩,⟨Z1172,(R Z4453 u120 120),Z1172,Z1172⟩,⟨Z1826,Z5150,Z1826,Z1826⟩,⟨Z2472,Z6282,Z2472,Z2472⟩⟩,⟨⟨Z531,Z3724,(R (R Z7411 u16 16) u80 80),Z531⟩,⟨Z1311,(R Z4659 u120 120),Z1311,Z1311⟩,⟨Z1962,Z5443,Z1962,Z1962⟩,⟨(R u113 Z2612 113),Z6554,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u124 Z2987 124),Z6826,(R u1 Z99 1)⟩,⟨Z750,Z4062,Z7546,Z750⟩,⟨(R u29 Z1470 29),(R Z4894 u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2177,Z5666,Z2177,Z2177⟩⟩,⟨⟨Z289,Z3351,(R (R Z7069 u16 16) u80 80),Z289⟩,⟨(R u93 Z1083 93),Z4232,Z7694,(R u93 Z1083 93)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5024,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2281,Z6046,Z2281,Z2281⟩⟩,⟨⟨Z406,Z3574,(R (R Z7302 u16 16) u80 80),Z406⟩,⟨Z1196,Z4496,Z1196,Z1196⟩,⟨Z1846,Z5217,Z1846,Z1846⟩,⟨(R u113 Z2509 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z557,Z3767,(R (R Z7432 u16 16) u80 80),Z557⟩,⟨Z1349,Z4740,Z1349,Z1349⟩,⟨(R u103 Z2010 103),Z5475,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u113 Z2719 113),Z6713,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z2810 u39 39),Z6762,(R u1 Z12 1)⟩,⟨(R Z588 u16 16),Z3847,(R (R Z7459 u16 16) u80 80),(R Z588 u16 16)⟩,⟨Z1383,Z4799,Z1383,Z1383⟩,⟨Z2049,(R Z5547 u120 120),Z2049,Z2049⟩⟩,⟨⟨(R u20 Z160 20),(R u127 Z3044 127),Z6854,(R u20 Z160 20)⟩,⟨(R Z930 u84 84),(R Z4108 u120 120),Z7583,(R Z930 u84 84)⟩,⟨(R u29 Z1503 29),Z4953,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2213,(R Z5721 u120 120),Z2213,Z2213⟩⟩,⟨⟨(R u103 Z330 103),Z3417,(R (R Z7190 u16 16) u80 80),(R u103 Z330 103)⟩,⟨Z1128,Z4350,Z7742,Z1128⟩,⟨Z1756,Z5092,Z1756,Z1756⟩,⟨(R u109 Z2326 109),Z6142,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z486,Z3637,Z7339,Z486⟩,⟨Z1216,(R Z4540 u120 120),Z1216,Z1216⟩,⟨Z1867,Z5258,Z1867,Z1867⟩,⟨(R u49 Z2530 49),Z6410,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 Z2848 64),(R (R Z6785 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z614 u80 80),Z3879,(R (R Z7486 u16 16) u80 80),(R Z614 u80 80)⟩,⟨Z1408,Z4829,Z1408,Z1408⟩,⟨(R Z2082 u120 120),Z5598,(R Z2082 u120 120),(R Z2082 u120 120)⟩⟩,⟨⟨Z194,(R (R u124 Z3104 124) u128 128),Z6904,Z194⟩,⟨(R u20 Z990 20),Z4162,Z7636,(R u20 Z990 20)⟩,⟨(R u29 Z1554 29),Z4979,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2240 u111 111),(R Z5798 u120 120),(R Z2240 u111 111),(R Z2240 u111 111)⟩⟩,⟨⟨Z357,Z3460,Z7227,Z357⟩,⟨Z1148,Z4427,Z7791,Z1148⟩,⟨(R u103 Z1798 103),Z5127,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u109 Z2360 109),Z6222,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z507,Z3689,(R (R Z7398 u16 16) u80 80),Z507⟩,⟨(R u29 Z1255 29),Z4597,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1937,(R Z5294 u120 120),Z1937,Z1937⟩,⟨(R u49 Z2577 49),Z6486,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u113 Z2921 113),Z6810,(R u65 Z66 65)⟩,⟨Z714,Z4016,Z7519,Z714⟩,⟨Z1440,Z4859,Z1440,Z1440⟩,⟨Z2158,(R Z5634 u120 120),Z2158,Z2158⟩⟩,⟨⟨Z270,Z3320,Z6954,Z270⟩,⟨(R u20 Z1006 20),Z4210,Z7654,(R u20 Z1006 20)⟩,⟨Z1606,Z5003,Z1606,Z1606⟩,⟨(R Z2268 u60 60),Z5990,(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨Z386,Z3533,Z7266,Z386⟩,⟨Z1180,Z4470,Z1180,Z1180⟩,⟨Z1830,Z5158,Z1830,Z1830⟩,⟨(R (R (R Z2485 u80 80) u111 111) u128 128),(R (R Z6298 u16 16) u80 80),(R (R (R Z2485 u80 80) u111 111) u128 128),(R (R (R Z2485 u80 80) u111 111) u128 128)⟩⟩,⟨⟨Z541,Z3732,(R (R Z7416 u16 16) u80 80),Z541⟩,⟨Z1323,(R Z4678 u120 120),Z1323,Z1323⟩,⟨Z1968,(R Z5450 u120 120),Z1968,Z1968⟩,⟨(R u113 Z2616 113),Z6574,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2999,Z6831,(R u1 Z103 1)⟩,⟨(R (R Z773 u80 80) u111 111),Z4079,Z7552,(R (R Z773 u80 80) u111 111)⟩,⟨(R u29 Z1477 29),Z4908,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2183,Z5675,Z2183,Z2183⟩⟩,⟨⟨Z293,Z3359,(R (R Z7075 u16 16) u80 80),Z293⟩,⟨Z1098,(R Z4238 u120 120),Z7700,Z1098⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5038 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u124 Z2285 124),Z6062,(R u124 Z2285 124),(R u124 Z2285 124)⟩⟩,⟨⟨(R u65 Z441 65),Z3579,Z7309,(R u65 Z441 65)⟩,⟨Z1200,Z4515,Z1200,Z1200⟩,⟨Z1851,Z5229,Z1851,Z1851⟩,⟨(R u113 Z2513 113),(R (R Z6338 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z562,Z3794,(R (R Z7437 u16 16) u80 80),Z562⟩,⟨Z1355,Z4745,Z1355,Z1355⟩,⟨(R u103 Z2019 103),(R Z5490 u120 120),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2737,Z6723,Z2737,Z2737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u103 Z2829 103),Z6769,(R u65 Z21 65)⟩,⟨Z593,Z3855,(R (R Z7465 u16 16) u80 80),Z593⟩,⟨Z1388,Z4807,Z1388,Z1388⟩,⟨(R Z2053 u39 39),(R Z5555 u120 120),(R Z2053 u39 39),(R Z2053 u39 39)⟩⟩,⟨⟨Z174,(R u124 Z3086 124),Z6860,Z174⟩,⟨Z934,Z4138,Z7600,Z934⟩,⟨(R u62 (R u29 Z1507 29) 62),Z4957,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2218,Z5738,Z2218,Z2218⟩⟩,⟨⟨Z334,Z3432,(R (R Z7194 u16 16) u80 80),Z334⟩,⟨Z1135,Z4370,Z7748,Z1135⟩,⟨Z1761,Z5097,Z1761,Z1761⟩,⟨(R u45 Z2331 45),Z6170,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z492,Z3644,Z7345,Z492⟩,⟨Z1221,Z4562,Z1221,Z1221⟩,⟨Z1871,Z5263,Z1871,Z1871⟩,⟨(R u113 Z2550 113),Z6426,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2852,(R (R Z6790 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z618,Z3979,Z7495,Z618⟩,⟨Z1412,(R Z4834 u120 120),Z1412,Z1412⟩,⟨(R u109 Z2115 109),(R Z5604 u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩⟩,⟨⟨(R u65 Z227 65),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R Z6932 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R u20 Z994 20),Z4167,Z7640,(R u20 Z994 20)⟩,⟨(R u29 Z1565 29),Z4984,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2244,(R Z5839 u120 120),Z2244,Z2244⟩⟩,⟨⟨Z365,Z3465,Z7239,Z365⟩,⟨Z1155,Z4442,Z7803,Z1155⟩,⟨Z1818,Z5133,Z1818,Z1818⟩,⟨(R u45 Z2383 45),Z6242,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z511,Z3708,(R (R Z7402 u16 16) u80 80),Z511⟩,⟨(R u93 Z1287 93),(R Z4606 u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1946,Z5420,Z1946,Z1946⟩,⟨(R u49 Z2587 49),Z6506,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z2942 u125 125),Z6818,(R u65 Z70 65)⟩,⟨(R Z721 u80 80),Z4032,Z7526,(R Z721 u80 80)⟩,⟨(R u124 Z1446 124),(R Z4864 u120 120),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2164,Z5653,Z2164,Z2164⟩⟩,⟨⟨Z281,Z3325,Z6974,Z281⟩,⟨Z1042,Z4216,Z7668,Z1042⟩,⟨Z1643,(R Z5008 u120 120),Z1643,Z1643⟩,⟨Z2273,Z6006,Z2273,Z2273⟩⟩,⟨⟨Z395,Z3540,(R (R Z7294 u16 16) u80 80),Z395⟩,⟨Z1184,Z4479,Z1184,Z1184⟩,⟨Z1834,Z5173,Z1834,Z1834⟩,⟨(R u49 Z2494 49),(R (R Z6306 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z545,Z3738,(R (R Z7421 u16 16) u80 80),Z545⟩,⟨Z1330,(R Z4695 u120 120),Z1330,Z1330⟩,⟨Z1973,Z5459,Z1973,Z1973⟩,⟨(R Z2649 u60 60),Z6610,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3025 u63 63),Z6839,(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4084,Z7567,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1486 93),Z4912,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2187,(R Z5689 u120 120),Z2187,Z2187⟩⟩,⟨⟨Z297,Z3378,Z7086,Z297⟩,⟨Z1108,Z4316,Z7709,Z1108⟩,⟨Z1723,Z5058,Z1723,Z1723⟩,⟨Z2290,Z6078,Z2290,Z2290⟩⟩,⟨⟨Z459,Z3594,Z7316,Z459⟩,⟨Z1204,Z4525,Z1204,Z1204⟩,⟨Z1855,Z5237,Z1855,Z1855⟩,⟨(R u113 Z2517 113),Z6358,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z567,Z3810,(R (R Z7442 u16 16) u80 80),Z567⟩,⟨Z1359,Z4755,Z1359,Z1359⟩,⟨(R (R u103 Z2027 103) u111 111),Z5516,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u62 Z2754 62),(R (R Z6733 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 (R u103 Z2833 103) 127),Z6774,(R u65 Z25 65)⟩,⟨Z600,Z3866,(R (R Z7471 u16 16) u80 80),Z600⟩,⟨Z1395,Z4815,Z1395,Z1395⟩,⟨(R u103 Z2060 103),Z5572,(R u103 Z2060 103),(R u103 Z2060 103)⟩⟩,⟨⟨Z182,(R u124 Z3093 124),Z6866,Z182⟩,⟨Z962,Z4146,Z7609,Z962⟩,⟨(R u93 Z1527 93),(R Z4962 u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2225,Z5756,Z2225,Z2225⟩⟩,⟨⟨(R u103 Z342 103),Z3437,(R (R Z7199 u16 16) u80 80),(R u103 Z342 103)⟩,⟨Z1139,Z4384,Z7763,Z1139⟩,⟨Z1773,Z5110,Z1773,Z1773⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6186,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z499,Z3651,Z7354,Z499⟩,⟨Z1241,Z4568,Z1241,Z1241⟩,⟨(R u109 Z1906 109),Z5272,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2554 113),Z6450,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z2856,Z6795,(R u1 Z42 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4003,Z7503,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1416,Z4843,Z1416,Z1416⟩,⟨(R u109 Z2128 109),Z5612,(R u109 Z2128 109),(R u109 Z2128 109)⟩⟩,⟨⟨Z249,(R u127 (R (R Z3263 u111 111) u125 125) 127),(R (R Z6936 u16 16) u80 80),Z249⟩,⟨(R u20 Z998 20),(R Z4175 u120 120),Z7645,(R u20 Z998 20)⟩,⟨(R u93 Z1582 93),Z4991,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2251,Z5958,Z2251,Z2251⟩⟩,⟨⟨(R Z374 u16 16),Z3496,Z7243,(R Z374 u16 16)⟩,⟨Z1167,Z4449,Z1167,Z1167⟩,⟨Z1822,Z5142,Z1822,Z1822⟩,⟨Z2440,Z6258,Z2440,Z2440⟩⟩,⟨⟨Z518,Z3716,(R (R Z7406 u16 16) u80 80),Z518⟩,⟨Z1304,Z4651,Z1304,Z1304⟩,⟨Z1951,Z5434,Z1951,Z1951⟩,⟨(R u113 Z2602 113),Z6538,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u124 Z2975 124),Z6822,(R u1 Z89 1)⟩,⟨(R Z745 u16 16),Z4050,Z7532,(R Z745 u16 16)⟩,⟨(R u124 Z1455 124),Z4883,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2171,Z5658,Z2171,Z2171⟩⟩,⟨⟨Z285,Z3333,Z7017,Z285⟩,⟨(R u93 Z1070 93),Z4227,Z7688,(R u93 Z1070 93)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5016,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2277,Z6022,Z2277,Z2277⟩⟩,⟨⟨Z402,Z3566,(R (R Z7298 u16 16) u80 80),Z402⟩,⟨Z1191,Z4490,Z1191,Z1191⟩,⟨Z1838,Z5211,Z1838,Z1838⟩,⟨(R u49 Z2505 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z550,Z3759,(R (R Z7426 u16 16) u80 80),Z550⟩,⟨Z1341,Z4736,Z1341,Z1341⟩,⟨(R u103 Z2004 103),Z5467,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2681,Z6654,Z2681,Z2681⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u127 (R u124 Z3030 124) 127),Z6843,(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4095,Z7572,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1491 93),Z4926,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2196,Z5708,Z2196,Z2196⟩⟩,⟨⟨Z308,Z3392,Z7132,Z308⟩,⟨Z1117,Z4332,Z7724,Z1117⟩,⟨Z1736,Z5064,Z1736,Z1736⟩,⟨(R u45 Z2306 45),Z6094,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z471,Z3614,Z7325,Z471⟩,⟨(R u20 Z1208 20),Z4531,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1859,(R Z5243 u120 120),Z1859,Z1859⟩,⟨Z2522,Z6378,Z2522,Z2522⟩⟩,⟨⟨Z574,Z3817,(R (R Z7447 u16 16) u80 80),Z574⟩,⟨Z1365,Z4761,Z1365,Z1365⟩,⟨Z2041,Z5527,Z2041,Z2041⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z6749 u16 16) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z2786 u120 120) u126 126),Z6759,(R u1 Z4 1)⟩,⟨Z585,Z3829,(R (R Z7454 u16 16) u80 80),Z585⟩,⟨Z1380,Z4777,Z1380,Z1380⟩,⟨Z2046,Z5537,Z2046,Z2046⟩⟩,⟨⟨Z141,(R u124 Z3035 124),Z6850,Z141⟩,⟨Z926,Z4104,Z7578,Z926⟩,⟨Z1500,Z4932,Z1500,Z1500⟩,⟨Z2210,Z5718,Z2210,Z2210⟩⟩,⟨⟨(R Z325 u39 39),Z3412,Z7185,(R Z325 u39 39)⟩,⟨Z1124,Z4345,Z7738,Z1124⟩,⟨Z1752,Z5089,Z1752,Z1752⟩,⟨(R u109 Z2317 109),Z6126,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z482,Z3632,Z7336,Z482⟩,⟨(R u20 Z1213 20),(R Z4537 u120 120),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1864,Z5252,Z1864,Z1864⟩,⟨(R u49 Z2527 49),Z6401,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u64 Z2845 64),(R (R Z6782 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z611,Z3876,(R (R Z7480 u16 16) u80 80),Z611⟩,⟨Z1404,(R Z4822 u120 120),Z1404,Z1404⟩,⟨Z2069,Z5589,Z2069,Z2069⟩⟩,⟨⟨(R Z191 u84 84),(R (R u124 Z3101 124) u128 128),Z6889,(R Z191 u84 84)⟩,⟨(R Z985 u84 84),Z4154,Z7627,(R Z985 u84 84)⟩,⟨(R u93 Z1534 93),Z4973,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2236 u111 111),Z5774,(R Z2236 u111 111),(R Z2236 u111 111)⟩⟩,⟨⟨Z353,Z3455,Z7212,Z353⟩,⟨Z1145,(R Z4408 u120 120),Z7774,Z1145⟩,⟨Z1789,Z5121,Z1789,Z1789⟩,⟨(R u109 Z2356 109),Z6206,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z504,Z3674,Z7378,Z504⟩,⟨(R (R Z1252 u84 84) u120 120),Z4594,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z1930,(R Z5281 u120 120),Z1930,Z1930⟩,⟨Z2574,Z6470,Z2574,Z2574⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2863,Z6806,(R u65 Z63 65)⟩,⟨(R Z694 u16 16),Z4011,Z7510,(R Z694 u16 16)⟩,⟨Z1425,Z4853,Z1425,Z1425⟩,⟨Z2152,(R Z5621 u120 120),Z2152,Z2152⟩⟩,⟨⟨Z263,Z3317,Z6949,Z263⟩,⟨(R u20 Z1003 20),Z4206,Z7650,(R u20 Z1003 20)⟩,⟨(R u93 Z1593 93),Z4997,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2263 u60 60),Z5978,(R Z2263 u60 60),(R Z2263 u60 60)⟩⟩,⟨⟨Z382,Z3527,Z7255,Z382⟩,⟨Z1173,(R Z4454 u120 120),Z1173,Z1173⟩,⟨Z1827,Z5151,Z1827,Z1827⟩,⟨(R (R Z2482 u111 111) u128 128),Z6286,(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩⟩,⟨⟨Z536,Z3726,(R (R Z7412 u16 16) u80 80),Z536⟩,⟨Z1315,(R Z4660 u120 120),Z1315,Z1315⟩,⟨Z1963,Z5444,Z1963,Z1963⟩,⟨(R u113 Z2613 113),Z6558,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u124 Z2988 124),Z6827,(R u1 Z100 1)⟩,⟨Z767,Z4070,Z7547,Z767⟩,⟨(R u29 Z1473 29),Z4904,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2179,Z5667,Z2179,Z2179⟩⟩,⟨⟨Z290,Z3352,(R (R Z7070 u16 16) u80 80),Z290⟩,⟨Z1091,Z4234,Z7695,Z1091⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5025 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u124 Z2282 124),Z6050,(R u124 Z2282 124),(R u124 Z2282 124)⟩⟩,⟨⟨(R u1 Z408 1),Z3575,(R (R Z7304 u16 16) u80 80),(R u1 Z408 1)⟩,⟨Z1197,(R Z4498 u120 120),Z1197,Z1197⟩,⟨Z1847,(R Z5218 u120 120),Z1847,Z1847⟩,⟨(R u113 Z2510 113),(R (R Z6329 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z559,Z3771,(R (R Z7434 u16 16) u80 80),Z559⟩,⟨Z1350,Z4741,Z1350,Z1350⟩,⟨(R u103 Z2013 103),Z5476,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u113 Z2720 113),Z6714,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z2813 u39 39) u63 63),(R (R Z6764 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z589,Z3848,(R (R Z7461 u16 16) u80 80),Z589⟩,⟨Z1384,Z4802,Z1384,Z1384⟩,⟨Z2050,Z5552,Z2050,Z2050⟩⟩,⟨⟨(R u20 Z161 20),(R u124 Z3080 124),Z6856,(R u20 Z161 20)⟩,⟨(R Z931 u84 84),Z4123,Z7591,(R Z931 u84 84)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z4954,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2214,Z5732,Z2214,Z2214⟩⟩,⟨⟨Z331,Z3422,(R (R Z7191 u16 16) u80 80),Z331⟩,⟨Z1132,Z4352,Z7743,Z1132⟩,⟨Z1757,Z5093,Z1757,Z1757⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z6146,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨Z488,Z3639,Z7340,Z488⟩,⟨(R u20 Z1218 20),Z4553,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1868,Z5259,Z1868,Z1868⟩,⟨(R u49 Z2531 49),Z6414,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩⟩,⟨⟨⟨Z35,(R u64 Z2849 64),(R (R Z6786 u16 16) u80 80),Z35⟩,⟨Z615,Z3881,Z7489,Z615⟩,⟨Z1409,Z4831,Z1409,Z1409⟩,⟨Z2083,Z5601,Z2083,Z2083⟩⟩,⟨⟨(R u1 Z195 1),(R u64 (R u62 Z3169 62) 64),Z6918,(R u1 Z195 1)⟩,⟨(R u20 Z991 20),Z4163,Z7637,(R u20 Z991 20)⟩,⟨(R u29 Z1555 29),Z4980,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2241 u111 111),Z5802,(R Z2241 u111 111),(R Z2241 u111 111)⟩⟩,⟨⟨Z359,Z3462,Z7228,Z359⟩,⟨Z1149,Z4430,Z7797,Z1149⟩,⟨(R u103 Z1808 103),Z5128,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u109 Z2362 109),Z6226,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z508,Z3690,(R (R Z7399 u16 16) u80 80),Z508⟩,⟨(R u29 Z1266 29),Z4599,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1940,Z5298,Z1940,Z1940⟩,⟨(R u49 Z2578 49),Z6494,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u113 Z2927 113),Z6812,(R u65 Z67 65)⟩,⟨(R Z718 u80 80),Z4022,Z7522,(R Z718 u80 80)⟩,⟨Z1442,Z4861,Z1442,Z1442⟩,⟨Z2159,Z5638,Z2159,Z2159⟩⟩,⟨⟨Z275,Z3321,Z6956,Z275⟩,⟨(R u20 Z1007 20),Z4211,Z7655,(R u20 Z1007 20)⟩,⟨(R u64 Z1624 64),Z5005,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2269,Z5994,Z2269,Z2269⟩⟩,⟨⟨Z389,Z3536,Z7278,Z389⟩,⟨Z1181,Z4471,Z1181,Z1181⟩,⟨Z1831,Z5159,Z1831,Z1831⟩,⟨(R (R (R Z2486 u80 80) u111 111) u128 128),(R (R Z6301 u16 16) u80 80),(R (R (R Z2486 u80 80) u111 111) u128 128),(R (R (R Z2486 u80 80) u111 111) u128 128)⟩⟩,⟨⟨Z542,Z3733,(R (R Z7417 u16 16) u80 80),Z542⟩,⟨Z1327,(R Z4679 u120 120),Z1327,Z1327⟩,⟨Z1969,Z5454,Z1969,Z1969⟩,⟨(R u113 Z2617 113),Z6578,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3019,Z6833,(R u1 Z104 1)⟩,⟨(R (R Z774 u80 80) u111 111),Z4080,Z7553,(R (R Z774 u80 80) u111 111)⟩,⟨(R (R u29 Z1483 29) u61 61),Z4909,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2184,(R Z5676 u120 120),Z2184,Z2184⟩⟩,⟨⟨Z294,Z3372,(R (R Z7076 u16 16) u80 80),Z294⟩,⟨Z1099,(R Z4239 u120 120),Z7702,Z1099⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5042,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2286,Z6066,Z2286,Z2286⟩⟩,⟨⟨(R u65 Z446 65),Z3589,Z7310,(R u65 Z446 65)⟩,⟨Z1201,Z4516,Z1201,Z1201⟩,⟨Z1852,Z5230,Z1852,Z1852⟩,⟨(R u113 Z2514 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z563,Z3795,(R (R Z7438 u16 16) u80 80),Z563⟩,⟨Z1356,Z4746,Z1356,Z1356⟩,⟨(R u103 Z2022 103),Z5494,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u62 Z2748 62),Z6725,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 (R u103 Z2830 103) 127),Z6770,(R u65 Z22 65)⟩,⟨Z594,Z3856,(R (R Z7466 u16 16) u80 80),Z594⟩,⟨Z1389,Z4808,Z1389,Z1389⟩,⟨(R Z2055 u39 39),Z5566,(R Z2055 u39 39),(R Z2055 u39 39)⟩⟩,⟨⟨Z176,(R u124 Z3087 124),Z6861,Z176⟩,⟨Z936,Z4139,Z7602,Z936⟩,⟨(R u29 Z1508 29),Z4959,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2219,(R Z5739 u120 120),Z2219,Z2219⟩⟩,⟨⟨(R u103 Z335 103),Z3433,(R (R Z7195 u16 16) u80 80),(R u103 Z335 103)⟩,⟨Z1136,Z4376,Z7749,Z1136⟩,⟨Z1762,(R Z5098 u120 120),Z1762,Z1762⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6174 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z496,Z3645,Z7348,Z496⟩,⟨Z1229,Z4563,Z1229,Z1229⟩,⟨(R u45 Z1880 45),(R Z5264 u120 120),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2551 113),Z6430,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2853,(R (R Z6791 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z3990,Z7496,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1413,Z4838,Z1413,Z1413⟩,⟨(R u109 Z2116 109),Z5608,(R u109 Z2116 109),(R u109 Z2116 109)⟩⟩,⟨⟨(R u65 Z232 65),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R Z6933 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R u20 Z995 20),Z4168,Z7641,(R u20 Z995 20)⟩,⟨(R u29 Z1567 29),Z4985,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2246,(R Z5843 u120 120),Z2246,Z2246⟩⟩,⟨⟨Z366,Z3467,Z7240,Z366⟩,⟨Z1158,Z4443,Z7818,Z1158⟩,⟨Z1819,(R Z5134 u120 120),Z1819,Z1819⟩,⟨(R u45 Z2386 45),Z6246,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z512,Z3710,(R (R Z7403 u16 16) u80 80),Z512⟩,⟨(R u93 Z1292 93),(R Z4607 u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1947,Z5426,Z1947,Z1947⟩,⟨(R u49 Z2589 49),Z6510,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2946,Z6819,(R u65 Z71 65)⟩,⟨Z722,(R Z4034 u120 120),Z7527,Z722⟩,⟨(R u124 Z1449 124),Z4869,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2165,Z5654,Z2165,Z2165⟩⟩,⟨⟨Z282,Z3326,Z6987,Z282⟩,⟨(R u29 Z1044 29),Z4218,Z7670,(R u29 Z1044 29)⟩,⟨(R Z1653 u80 80),Z5012,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u124 Z2274 124),Z6010,(R u124 Z2274 124),(R u124 Z2274 124)⟩⟩,⟨⟨Z398,Z3542,(R (R Z7295 u16 16) u80 80),Z398⟩,⟨Z1186,Z4486,Z1186,Z1186⟩,⟨Z1835,(R Z5174 u120 120),Z1835,Z1835⟩,⟨(R u49 Z2496 49),(R (R Z6309 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z546,Z3741,(R (R Z7423 u16 16) u80 80),Z546⟩,⟨Z1333,(R Z4696 u120 120),Z1333,Z1333⟩,⟨Z1974,(R Z5460 u120 120),Z1974,Z1974⟩,⟨(R u124 Z2662 124),Z6630,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u127 (R u124 Z3026 124) 127),Z6840,(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4086,Z7568,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1487 93),Z4915,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2188,Z5693,Z2188,Z2188⟩⟩,⟨⟨Z298,Z3382,Z7089,Z298⟩,⟨Z1111,Z4318,Z7713,Z1111⟩,⟨Z1733,Z5060,Z1733,Z1733⟩,⟨(R u45 Z2298 45),Z6082,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z460,Z3595,Z7320,Z460⟩,⟨Z1205,Z4526,Z1205,Z1205⟩,⟨Z1856,Z5240,Z1856,Z1856⟩,⟨(R u113 Z2518 113),Z6362,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z568,Z3811,(R (R Z7444 u16 16) u80 80),Z568⟩,⟨Z1360,Z4756,Z1360,Z1360⟩,⟨(R (R u103 Z2028 103) u111 111),(R Z5517 u120 120),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨Z2757,Z6736,Z2757,Z2757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2841,Z6776,(R u65 Z26 65)⟩,⟨Z601,Z3868,(R (R Z7472 u16 16) u80 80),Z601⟩,⟨Z1396,Z4816,Z1396,Z1396⟩,⟨(R u103 Z2061 103),(R Z5573 u120 120),(R u103 Z2061 103),(R u103 Z2061 103)⟩⟩,⟨⟨Z185,(R u124 Z3094 124),Z6869,Z185⟩,⟨Z979,Z4147,Z7613,Z979⟩,⟨(R u93 Z1528 93),Z4966,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2229,(R Z5757 u120 120),Z2229,Z2229⟩⟩,⟨⟨(R u103 Z344 103),Z3439,(R (R Z7200 u16 16) u80 80),(R u103 Z344 103)⟩,⟨Z1140,Z4400,Z7769,Z1140⟩,⟨Z1774,(R Z5111 u120 120),Z1774,Z1774⟩,⟨(R u45 Z2336 45),Z6190,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z500,Z3653,Z7356,Z500⟩,⟨(R Z1248 u84 84),Z4572,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5273 u120 120),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2555 113),Z6454,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u64 Z2857 64),Z6796,(R u1 Z43 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4004,Z7505,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u20 Z1418 20),Z4844,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2133,(R Z5613 u120 120),Z2133,Z2133⟩⟩,⟨⟨Z255,(R u64 (R u62 Z3278 62) 64),(R (R Z6938 u16 16) u80 80),Z255⟩,⟨(R u20 Z999 20),(R Z4176 u120 120),Z7646,(R u20 Z999 20)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z4992,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨Z2253,Z5962,Z2253,Z2253⟩⟩,⟨⟨(R Z377 u16 16),Z3500,Z7245,(R Z377 u16 16)⟩,⟨Z1169,Z4450,Z1169,Z1169⟩,⟨Z1823,Z5143,Z1823,Z1823⟩,⟨(R u64 Z2441 64),Z6266,(R u64 Z2441 64),(R u64 Z2441 64)⟩⟩,⟨⟨Z519,Z3718,(R (R Z7407 u16 16) u80 80),Z519⟩,⟨Z1307,Z4652,Z1307,Z1307⟩,⟨Z1954,Z5436,Z1954,Z1954⟩,⟨(R u113 Z2603 113),Z6542,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u124 Z2976 124),Z6823,(R u1 Z90 1)⟩,⟨(R Z746 u16 16),Z4051,Z7533,(R Z746 u16 16)⟩,⟨(R u124 Z1458 124),(R Z4885 u120 120),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2173,(R Z5659 u120 120),Z2173,Z2173⟩⟩,⟨⟨Z286,Z3335,(R (R Z7053 u16 16) u80 80),Z286⟩,⟨(R u93 Z1076 93),Z4229,Z7689,(R u93 Z1076 93)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5017 u120 120),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u124 Z2278 124),Z6034,(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨(R Z403 u80 80),Z3569,(R (R Z7299 u16 16) u80 80),(R Z403 u80 80)⟩,⟨Z1192,Z4491,Z1192,Z1192⟩,⟨Z1839,Z5213,Z1839,Z1839⟩,⟨(R u113 Z2506 113),(R (R Z6318 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z551,Z3760,(R (R Z7427 u16 16) u80 80),Z551⟩,⟨Z1344,Z4737,Z1344,Z1344⟩,⟨(R u103 Z2006 103),Z5468,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u49 Z2682 49),Z6658,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u127 (R u124 Z3031 124) 127),Z6845,(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4096,Z7573,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1493 93),Z4927,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2197,Z5710,Z2197,Z2197⟩⟩,⟨⟨Z314,Z3393,(R (R Z7173 u16 16) u80 80),Z314⟩,⟨Z1118,Z4333,Z7727,Z1118⟩,⟨Z1737,Z5066,Z1737,Z1737⟩,⟨(R u45 Z2308 45),Z6102,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z472,Z3615,Z7327,Z472⟩,⟨Z1209,Z4532,Z1209,Z1209⟩,⟨Z1860,Z5247,Z1860,Z1860⟩,⟨(R u49 Z2523 49),Z6382,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z575,Z3818,(R (R Z7448 u16 16) u80 80),Z575⟩,⟨Z1368,Z4762,Z1368,Z1368⟩,⟨Z2042,(R Z5528 u120 120),Z2042,Z2042⟩,⟨(R (R Z2782 u120 120) u126 126),Z6754,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2787,Z6760,(R u1 Z5 1)⟩,⟨(R Z586 u16 16),Z3830,(R (R Z7455 u16 16) u80 80),(R Z586 u16 16)⟩,⟨Z1381,Z4779,Z1381,Z1381⟩,⟨Z2047,(R Z5538 u120 120),Z2047,Z2047⟩⟩,⟨⟨(R u20 Z158 20),(R u127 Z3038 127),Z6851,(R u20 Z158 20)⟩,⟨Z927,(R Z4106 u120 120),Z7580,Z927⟩,⟨(R u29 Z1501 29),(R Z4933 u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2211,Z5719,Z2211,Z2211⟩⟩,⟨⟨Z328,Z3413,(R (R Z7188 u16 16) u80 80),Z328⟩,⟨Z1125,Z4347,Z7739,Z1125⟩,⟨Z1754,Z5090,Z1754,Z1754⟩,⟨(R u109 Z2322 109),Z6130,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z483,Z3633,Z7337,Z483⟩,⟨(R u20 Z1214 20),(R Z4538 u120 120),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z1865,Z5253,Z1865,Z1865⟩,⟨(R u49 Z2528 49),Z6402,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2846,(R (R Z6783 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z612 u80 80),Z3877,(R (R Z7481 u16 16) u80 80),(R Z612 u80 80)⟩,⟨Z1406,Z4827,Z1406,Z1406⟩,⟨Z2071,Z5593,Z2071,Z2071⟩⟩,⟨⟨(R Z192 u84 84),(R u124 Z3102 124),Z6893,(R Z192 u84 84)⟩,⟨(R Z986 u84 84),Z4155,Z7633,(R Z986 u84 84)⟩,⟨(R Z1552 u126 126),Z4974,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R Z2237 u111 111),(R Z5775 u120 120),(R Z2237 u111 111),(R Z2237 u111 111)⟩⟩,⟨⟨Z354,Z3456,Z7213,Z354⟩,⟨Z1146,Z4422,Z7776,Z1146⟩,⟨(R Z1791 u39 39),Z5122,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u109 Z2357 109),Z6210,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z505,Z3675,Z7383,Z505⟩,⟨(R (R Z1253 u84 84) u120 120),Z4595,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z1934,Z5292,Z1934,Z1934⟩,⟨Z2575,Z6474,Z2575,Z2575⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2893,Z6807,(R u65 Z64 65)⟩,⟨(R Z695 u16 16),Z4012,Z7516,(R Z695 u16 16)⟩,⟨(R u20 Z1427 20),Z4854,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2156,Z5632,Z2156,Z2156⟩⟩,⟨⟨Z267,Z3318,Z6952,Z267⟩,⟨(R u20 Z1004 20),Z4207,Z7652,(R u20 Z1004 20)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z4998 u120 120),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R Z2266 u60 60),Z5982,(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨Z383,Z3528,Z7257,Z383⟩,⟨Z1175,(R Z4455 u120 120),Z1175,Z1175⟩,⟨Z1828,Z5152,Z1828,Z1828⟩,⟨(R (R Z2483 u80 80) u111 111),(R (R Z6293 u16 16) u80 80),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨Z538,Z3729,(R (R Z7414 u16 16) u80 80),Z538⟩,⟨Z1321,Z4675,Z1321,Z1321⟩,⟨Z1966,Z5445,Z1966,Z1966⟩,⟨(R u113 Z2614 113),Z6562,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2992,Z6829,(R u1 Z101 1)⟩,⟨(R Z771 u80 80),Z4074,Z7549,(R Z771 u80 80)⟩,⟨(R u29 Z1474 29),Z4906,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2180,(R Z5668 u120 120),Z2180,Z2180⟩⟩,⟨⟨Z291,Z3353,(R (R Z7071 u16 16) u80 80),Z291⟩,⟨Z1095,Z4235,Z7697,Z1095⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5036,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2283,Z6054,Z2283,Z2283⟩⟩,⟨⟨(R u65 Z434 65),Z3577,(R (R Z7305 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1198,(R Z4499 u120 120),Z1198,Z1198⟩,⟨Z1848,Z5226,Z1848,Z1848⟩,⟨(R u113 Z2511 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z560,Z3773,(R (R Z7435 u16 16) u80 80),Z560⟩,⟨Z1353,Z4742,Z1353,Z1353⟩,⟨(R u103 Z2015 103),(R Z5477 u120 120),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2731 u125 125),(R (R Z6716 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 (R u103 Z2827 103) 127),Z6767,(R u65 Z19 65)⟩,⟨(R Z590 u16 16),Z3852,(R (R Z7462 u16 16) u80 80),(R Z590 u16 16)⟩,⟨Z1385,Z4803,Z1385,Z1385⟩,⟨(R Z2051 u39 39),Z5553,(R Z2051 u39 39),(R Z2051 u39 39)⟩⟩,⟨⟨Z163,(R u124 Z3081 124),Z6857,Z163⟩,⟨(R Z932 u84 84),Z4124,Z7592,(R Z932 u84 84)⟩,⟨(R u29 Z1505 29),Z4955,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2215,Z5733,Z2215,Z2215⟩⟩,⟨⟨Z332,Z3427,(R (R Z7192 u16 16) u80 80),Z332⟩,⟨Z1133,(R Z4354 u120 120),Z7745,Z1133⟩,⟨Z1759,Z5095,Z1759,Z1759⟩,⟨Z2329,Z6154,Z2329,Z2329⟩⟩,⟨⟨Z489,Z3641,Z7341,Z489⟩,⟨(R u20 Z1219 20),Z4555,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z1869,Z5261,Z1869,Z1869⟩,⟨(R u49 Z2532 49),Z6418,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2850,(R (R Z6787 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z616 u80 80),Z3974,Z7490,(R Z616 u80 80)⟩,⟨Z1410,Z4832,Z1410,Z1410⟩,⟨(R u45 Z2084 45),Z5602,(R u45 Z2084 45),(R u45 Z2084 45)⟩⟩,⟨⟨(R u1 Z207 1),(R u62 (R Z3183 u61 61) 62),Z6919,(R u1 Z207 1)⟩,⟨(R u20 Z992 20),Z4164,Z7638,(R u20 Z992 20)⟩,⟨(R u29 Z1556 29),Z4981,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2242,(R Z5803 u120 120),Z2242,Z2242⟩⟩,⟨⟨Z360,Z3463,Z7231,Z360⟩,⟨Z1151,Z4431,Z7798,Z1151⟩,⟨(R u103 Z1809 103),Z5129,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u109 Z2364 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z509,Z3691,(R (R Z7400 u16 16) u80 80),Z509⟩,⟨(R u93 Z1281 93),Z4603,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1943,(R Z5299 u120 120),Z1943,Z1943⟩,⟨(R u49 Z2579 49),Z6498,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u113 Z2933 113),Z6813,(R u65 Z68 65)⟩,⟨(R Z719 u80 80),Z4030,Z7524,(R Z719 u80 80)⟩,⟨(R u124 Z1443 124),Z4862,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2160,(R Z5639 u120 120),Z2160,Z2160⟩⟩,⟨⟨Z276,Z3323,Z6957,Z276⟩,⟨(R u20 Z1008 20),Z4213,Z7657,(R u20 Z1008 20)⟩,⟨(R Z1627 u16 16),Z5006,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u124 Z2271 124),Z5998,(R u124 Z2271 124),(R u124 Z2271 124)⟩⟩,⟨⟨Z391,Z3538,Z7290,Z391⟩,⟨Z1182,Z4472,Z1182,Z1182⟩,⟨Z1832,(R Z5161 u120 120),Z1832,Z1832⟩,⟨(R u49 Z2490 49),(R (R Z6302 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z543,Z3735,(R (R Z7418 u16 16) u80 80),Z543⟩,⟨Z1328,(R Z4680 u120 120),Z1328,Z1328⟩,⟨Z1971,Z5455,Z1971,Z1971⟩,⟨Z2628,Z6586,Z2628,Z2628⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3020 u60 60) u63 63),Z6834,(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4082,Z7555,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1484 93),Z4910,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2185,Z5687,Z2185,Z2185⟩⟩,⟨⟨Z295,Z3373,(R (R Z7080 u16 16) u80 80),Z295⟩,⟨Z1102,(R Z4240 u120 120),Z7706,Z1102⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5043 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u124 Z2287 124),Z6070,(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨(R u65 Z447 65),Z3591,Z7314,(R u65 Z447 65)⟩,⟨(R u20 Z1202 20),Z4518,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1853,(R Z5231 u120 120),Z1853,Z1853⟩,⟨(R u113 Z2515 113),Z6350,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z564,Z3797,(R (R Z7439 u16 16) u80 80),Z564⟩,⟨Z1357,(R Z4747 u120 120),Z1357,Z1357⟩,⟨(R (R u103 Z2024 103) u111 111),(R Z5495 u120 120),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R u62 Z2749 62),Z6726,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z2831 127),Z6771,(R u65 Z23 65)⟩,⟨Z595,Z3857,(R (R Z7468 u16 16) u80 80),Z595⟩,⟨Z1391,(R Z4809 u120 120),Z1391,Z1391⟩,⟨(R u103 Z2057 103),Z5567,(R u103 Z2057 103),(R u103 Z2057 103)⟩⟩,⟨⟨Z178,(R u124 Z3088 124),Z6863,Z178⟩,⟨(R u20 Z941 20),Z4143,Z7606,(R u20 Z941 20)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z4960,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2223,(R Z5743 u120 120),Z2223,Z2223⟩⟩,⟨⟨(R u103 Z336 103),Z3434,(R (R Z7196 u16 16) u80 80),(R u103 Z336 103)⟩,⟨Z1137,Z4378,Z7751,Z1137⟩,⟨Z1763,Z5106,Z1763,Z1763⟩,⟨(R u45 Z2333 45),Z6178,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z497,Z3647,Z7349,Z497⟩,⟨Z1230,Z4564,Z1230,Z1230⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5270,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2552 113),Z6438,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u64 Z2854 64),Z6793,(R u1 Z40 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z3994,Z7498,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1414,Z4839,Z1414,Z1414⟩,⟨(R u109 Z2121 109),Z5610,(R u109 Z2121 109),(R u109 Z2121 109)⟩⟩,⟨⟨Z244,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R Z6934 u16 16) u80 80),Z244⟩,⟨(R u20 Z996 20),Z4171,Z7643,(R u20 Z996 20)⟩,⟨(R u93 Z1580 93),Z4986,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2247,(R Z5853 u120 120),Z2247,Z2247⟩⟩,⟨⟨Z369,Z3491,Z7241,Z369⟩,⟨Z1160,Z4447,Z7823,Z1160⟩,⟨Z1820,Z5138,Z1820,Z1820⟩,⟨(R u45 Z2395 45),Z6250,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z513,Z3713,(R (R Z7404 u16 16) u80 80),Z513⟩,⟨(R u93 Z1293 93),(R Z4608 u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1948,(R Z5427 u120 120),Z1948,Z1948⟩,⟨(R u49 Z2590 49),Z6518,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩⟩,⟨⟨⟨Z87,(R u62 Z2965 62),Z6820,Z87⟩,⟨Z724,(R Z4035 u120 120),Z7528,Z724⟩,⟨Z1451,Z4871,Z1451,Z1451⟩,⟨Z2166,Z5656,Z2166,Z2166⟩⟩,⟨⟨Z283,Z3327,Z6989,Z283⟩,⟨(R u29 Z1057 29),Z4219,Z7671,(R u29 Z1057 29)⟩,⟨(R Z1654 u128 128),Z5014,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2275,Z6014,Z2275,Z2275⟩⟩,⟨⟨(R Z400 u80 80),Z3563,(R (R Z7296 u16 16) u80 80),(R Z400 u80 80)⟩,⟨Z1187,Z4487,Z1187,Z1187⟩,⟨Z1836,(R Z5179 u120 120),Z1836,Z1836⟩,⟨(R u49 Z2498 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z547,Z3756,(R (R Z7424 u16 16) u80 80),Z547⟩,⟨Z1335,Z4733,Z1335,Z1335⟩,⟨Z1975,Z5464,Z1975,Z1975⟩,⟨(R u124 Z2668 124),Z6638,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u124 Z3028 124),Z6841,(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4088,Z7570,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1489 93),Z4916,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2189,(R Z5694 u120 120),Z2189,Z2189⟩⟩,⟨⟨Z299,Z3384,Z7107,Z299⟩,⟨Z1114,Z4322,Z7715,Z1114⟩,⟨Z1734,Z5061,Z1734,Z1734⟩,⟨(R u45 Z2299 45),Z6086,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z463,Z3596,Z7321,Z463⟩,⟨(R u20 Z1206 20),Z4527,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1857,Z5241,Z1857,Z1857⟩,⟨(R u113 Z2519 113),Z6366,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z569,Z3813,(R (R Z7445 u16 16) u80 80),Z569⟩,⟨Z1362,Z4758,Z1362,Z1362⟩,⟨(R (R u103 Z2029 103) u111 111),Z5522,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2770,Z6740,Z2770,Z2770⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 Z2842 64),(R (R Z6779 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z605,Z3873,(R (R Z7474 u16 16) u80 80),Z605⟩,⟨Z1401,Z4817,Z1401,Z1401⟩,⟨(R u103 Z2063 103),(R Z5577 u120 120),(R u103 Z2063 103),(R u103 Z2063 103)⟩⟩,⟨⟨(R Z188 u84 84),(R u124 Z3098 124),Z6875,(R Z188 u84 84)⟩,⟨Z980,Z4148,Z7615,Z980⟩,⟨(R u93 Z1529 93),Z4967,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2230,Z5768,Z2230,Z2230⟩⟩,⟨⟨(R u103 Z345 103),Z3451,Z7203,(R u103 Z345 103)⟩,⟨Z1142,Z4402,Z7770,Z1142⟩,⟨(R Z1786 u39 39),Z5116,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6194,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z501,Z3654,Z7357,Z501⟩,⟨(R (R Z1249 u84 84) u120 120),(R Z4574 u120 120),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5278,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2556 113),Z6458,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u64 Z2858 64),Z6800,(R u1 Z44 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4006,Z7506,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1419,(R Z4845 u120 120),Z1419,Z1419⟩,⟨Z2136,Z5618,Z2136,Z2136⟩⟩,⟨⟨Z258,(R u64 (R u62 Z3279 62) 64),(R (R Z6940 u16 16) u80 80),Z258⟩,⟨(R u20 Z1000 20),Z4194,Z7647,(R u20 Z1000 20)⟩,⟨(R u93 Z1590 93),Z4993,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2255,Z5966,Z2255,Z2255⟩⟩,⟨⟨(R Z378 u16 16),Z3501,Z7248,(R Z378 u16 16)⟩,⟨Z1170,Z4451,Z1170,Z1170⟩,⟨Z1824,(R Z5144 u120 120),Z1824,Z1824⟩,⟨(R u64 Z2452 64),Z6270,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z522,Z3719,(R (R Z7408 u16 16) u80 80),Z522⟩,⟨Z1309,Z4655,Z1309,Z1309⟩,⟨Z1957,Z5438,Z1957,Z1957⟩,⟨(R u113 Z2604 113),Z6546,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2982,Z6824,(R u1 Z91 1)⟩,⟨(R Z747 u16 16),Z4052,Z7534,(R Z747 u16 16)⟩,⟨(R Z1460 u84 84),Z4889,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2175,Z5663,Z2175,Z2175⟩⟩,⟨⟨Z287,Z3337,Z7057,Z287⟩,⟨(R u93 Z1077 93),Z4230,Z7691,(R u93 Z1077 93)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5022,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2279,Z6038,Z2279,Z2279⟩⟩,⟨⟨(R Z404 u80 80),Z3570,(R (R Z7300 u16 16) u80 80),(R Z404 u80 80)⟩,⟨Z1193,Z4492,Z1193,Z1193⟩,⟨Z1840,Z5215,Z1840,Z1840⟩,⟨(R u113 Z2507 113),(R (R Z6321 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z555,Z3763,(R (R Z7428 u16 16) u80 80),Z555⟩,⟨Z1347,Z4738,Z1347,Z1347⟩,⟨(R u103 Z2007 103),(R Z5469 u120 120),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u113 Z2708 113),Z6666,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u127 (R u124 Z3032 124) 127),Z6846,(R u65 Z129 65)⟩,⟨Z883,Z4099,Z7574,Z883⟩,⟨(R u93 Z1494 93),Z4928,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2198,Z5711,Z2198,Z2198⟩⟩,⟨⟨Z317,Z3395,Z7175,Z317⟩,⟨Z1119,Z4334,Z7733,Z1119⟩,⟨Z1749,Z5067,Z1749,Z1749⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6110 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z475,Z3616,Z7332,Z475⟩,⟨Z1210,Z4534,Z1210,Z1210⟩,⟨Z1861,Z5248,Z1861,Z1861⟩,⟨(R u49 Z2524 49),Z6386,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z579,Z3821,(R (R Z7450 u16 16) u80 80),Z579⟩,⟨Z1369,(R Z4764 u120 120),Z1369,Z1369⟩,⟨Z2043,Z5532,Z2043,Z2043⟩,⟨(R Z2783 u120 120),Z6755,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2791,Z6761,(R u1 Z8 1)⟩,⟨(R Z587 u16 16),Z3843,(R (R Z7456 u16 16) u80 80),(R Z587 u16 16)⟩,⟨Z1382,(R Z4780 u120 120),Z1382,Z1382⟩,⟨Z2048,Z5546,Z2048,Z2048⟩⟩,⟨⟨Z159,(R u127 Z3042 127),Z6853,Z159⟩,⟨Z928,(R Z4107 u120 120),Z7582,Z928⟩,⟨(R u29 Z1502 29),Z4952,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2212,Z5720,Z2212,Z2212⟩⟩,⟨⟨Z329,Z3415,(R (R Z7189 u16 16) u80 80),Z329⟩,⟨Z1127,Z4348,Z7741,Z1127⟩,⟨Z1755,Z5091,Z1755,Z1755⟩,⟨(R u109 Z2324 109),Z6134,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z485,Z3635,Z7338,Z485⟩,⟨Z1215,(R Z4539 u120 120),Z1215,Z1215⟩,⟨Z1866,(R Z5254 u120 120),Z1866,Z1866⟩,⟨(R u49 Z2529 49),Z6406,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2847,(R (R Z6784 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z613 u80 80),Z3878,(R (R Z7484 u16 16) u80 80),(R Z613 u80 80)⟩,⟨Z1407,Z4828,Z1407,Z1407⟩,⟨Z2074,(R Z5594 u120 120),Z2074,Z2074⟩⟩,⟨⟨(R Z193 u84 84),(R (R u124 Z3103 124) u128 128),(R (R Z6902 u16 16) u80 80),(R Z193 u84 84)⟩,⟨Z988,Z4156,Z7634,Z988⟩,⟨Z1553,(R Z4975 u120 120),Z1553,Z1553⟩,⟨(R Z2238 u111 111),(R Z5779 u120 120),(R Z2238 u111 111),(R Z2238 u111 111)⟩⟩,⟨⟨Z356,Z3458,Z7224,Z356⟩,⟨Z1147,Z4426,Z7788,Z1147⟩,⟨(R u103 Z1796 103),(R Z5123 u120 120),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u109 Z2359 109),Z6218,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z506,Z3679,Z7384,Z506⟩,⟨Z1254,Z4596,Z1254,Z1254⟩,⟨Z1936,Z5293,Z1936,Z1936⟩,⟨(R u49 Z2576 49),Z6482,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u49 Z2895 49),Z6808,(R u65 Z65 65)⟩,⟨Z696,Z4015,Z7517,Z696⟩,⟨(R u20 Z1430 20),(R Z4855 u120 120),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2157,Z5633,Z2157,Z2157⟩⟩,⟨⟨Z269,Z3319,Z6953,Z269⟩,⟨(R u20 Z1005 20),Z4208,Z7653,(R u20 Z1005 20)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5002,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R Z2267 u60 60),Z5986,(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨Z385,Z3531,Z7259,Z385⟩,⟨Z1179,(R Z4456 u120 120),Z1179,Z1179⟩,⟨Z1829,(R Z5153 u120 120),Z1829,Z1829⟩,⟨(R (R (R Z2484 u80 80) u111 111) u128 128),(R (R Z6294 u16 16) u80 80),(R (R (R Z2484 u80 80) u111 111) u128 128),(R (R (R Z2484 u80 80) u111 111) u128 128)⟩⟩,⟨⟨Z539,Z3730,(R (R Z7415 u16 16) u80 80),Z539⟩,⟨Z1322,Z4676,Z1322,Z1322⟩,⟨Z1967,Z5449,Z1967,Z1967⟩,⟨(R u113 Z2615 113),Z6573,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z2997 u126 126),Z6830,(R u1 Z102 1)⟩,⟨(R (R Z772 u80 80) u111 111),Z4078,Z7550,(R (R Z772 u80 80) u111 111)⟩,⟨(R u29 Z1475 29),Z4907,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2182,Z5674,Z2182,Z2182⟩⟩,⟨⟨Z292,Z3355,(R (R Z7074 u16 16) u80 80),Z292⟩,⟨Z1096,Z4236,Z7699,Z1096⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5037,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u124 Z2284 124),Z6058,(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨(R u65 Z440 65),Z3578,Z7308,(R u65 Z440 65)⟩,⟨Z1199,Z4514,Z1199,Z1199⟩,⟨Z1850,Z5228,Z1850,Z1850⟩,⟨(R u113 Z2512 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z561,Z3793,(R (R Z7436 u16 16) u80 80),Z561⟩,⟨Z1354,Z4744,Z1354,Z1354⟩,⟨(R u103 Z2016 103),Z5489,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2734,Z6719,Z2734,Z2734⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z2828 127),Z6768,(R u65 Z20 65)⟩,⟨(R Z591 u16 16),Z3854,(R (R Z7463 u16 16) u80 80),(R Z591 u16 16)⟩,⟨Z1386,Z4804,Z1386,Z1386⟩,⟨(R Z2052 u39 39),Z5554,(R Z2052 u39 39),(R Z2052 u39 39)⟩⟩,⟨⟨Z172,(R u124 Z3082 124),Z6858,Z172⟩,⟨(R Z933 u84 84),Z4130,Z7594,(R Z933 u84 84)⟩,⟨(R u29 Z1506 29),Z4956,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2217,(R Z5734 u120 120),Z2217,Z2217⟩⟩,⟨⟨(R u103 Z333 103),Z3430,(R (R Z7193 u16 16) u80 80),(R u103 Z333 103)⟩,⟨Z1134,(R Z4356 u120 120),Z7746,Z1134⟩,⟨Z1760,Z5096,Z1760,Z1760⟩,⟨(R u45 Z2330 45),Z6158,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z491,Z3642,Z7344,Z491⟩,⟨(R u20 Z1220 20),Z4556,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z1870,Z5262,Z1870,Z1870⟩,⟨(R u113 Z2549 113),Z6422,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u64 Z2851 64),(R (R Z6788 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z617 u80 80),Z3978,Z7491,(R Z617 u80 80)⟩,⟨Z1411,Z4833,Z1411,Z1411⟩,⟨(R u109 Z2110 109),Z5603,(R u109 Z2110 109),(R u109 Z2110 109)⟩⟩,⟨⟨(R u65 Z221 65),(R u127 Z3255 127),Z6921,(R u65 Z221 65)⟩,⟨(R u20 Z993 20),Z4165,Z7639,(R u20 Z993 20)⟩,⟨(R u29 Z1564 29),Z4982,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2243,(R Z5807 u120 120),Z2243,Z2243⟩⟩,⟨⟨Z363,Z3464,Z7238,Z363⟩,⟨Z1154,Z4434,Z7800,Z1154⟩,⟨Z1815,Z5132,Z1815,Z1815⟩,⟨(R Z2381 u126 126),Z6238,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨Z510,Z3707,(R (R Z7401 u16 16) u80 80),Z510⟩,⟨(R u93 Z1286 93),(R Z4605 u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1945,(R Z5303 u120 120),Z1945,Z1945⟩,⟨(R u49 Z2586 49),Z6502,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u113 Z2934 113),Z6815,(R u65 Z69 65)⟩,⟨(R Z720 u80 80),Z4031,Z7525,(R Z720 u80 80)⟩,⟨Z1445,Z4863,Z1445,Z1445⟩,⟨Z2162,(R Z5643 u120 120),Z2162,Z2162⟩⟩,⟨⟨Z277,Z3324,Z6961,Z277⟩,⟨(R u20 Z1009 20),Z4215,Z7667,(R u20 Z1009 20)⟩,⟨Z1637,Z5007,Z1637,Z1637⟩,⟨Z2272,Z6002,Z2272,Z2272⟩⟩,⟨⟨Z392,Z3539,(R (R Z7293 u16 16) u80 80),Z392⟩,⟨Z1183,Z4475,Z1183,Z1183⟩,⟨Z1833,Z5172,Z1833,Z1833⟩,⟨(R u49 Z2492 49),(R (R Z6305 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z544,Z3737,(R (R Z7420 u16 16) u80 80),Z544⟩,⟨Z1329,(R Z4694 u120 120),Z1329,Z1329⟩,⟨Z1972,Z5458,Z1972,Z1972⟩,⟨(R u20 Z2647 20),Z6606,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3023 u60 60),Z6836,(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4083,Z7558,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1485 93),Z4911,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2186,Z5688,Z2186,Z2186⟩⟩,⟨⟨Z296,Z3375,Z7085,Z296⟩,⟨Z1107,Z4314,Z7707,Z1107⟩,⟨Z1712,(R Z5047 u120 120),Z1712,Z1712⟩,⟨(R u124 Z2288 124),Z6074,(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨Z455,Z3593,Z7315,Z455⟩,⟨Z1203,Z4519,Z1203,Z1203⟩,⟨Z1854,Z5236,Z1854,Z1854⟩,⟨(R u113 Z2516 113),Z6354,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z565,Z3799,(R (R Z7441 u16 16) u80 80),Z565⟩,⟨Z1358,Z4753,Z1358,Z1358⟩,⟨(R (R u103 Z2025 103) u111 111),(R Z5499 u120 120),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨Z2750,Z6731,Z2750,Z2750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u103 Z2832 103),Z6773,(R u65 Z24 65)⟩,⟨Z599,Z3861,(R (R Z7469 u16 16) u80 80),Z599⟩,⟨Z1394,Z4813,Z1394,Z1394⟩,⟨(R u103 Z2058 103),(R Z5568 u120 120),(R u103 Z2058 103),(R u103 Z2058 103)⟩⟩,⟨⟨Z180,(R u124 Z3092 124),Z6864,Z180⟩,⟨(R u20 Z944 20),Z4144,Z7607,(R u20 Z944 20)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z4961,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2224,Z5754,Z2224,Z2224⟩⟩,⟨⟨(R u103 Z341 103),Z3436,(R (R Z7197 u16 16) u80 80),(R u103 Z341 103)⟩,⟨Z1138,Z4380,Z7754,Z1138⟩,⟨Z1765,Z5109,Z1765,Z1765⟩,⟨(R u45 Z2334 45),Z6182,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z498,Z3649,Z7350,Z498⟩,⟨Z1235,Z4567,Z1235,Z1235⟩,⟨(R u109 Z1905 109),Z5271,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2553 113),Z6442,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u64 Z2855 64),Z6794,(R u1 Z41 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z3998,Z7501,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u20 Z1415 20),Z4840,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2122 109),Z5611,(R u109 Z2122 109),(R u109 Z2122 109)⟩⟩,⟨⟨Z247,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R Z6935 u16 16) u80 80),Z247⟩,⟨(R u20 Z997 20),(R Z4174 u120 120),Z7644,(R u20 Z997 20)⟩,⟨(R u93 Z1581 93),(R Z4987 u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2249,Z5954,Z2249,Z2249⟩⟩,⟨⟨Z372,Z3495,Z7242,Z372⟩,⟨Z1164,Z4448,Z1164,Z1164⟩,⟨Z1821,Z5141,Z1821,Z1821⟩,⟨Z2435,Z6254,Z2435,Z2435⟩⟩,⟨⟨Z516,Z3715,(R (R Z7405 u16 16) u80 80),Z516⟩,⟨(R u93 Z1299 93),Z4649,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1950,Z5432,Z1950,Z1950⟩,⟨(R u49 Z2591 49),Z6534,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩⟩,⟨⟨⟨Z88,(R Z2970 u60 60),Z6821,Z88⟩,⟨Z741,(R Z4036 u120 120),Z7529,Z741⟩,⟨(R u124 Z1452 124),(R Z4872 u120 120),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2170,Z5657,Z2170,Z2170⟩⟩,⟨⟨Z284,Z3328,Z7011,Z284⟩,⟨Z1065,Z4226,Z7675,Z1065⟩,⟨(R (R Z1655 u80 80) u128 128),Z5015,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u124 Z2276 124),Z6018,(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨(R Z401 u80 80),Z3564,(R (R Z7297 u16 16) u80 80),(R Z401 u80 80)⟩,⟨Z1190,Z4488,Z1190,Z1190⟩,⟨Z1837,(R Z5183 u120 120),Z1837,Z1837⟩,⟨(R u49 Z2499 49),(R (R Z6313 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z548,Z3758,(R (R Z7425 u16 16) u80 80),Z548⟩,⟨Z1336,Z4734,Z1336,Z1336⟩,⟨Z1976,Z5466,Z1976,Z1976⟩,⟨(R (R Z2677 u84 84) u120 120),Z6642,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u124 Z3029 124),Z6842,(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4094,Z7571,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1490 93),(R Z4917 u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2193,(R Z5698 u120 120),Z2193,Z2193⟩⟩,⟨⟨Z300,Z3385,Z7110,Z300⟩,⟨Z1116,Z4326,Z7718,Z1116⟩,⟨Z1735,Z5062,Z1735,Z1735⟩,⟨(R u45 Z2303 45),Z6090,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z466,Z3613,Z7322,Z466⟩,⟨(R u20 Z1207 20),Z4528,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1858,Z5242,Z1858,Z1858⟩,⟨(R u113 Z2521 113),Z6374,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z573,Z3816,(R (R Z7446 u16 16) u80 80),Z573⟩,⟨Z1364,Z4759,Z1364,Z1364⟩,⟨Z2030,Z5526,Z2030,Z2030⟩,⟨Z2779,Z6748,Z2779,Z2779⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2843,(R (R Z6780 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z606,Z3874,(R (R Z7476 u16 16) u80 80),Z606⟩,⟨Z1402,Z4820,Z1402,Z1402⟩,⟨(R u103 Z2065 103),Z5587,(R u103 Z2065 103),(R u103 Z2065 103)⟩⟩,⟨⟨Z189,(R (R u124 Z3099 124) u128 128),Z6878,Z189⟩,⟨(R Z983 u84 84),Z4151,Z7618,(R Z983 u84 84)⟩,⟨(R u93 Z1531 93),Z4968,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2231,Z5769,Z2231,Z2231⟩⟩,⟨⟨(R u103 Z346 103),Z3452,Z7208,(R u103 Z346 103)⟩,⟨Z1143,Z4404,Z7771,Z1143⟩,⟨(R Z1787 u39 39),Z5117,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u45 Z2338 45),Z6198,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z502,Z3671,Z7371,Z502⟩,⟨(R (R Z1250 u84 84) u120 120),(R Z4575 u120 120),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z1924,Z5279,Z1924,Z1924⟩,⟨(R u113 Z2557 113),Z6462,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2859,Z6801,(R u1 Z45 1)⟩,⟨Z671,Z4007,Z7507,Z671⟩,⟨(R u20 Z1421 20),Z4849,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2150,Z5619,Z2150,Z2150⟩⟩,⟨⟨Z261,(R u64 (R u62 Z3280 62) 64),(R (R Z6941 u16 16) u80 80),Z261⟩,⟨(R u20 Z1001 20),Z4202,Z7648,(R u20 Z1001 20)⟩,⟨(R u93 Z1591 93),Z4995,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2257,(R (R Z5970 u16 16) u80 80),Z2257,Z2257⟩⟩,⟨⟨(R Z379 u16 16),Z3506,Z7249,(R Z379 u16 16)⟩,⟨Z1171,Z4452,Z1171,Z1171⟩,⟨Z1825,Z5148,Z1825,Z1825⟩,⟨(R Z2457 u16 16),Z6278,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z524,Z3722,(R (R Z7409 u16 16) u80 80),Z524⟩,⟨Z1310,(R Z4658 u120 120),Z1310,Z1310⟩,⟨Z1961,(R Z5439 u120 120),Z1961,Z1961⟩,⟨(R u113 Z2605 113),Z6550,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u124 Z2986 124),Z6825,(R u1 Z92 1)⟩,⟨(R Z748 u16 16),Z4055,Z7536,(R Z748 u16 16)⟩,⟨(R u29 Z1469 29),(R Z4890 u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2176,Z5665,Z2176,Z2176⟩⟩,⟨⟨Z288,Z3339,(R (R Z7068 u16 16) u80 80),Z288⟩,⟨(R u93 Z1082 93),Z4231,Z7692,(R u93 Z1082 93)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5023,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u124 Z2280 124),(R (R Z6042 u16 16) u80 80),(R u124 Z2280 124),(R u124 Z2280 124)⟩⟩,⟨⟨(R Z405 u80 80),Z3572,(R (R Z7301 u16 16) u80 80),(R Z405 u80 80)⟩,⟨Z1195,Z4494,Z1195,Z1195⟩,⟨Z1845,Z5216,Z1845,Z1845⟩,⟨(R u113 Z2508 113),(R (R Z6322 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z556,Z3765,(R (R Z7429 u16 16) u80 80),Z556⟩,⟨Z1348,Z4739,Z1348,Z1348⟩,⟨(R u103 Z2009 103),Z5474,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u113 Z2713 113),Z6694,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u124 Z3033 124),Z6848,(R u65 Z130 65)⟩,⟨(R u20 Z894 20),Z4102,Z7575,(R u20 Z894 20)⟩,⟨(R u93 Z1496 93),Z4930,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2199,Z5712,Z2199,Z2199⟩⟩,⟨⟨(R Z322 u39 39),Z3397,Z7180,(R Z322 u39 39)⟩,⟨Z1121,Z4336,Z7734,Z1121⟩,⟨Z1750,Z5068,Z1750,Z1750⟩,⟨(R u109 Z2314 109),Z6114,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z478,Z3618,Z7333,Z478⟩,⟨Z1211,Z4535,Z1211,Z1211⟩,⟨Z1862,Z5249,Z1862,Z1862⟩,⟨(R u49 Z2525 49),Z6390,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z580,Z3823,(R (R Z7451 u16 16) u80 80),Z580⟩,⟨Z1370,Z4772,Z1370,Z1370⟩,⟨Z2044,Z5533,Z2044,Z2044⟩,⟨(R (R Z2784 u120 120) u126 126),Z6756,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40544 ok40544)
