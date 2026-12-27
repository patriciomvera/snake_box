import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s41526 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16510730430) (lf 7305739393590442262542) (lf 57349)) (node (lf 1335331) (lf 819750800632234030) (lf 9076861061328427384936) (lf 1335331)) (node (lf 499763) (lf 1008893184392560670) (lf 499763) (lf 499763)) (node (lf 6510321741) (lf 747682759824424974) (lf 6510321741) (lf 6510321741))) (node (node (lf 92918464454789) (lf 3309863) (lf 8781388851895389683734) (lf 92918464454789)) (node (lf 57728185999369) (lf 1080976068271767619) (lf 57728185999369) (lf 57728185999369)) (node (lf 125358017413252) (lf 8855220876281263800364) (lf 125358017413252) (lf 125358017413252)) (node (lf 7047274567) (lf 135250333057072) (lf 7047274567) (lf 7047274567))) (node (node (lf 11745222791) (lf 3440993) (lf 8707691955289546227748) (lf 11745222791)) (node (lf 96218744414351) (lf 810727102059282448) (lf 96218744414351) (lf 96218744414351)) (node (lf 15906480269) (lf 8855256909476329340980) (lf 15906480269) (lf 15906480269)) (node (lf 139104127590605) (lf 675614716265152520) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 118209782145171) (lf 85766403784732) (lf 1071984262045827120) (lf 118209782145171)) (node (lf 134702322458773) (lf 7379508363183486566428) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 1135030259721961536) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007157) (lf 666609716033650700) (lf 2007157) (lf 2007157)))) (node (node (node (lf 729663413244969092) (lf 3293443) (lf 675621313334919188) (lf 729663413244969092)) (node (lf 125905692598437) (lf 918833290969448500) (lf 125905692598437) (lf 125905692598437)) (node (lf 1400987) (lf 8855446048566051340318) (lf 1400987) (lf 1400987)) (node (lf 16980353229) (lf 972862741596012564) (lf 16980353229) (lf 16980353229))) (node (node (lf 1155085) (lf 3359031) (lf 828744800177422358) (lf 1155085)) (node (lf 1044936279962468488) (lf 1080987066810892384) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14430036103) (lf 7527172396562072010796) (lf 14430036103) (lf 14430036103)) (node (lf 16577781927) (lf 129752774836304) (lf 16577781927) (lf 16577781927))) (node (node (lf 10035389090457605734408) (lf 3375481) (lf 9076770951952484466724) (lf 10035389090457605734408)) (node (lf 35737416622121) (lf 1080943082922835984) (lf 35737416622121) (lf 35737416622121)) (node (lf 62127843418129) (lf 8855392017465150701620) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192090799) (lf 747672310303211528) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5973155863) (lf 774708756708950046) (lf 1062950674377605176) (lf 5973155863)) (node (lf 93694038668630720082395158) (lf 7822320292945868685340) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108004270019068102) (lf 9298167931624653324364) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1135041811574325428) (lf 9076536751577721241612) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 1220741) (lf 3293455) (lf 1062930883168043028) (lf 1220741)) (node (lf 88859811120682653817520134) (lf 1080963977066709046) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16980091053) (lf 8855220874082240544808) (lf 16980091053) (lf 16980091053)) (node (lf 876579) (lf 1098963531296833558) (lf 876579) (lf 876579))) (node (node (lf 95118293082253) (lf 3547567) (lf 1107967979624726550) (lf 95118293082253)) (node (lf 33538124849165) (lf 711647910256951312) (lf 33538124849165) (lf 33538124849165)) (node (lf 14564270279) (lf 810743594733699118) (lf 14564270279) (lf 14564270279)) (node (lf 1080992019110461608) (lf 1108016360619688046) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1946329107) (lf 756694357259911184) (lf 8560118003799113007142) (lf 1946329107)) (node (lf 91882494582086001678942224) (lf 8855446040869469945872) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16309182611) (lf 8265042165009354391606) (lf 16309182611) (lf 16309182611)) (node (lf 62129856946257) (lf 8781478916191355863048) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 33537050976269) (lf 1008895937332641822) (lf 972886377069412422) (lf 33537050976269)) (node (lf 7010591510958326464662) (lf 756691603112132638) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973385289) (lf 698140414741495816) (lf 5973385289) (lf 5973385289)) (node (lf 974905) (lf 972854491232206860) (lf 974905) (lf 974905)))) (node (node (node (lf 13355786375) (lf 3490077) (lf 1107966880113098772) (lf 13355786375)) (node (lf 57727112241189) (lf 138546787147840) (lf 57727112241189) (lf 57727112241189)) (node (lf 4362575921) (lf 8855337967672552390696) (lf 4362575921) (lf 4362575921)) (node (lf 7047258149) (lf 828753601303609382) (lf 7047258149) (lf 7047258149))) (node (node (lf 81604190059559036492267526) (lf 3375445) (lf 8707610890496253411364) (lf 81604190059559036492267526)) (node (lf 1062952877763674252) (lf 6641602564839673528336) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1663115) (lf 7822320302841473335342) (lf 1663115) (lf 1663115)) (node (lf 62129722466349) (lf 6789041405042750504968) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 954848892909928580) (lf 1080953530431176720) (lf 1044936275599491120) (lf 954848892909928580)) (node (lf 64324987297813) (lf 7822176177757792567324) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007239381) (lf 1008916274136809536) (lf 134705007239381) (lf 134705007239381)) (node (lf 62129454063665) (lf 8781623031379431981064) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10551960982613777399822) (lf 810742495423397932) (lf 1108004263508508752) (lf 10551960982613777399822)) (node (lf 35737953542185) (lf 8855220868584682405918) (lf 35737953542185) (lf 35737953542185)) (node (lf 761931) (lf 698139315498287116) (lf 761931) (lf 761931)) (node (lf 2072701) (lf 6789077437138304417806) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 90119) (lf 8389533793) (lf 972855590743834638) (lf 90119)) (node (lf 1351843) (lf 900815587818102830) (lf 1351843) (lf 1351843)) (node (lf 1007679) (lf 8855337962174994251806) (lf 1007679) (lf 1007679)) (node (lf 8389369941) (lf 972862741193359374) (lf 8389369941) (lf 8389369941))) (node (node (lf 7379454313395251101828) (lf 3391789) (lf 7305658333195195957270) (lf 7379454313395251101828)) (node (lf 128104447402149) (lf 963886874261880899) (lf 128104447402149) (lf 128104447402149)) (node (lf 47833655336967) (lf 7822230229749414133804) (lf 47833655336967) (lf 47833655336967)) (node (lf 7449927719) (lf 1062950677531951160) (lf 7449927719) (lf 7449927719))) (node (node (lf 9346855575561) (lf 3211625) (lf 8707755005684329529380) (lf 9346855575561)) (node (lf 131404458746023) (lf 7896017190651223769104) (lf 131404458746023) (lf 131404458746023)) (node (lf 16040681615) (lf 963869282075672628) (lf 16040681615) (lf 16040681615)) (node (lf 9298240007368016167084) (lf 6125057697579801018376) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 118209782145159) (lf 918820090991370268) (lf 1099008059235991600) (lf 118209782145159)) (node (lf 9002839869819446395028) (lf 819740898383806492) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511405016791359471638) (lf 8855392028460266979400) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 112434676543674628493180980) (lf 9002677717688710758412) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 738671705970737172) (lf 2483101701)) (node (lf 99517413499013) (lf 1008905279020490804) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362575917) (lf 6641602578033813061672) (lf 4362575917) (lf 4362575917)) (node (lf 6510338079) (lf 1071941933398343700) (lf 6510338079) (lf 6510338079))) (node (node (lf 42333143965709) (lf 3522871) (lf 8781478923887937257494) (lf 42333143965709)) (node (lf 11745468587) (lf 1135039058432458864) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874311) (lf 9298059827641410191404) (lf 57729796874311) (lf 57729796874311)) (node (lf 7584161833) (lf 1044953871208480856) (lf 7584161833) (lf 7584161833))) (node (node (lf 9731940489) (lf 3187075) (lf 9076843009546522525732) (lf 9731940489)) (node (lf 62126769446959) (lf 7896107262643771342864) (lf 62126769446959) (lf 62126769446959)) (node (lf 12396716465226405969936) (lf 8855446060660679245876) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1974511) (lf 9002758780282980319240) (lf 1974511) (lf 1974511))) (node (node (lf 5973155849) (lf 810737553727979550) (lf 8560262128882793775160) (lf 5973155849)) (node (lf 101717107957927) (lf 9298059818845317169180) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108003719927611542) (lf 8855446078252865290324) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577880247) (lf 972854491231944716) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1543577607) (lf 3457297) (lf 7969822183543728963604) (lf 1543577607)) (node (lf 127004935774343) (lf 109955995164736) (lf 127004935774343) (lf 127004935774343)) (node (lf 4362592311) (lf 9297969753449839362088) (lf 4362592311) (lf 4362592311)) (node (lf 1990885) (lf 828752501791981604) (lf 1990885) (lf 1990885))) (node (node (lf 112710479093893) (lf 3293511) (lf 9076770944255903072278) (lf 112710479093893)) (node (lf 90673421184014633310388236) (lf 7895918111459421437968) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 119310502125705) (lf 7379517380278345973806) (lf 119310502125705) (lf 119310502125705)) (node (lf 1080992018976014504) (lf 5534653800828964536328) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 5704491029) (lf 783705504496336912) (lf 972868784883367974) (lf 5704491029)) (node (lf 3691421747) (lf 6346391615862070296604) (lf 3691421747) (lf 3691421747)) (node (lf 12544200349672429731860) (lf 8855355989767643299894) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 62129856913457) (lf 7969885227341442498568) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10478164998020038606860) (lf 1134996726899245086) (lf 1098987168514834502) (lf 10478164998020038606860)) (node (lf 9076653869361651826838) (lf 8855193846986918133790) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 729161) (lf 828747552714588168) (lf 729161) (lf 729161)) (node (lf 958569) (lf 8560262104693537964044) (lf 958569) (lf 958569)))) (node (node (node (lf 11208417415) (lf 3440927) (lf 8707908119275567382548) (lf 11208417415)) (node (lf 31338833174537) (lf 963880277192015939) (lf 31338833174537) (lf 31338833174537)) (node (lf 614467) (lf 8265096200508301541416) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 1044926383417786406) (lf 16443580645) (lf 16443580645))) (node (node (lf 9731956875) (lf 3539285) (lf 891802890870849572) (lf 9731956875)) (node (lf 26941189349415) (lf 7527046280379342618640) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928820162573) (lf 9298059828740921819182) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091627) (lf 5534689829625983565832) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 954862087519248516) (lf 734173611149213724) (lf 1107986671322202160) (lf 954862087519248516)) (node (lf 101716973740197) (lf 6715389547731715719196) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771093) (lf 963882476215304256) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507124990184) (lf 9076842994153359736840) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 12819095695) (lf 900814494413422636) (lf 1108013059601662032) (lf 12819095695)) (node (lf 466997) (lf 9297969747952281223198) (lf 466997) (lf 466997)) (node (lf 1007711) (lf 747682759690207244) (lf 1007711) (lf 1007711)) (node (lf 139104664527069) (lf 6789140487533087719438) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 1204357) (lf 925761) (lf 1098956382189256718) (lf 1204357)) (node (lf 1351717) (lf 963865983540813870) (lf 1351717) (lf 1351717)) (node (lf 1548467) (lf 8855355976573503766558) (lf 1548467) (lf 1548467)) (node (lf 8389369885) (lf 1107970730014720014) (lf 8389369885) (lf 8389369885))) (node (node (lf 1138699) (lf 3457327) (lf 82468741185558) (lf 1138699)) (node (lf 101716168319113) (lf 1080980466318344259) (lf 101716168319113) (lf 101716168319113)) (node (lf 98531217821732469624815622) (lf 8855256905078282829868) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 972886381565771846) (lf 16040927463) (lf 16040927463))) (node (node (lf 44531361898505) (lf 3244397) (lf 1044925280483409956) (lf 44531361898505)) (node (lf 1071961176664260774) (lf 7379517363785671557136) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15973564558) (lf 7527172400960118521908) (lf 15973564558) (lf 15973564558)) (node (lf 9298240007367613317292) (lf 738665111048454152) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 963870385950048390) (lf 963856087936163868) (lf 7969885253729721565240) (lf 963870385950048390)) (node (lf 31339772796967) (lf 8855256896282189807644) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441748119) (lf 9298122893429356281928) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664461525) (lf 9002686724887965515788) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 9463472261) (lf 3227913) (lf 7969732111551181389844) (lf 9463472261)) (node (lf 8412490009117514285188) (lf 100060054945846) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4094074909) (lf 7895981175048344272936) (lf 4094074909) (lf 4094074909)) (node (lf 12986944728738600517712) (lf 828744803063103510) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 81000834017446539126980612) (lf 3473723) (lf 8560181045397803286550) (lf 81000834017446539126980612)) (node (lf 15772016811) (lf 6641530507245635469328) (lf 15772016811) (lf 15772016811)) (node (lf 57729259986953) (lf 8855355984270085161004) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789404873) (lf 1062977065811017832) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10134659219) (lf 3416479) (lf 91264834207782) (lf 10134659219)) (node (lf 62125695672361) (lf 7896125277042280857616) (lf 62125695672361) (lf 62125695672361)) (node (lf 1728595) (lf 918834384642506806) (lf 1728595) (lf 1728595)) (node (lf 16040943791) (lf 1044909887320358920) (lf 16040943791) (lf 16040943791))) (node (node (lf 1269787) (lf 86865915412510) (lf 8707908139066776682552) (lf 1269787)) (node (lf 135802102669479) (lf 8265096193911231774748) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401685) (lf 9298167937122211463254) (lf 5973401685) (lf 5973401685)) (node (lf 16577650871) (lf 1107962482066325516) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 2617368583) (lf 3408153) (lf 9002839851673342902292) (lf 2617368583)) (node (lf 8486322024707362447522) (lf 116553870237760) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4228309023) (lf 918826688061112360) (lf 4228309023) (lf 4228309023)) (node (lf 1892515) (lf 1044925280483049499) (lf 1892515) (lf 1892515))) (node (node (lf 7526974222789667537028) (lf 3457353) (lf 8781713111068560949270) (lf 7526974222789667537028)) (node (lf 130303739125925) (lf 6420223621556246741008) (lf 130303739125925) (lf 130303739125925)) (node (lf 15638012041) (lf 900815587818078254) (lf 15638012041) (lf 15638012041)) (node (lf 15906726091) (lf 630578719991365640) (lf 15906726091) (lf 15906726091))) (node (node (lf 99516339626131) (lf 79169334018064) (lf 1098969576328790054) (lf 99516339626131)) (node (lf 12282388627) (lf 7822131141761518780444) (lf 12282388627) (lf 12282388627)) (node (lf 12544308438262711230484) (lf 8855401025763917086774) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 7584194665) (lf 9076689871766028861448) (lf 7584194665) (lf 7584194665))) (node (node (lf 12684861581) (lf 92369916002344) (lf 8707908146763358076998) (lf 12684861581)) (node (lf 3825655861) (lf 7527046288075924013086) (lf 3825655861) (lf 3825655861)) (node (lf 123709622493385) (lf 74775045734408) (lf 123709622493385) (lf 123709622493385)) (node (lf 7852597305) (lf 9003056020057410568204) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 1140924423) (lf 3178789) (lf 6125057705276382412822) (lf 1140924423)) (node (lf 26940786647049) (lf 1135017065582231619) (lf 26940786647049) (lf 26940786647049)) (node (lf 13758963845) (lf 9298122875837170237480) (lf 13758963845) (lf 13758963845)) (node (lf 1941733) (lf 101165472088112) (lf 1941733) (lf 1941733))) (node (node (lf 96217938927759) (lf 3490135) (lf 1062939679261065252) (lf 96217938927759)) (node (lf 34637904994319) (lf 9297933711458680799248) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827939109294114947084) (lf 8265105211006091182126) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639725) (lf 666607517010395144) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3691241495) (lf 774704902311346204) (lf 118753162035248) (lf 3691241495)) (node (lf 103916265447589) (lf 7822194192156302082076) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002018649834406036) (lf 963886874261880896) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175169768) (lf 6051171644292049518604) (lf 16175169768) (lf 16175169768))) (node (node (lf 15100797085) (lf 954857684640227372) (lf 8707908156658962727000) (lf 15100797085)) (node (lf 101717107974313) (lf 7822239229252087496734) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810635) (lf 85221547048972) (lf 1810635) (lf 1810635)) (node (lf 139104597278908) (lf 8560027918612425900046) (lf 139104597278908) (lf 139104597278908))))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 9076861011850404134926) (lf 1335431)) (node (lf 88255274414891845003001860) (lf 1135002774548742190) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564843) (lf 9298113863140357341214) (lf 1564843) (lf 1564843)) (node (lf 15101304989) (lf 81372115238932) (lf 15101304989) (lf 15101304989))) (node (node (lf 13624254603) (lf 3309873) (lf 1071939182068629526) (lf 13624254603)) (node (lf 828755251310133384) (lf 1080981569252753494) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13490512007) (lf 963864884029161516) (lf 13490512007) (lf 13490512007)) (node (lf 16577847527) (lf 1098987171132375110) (lf 16577847527) (lf 16577847527))) (node (node (lf 44533509398541) (lf 3342703) (lf 1107975676206120996) (lf 44533509398541)) (node (lf 26941189365801) (lf 918813493921579024) (lf 26941189365801) (lf 26941189365801)) (node (lf 62127843418185) (lf 8855355988668131672116) (lf 62127843418185) (lf 62127843418185)) (node (lf 1648379043718709294) (lf 9002749773083725561864) (lf 1648379043718709294) (lf 1648379043718709294))) (node (node (lf 3825393685) (lf 1080949679992627228) (lf 9002902921859335503928) (lf 3825393685)) (node (lf 65424767508503) (lf 963856087936139292) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164807) (lf 9298113888429124780108) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135041812513980628) (lf 7305649320498383061004) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 10000375941) (lf 3244301) (lf 828743699055116308) (lf 10000375941)) (node (lf 30239724216359) (lf 963870386754863158) (lf 30239724216359) (lf 30239724216359)) (node (lf 12685058221) (lf 6715398561528040243240) (lf 12685058221) (lf 12685058221)) (node (lf 876645) (lf 972859991139221526) (lf 876645) (lf 876645))) (node (node (lf 95118293049483) (lf 3408193) (lf 1044917583902015510) (lf 95118293049483)) (node (lf 24741897609229) (lf 8855139796094808195088) (lf 24741897609229) (lf 24741897609229)) (node (lf 57730333745161) (lf 9298122878036193493036) (lf 57730333745161) (lf 57730333745161)) (node (lf 132506789388457) (lf 1099008061853302892) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14161207443) (lf 734172510832263184) (lf 1107976775717486630) (lf 14161207443)) (node (lf 35737416572945) (lf 9298113855443775946768) (lf 35737416572945) (lf 35737416572945)) (node (lf 16309199059) (lf 1080963973643763766) (lf 16309199059) (lf 16309199059)) (node (lf 16040911023) (lf 828737103596027912) (lf 16040911023) (lf 16040911023))) (node (node (lf 1302683) (lf 954852741804097566) (lf 8781713129760258621496) (lf 1302683)) (node (lf 105015642742935) (lf 8855446047466539712540) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973401673) (lf 129752774959212) (lf 5973401673) (lf 5973401673)) (node (lf 7986913369) (lf 8707691942095406694412) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 4765048839) (lf 3375389) (lf 972858889278717972) (lf 4765048839)) (node (lf 1384489) (lf 123151745310784) (lf 1384489) (lf 1384489)) (node (lf 1564855) (lf 1134999473396121640) (lf 1564855) (lf 1564855)) (node (lf 1089999768121016482) (lf 1071946881670430756) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 7527046286980976582788) (lf 3457357) (lf 7305658340891777351716) (lf 7527046286980976582788)) (node (lf 130303739076749) (lf 8264898028930557345808) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679563) (lf 1008901980485582894) (lf 1679563) (lf 1679563)) (node (lf 1071986469458493610) (lf 9002641686692668473352) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 117108525670533) (lf 963859940119330832) (lf 9076861025044543668262) (lf 117108525670533)) (node (lf 29140480991253) (lf 6346436651858344083484) (lf 29140480991253) (lf 29140480991253)) (node (lf 16443416787) (lf 9298239977124063477814) (lf 16443416787) (lf 16443416787)) (node (lf 7584194609) (lf 1098953083654373384) (lf 7584194609) (lf 7584194609))) (node (node (lf 1302559) (lf 1080956280485314600) (lf 9076861042636729712710) (lf 1302559)) (node (lf 4362543159) (lf 783713200876404766) (lf 4362543159) (lf 4362543159)) (node (lf 123159866687688) (lf 1071941932593037320) (lf 123159866687688) (lf 123159866687688)) (node (lf 729145) (lf 6789068429939049660430) (lf 729145) (lf 729145)))) (node (node (node (lf 4899282953) (lf 3309861) (lf 738672807629848598) (lf 4899282953)) (node (lf 57727112224777) (lf 963882476215304259) (lf 57727112224777) (lf 57727112224777)) (node (lf 15369674957) (lf 783720897457799212) (lf 15369674957) (lf 15369674957)) (node (lf 1876133) (lf 127553751547952) (lf 1876133) (lf 1876133))) (node (node (lf 10671480971) (lf 3440987) (lf 7305739405685070168100) (lf 10671480971)) (node (lf 61026049777679) (lf 7895990169053459496976) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980237) (lf 9298167915131978907694) (lf 13758980237) (lf 13758980237)) (node (lf 132507057823917) (lf 6124994647185017716744) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 47832446984211) (lf 810733699330375708) (lf 134148203872304) (lf 47832446984211)) (node (lf 134702591025317) (lf 9297933718055750565916) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254295) (lf 1008923970718318656) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443662515) (lf 6051198665889813790732) (lf 16443662515) (lf 16443662515))) (node (node (lf 15033680028) (lf 1008900880973979692) (lf 9076861052532334362712) (lf 15033680028)) (node (lf 101717040857256) (lf 900806791725056030) (lf 101717040857256) (lf 101717040857256)) (node (lf 1663131) (lf 1071941932861472780) (lf 1663131) (lf 1663131)) (node (lf 2015470) (lf 9076536752677232869390) (lf 2015470) (lf 2015470)))))) (node (node (node (node (node (lf 90117) (lf 1024113) (lf 828740402130911246) (lf 90117)) (node (lf 303139) (lf 95668450885678) (lf 9076897090125446414440) (lf 303139)) (node (lf 499755) (lf 1080950779504230430) (lf 499755) (lf 499755)) (node (lf 8389402717) (lf 85221681004558) (lf 8389402717) (lf 8389402717))) (node (node (lf 110512261177481) (lf 3326247) (lf 9076536757075279380502) (lf 110512261177481)) (node (lf 89464347826474012186542088) (lf 1135019267223158860) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 125358554284164) (lf 810742495222071340) (lf 125358554284164) (lf 125358554284164)) (node (lf 7047274535) (lf 891813891691561016) (lf 7047274535) (lf 7047274535))) (node (node (lf 11745353871) (lf 3514795) (lf 891802891542118436) (lf 11745353871)) (node (lf 131403384971431) (lf 7379508356586416799760) (lf 131403384971431) (lf 131403384971431)) (node (lf 1062970472097464460) (lf 900818886352961588) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127590573) (lf 7969669054559328321544) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 100615985488007) (lf 900805692213190684) (lf 1099005860212703280) (lf 100615985488007)) (node (lf 6936804533563976614036) (lf 7527082315773431414812) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151174) (lf 1135039055815114816) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389566549) (lf 7969660049559096819724) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1089541) (lf 3326211) (lf 7969669061156398088212) (lf 1089541)) (node (lf 99517145063557) (lf 954862087988478004) (lf 99517145063557) (lf 99517145063557)) (node (lf 855787295240175770) (lf 9298167906335885885470) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 14832738461) (lf 972858891627593748) (lf 14832738461) (lf 14832738461))) (node (node (lf 24740957888523) (lf 3408183) (lf 7969822184643240591382) (lf 24740957888523)) (node (lf 1044936279962452104) (lf 1080987063388209219) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1035945575462789254) (lf 7822320301741961707564) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15503777959) (lf 130852286480464) (lf 15503777959) (lf 15503777959))) (node (node (lf 79724190736521) (lf 3408249) (lf 8707908128071660404772) (lf 79724190736521)) (node (lf 26941189333009) (lf 1134986279256588304) (lf 26941189333009) (lf 26941189333009)) (node (lf 62127843385361) (lf 9298113875234985246772) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194343) (lf 7969741112153366380552) (lf 16175194343) (lf 16175194343))) (node (node (lf 3825377289) (lf 774706001822973982) (lf 1071957873766563896) (lf 3825377289)) (node (lf 93696104730989123407855638) (lf 7896107269240841109532) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 972895731106496662) (lf 9298239989218691383372) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2023543) (lf 828739301008605196) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1351813) (lf 3375377) (lf 1098959680723877908) (lf 1351813)) (node (lf 88859811120685952352403462) (lf 1135007172595253302) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16980091037) (lf 9297942731852075089960) (lf 16980091037) (lf 16980091037)) (node (lf 106994141370981130044981282) (lf 1107970730551590934) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112710479126669) (lf 3162439) (lf 8560262110191096102934) (lf 112710479126669)) (node (lf 59926403915789) (lf 7379409277394614468624) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638012103) (lf 7379508373079091216430) (lf 15638012103) (lf 15638012103)) (node (lf 8855486620552901755048) (lf 1108019659154571380) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 29139004465171) (lf 774708755769425936) (lf 8707691956389057855526) (lf 29139004465171)) (node (lf 91882494649641645491159056) (lf 9298167898639304491024) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1089988771796639890) (lf 8855337975369133785142) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 62129856946225) (lf 9002839845076273135624) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10478020865789331144716) (lf 1008893184392585246) (lf 1044943972181082182) (lf 10478020865789331144716)) (node (lf 9076653869361651925158) (lf 7379454321087469649950) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973385289) (lf 738675560167014408) (lf 5973385289) (lf 5973385289)) (node (lf 7986815065) (lf 1044912086343876620) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 10134610055) (lf 3522845) (lf 8560262109091584475156) (lf 10134610055)) (node (lf 31339370061863) (lf 918844280247222339) (lf 31339370061863) (lf 31339370061863)) (node (lf 4362543153) (lf 9298059825442386935848) (lf 4362543153) (lf 4362543153)) (node (lf 7315693605) (lf 891803996086911014) (lf 7315693605) (lf 7315693605))) (node (node (lf 9961376916589078724614) (lf 3391829) (lf 9002758795676143108132) (lf 9961376916589078724614)) (node (lf 8707709974640019669132) (lf 6715389541134645952528) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772246155) (lf 7896107279136445759534) (lf 15772246155) (lf 15772246155)) (node (lf 68726792233005) (lf 639585919246123016) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 954862087519248530) (lf 1080943082922860560) (lf 1062950674377408560) (lf 954862087519248530)) (node (lf 93089501971846011145191444) (lf 8855193845887406506012) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510599237781) (lf 1080973869248479296) (lf 121510599237781) (lf 121510599237781)) (node (lf 7583965233) (lf 9076770936559321677832) (lf 7583965233) (lf 7583965233))) (node (node (lf 86441664369572064459407374) (lf 819749701120606252) (lf 1062977062656868432) (lf 86441664369572064459407374)) (node (lf 4362543157) (lf 810734798640676894) (lf 4362543157) (lf 4362543157)) (node (lf 1007709) (lf 666609718919331852) (lf 1007709) (lf 1007709)) (node (lf 8389566573) (lf 675618014800035854) (lf 8389566573) (lf 8389566573))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8389533761) (lf 1044913185855504398) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 954858789453594670) (lf 1368227) (lf 1368227)) (node (lf 417835) (lf 9298059819944828796958) (lf 417835) (lf 417835)) (node (lf 6241820701) (lf 1044920335231418382) (lf 6241820701) (lf 6241820701))) (node (node (lf 900812293645844612) (lf 3457325) (lf 747680006884605974) (lf 900812293645844612)) (node (lf 101716168335497) (lf 1008922875703066708) (lf 101716168335497) (lf 101716168335497)) (node (lf 12027736550504451858498) (lf 8855247897879028072492) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7986798663) (lf 1098979474550980664) (lf 7986798663) (lf 7986798663))) (node (node (lf 26939175854093) (lf 3228009) (lf 9002902910864219226148) (lf 26939175854093)) (node (lf 131403384938639) (lf 8855247882485865283600) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040648847) (lf 1008905279020466228) (lf 16040648847) (lf 16040648847)) (node (lf 8855504637150434525356) (lf 738665108900970504) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 819742003734659206) (lf 954852741669879836) (lf 1108015258624950320) (lf 819742003734659206)) (node (lf 9002857884217955877012) (lf 7379517370382741323804) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215052822) (lf 9298113886230101524552) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104664576213) (lf 6051207673089068548108) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1409392645) (lf 3383707) (lf 6789140490831622602772) (lf 1409392645)) (node (lf 125906229502117) (lf 1080962877555081268) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362575901) (lf 774711499179786280) (lf 4362575901) (lf 4362575901)) (node (lf 6376054815) (lf 738675561106538518) (lf 6376054815) (lf 6376054815))) (node (node (lf 42334217707533) (lf 3359035) (lf 9002839852772854530070) (lf 42334217707533)) (node (lf 11611234443) (lf 1135039055815114819) (lf 11611234443) (lf 11611234443)) (node (lf 44535120453641) (lf 7822338316140471222316) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129453998121) (lf 1062968269717995608) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 79724123619464) (lf 3219847) (lf 9076861023945032040484) (lf 79724123619464)) (node (lf 62125695688721) (lf 8265042144118633463824) (lf 62125695688721) (lf 62125695688721)) (node (lf 12396716473473078755344) (lf 9298167918430513791028) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16175194287) (lf 828737101985349640) (lf 16175194287) (lf 16175194287))) (node (node (lf 1261056277933637652) (lf 819744752982736926) (lf 8707836081472738623544) (lf 1261056277933637652)) (node (lf 105015777091751) (lf 8855355975473992138780) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 9298167936022699835476) (lf 1777753) (lf 1777753)) (node (lf 135805995245751) (lf 1044912086343614476) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 2617319431) (lf 3522833) (lf 8560117993903508357140) (lf 2617319431)) (node (lf 100617059360903) (lf 112161125400640) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362592303) (lf 819747495453573160) (lf 4362592303) (lf 4362592303)) (node (lf 1876131) (lf 891802896575283236) (lf 1876131) (lf 1876131))) (node (node (lf 112711552835717) (lf 3342663) (lf 8707908120375079010326) (lf 112711552835717)) (node (lf 90673421238059478307651596) (lf 8855148803294062952464) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128106595147913) (lf 7896026214343152943150) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925227) (lf 6051162634893771505672) (lf 1925227) (lf 1925227))) (node (node (lf 5704687637) (lf 810737552788455440) (lf 1044926379995037734) (lf 5704687637)) (node (lf 12282405043) (lf 6641539521041959993372) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400632852) (lf 9298077847537477845046) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584211025) (lf 8560181037701221892104) (lf 7584211025) (lf 7584211025))) (node (node (lf 85837127663780156267462668) (lf 1134993975838007326) (lf 1107994367903793222) (lf 85837127663780156267462668)) (node (lf 9076653868811560468630) (lf 9297915704756752678942) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509781) (lf 891797947497889800) (lf 123709622509781) (lf 123709622509781)) (node (lf 958553) (lf 8707836057283482812428) (lf 958553) (lf 958553)))) (node (node (node (lf 13355901063) (lf 3473695) (lf 9076843000750429503508) (lf 13355901063)) (node (lf 57728185999399) (lf 1008916274136809539) (lf 57728185999399) (lf 57728185999399)) (node (lf 680003) (lf 8855392010868080934952) (lf 680003) (lf 680003)) (node (lf 1908965) (lf 1062940781927301158) (lf 1908965) (lf 1908965))) (node (node (lf 87420906365063) (lf 3359063) (lf 90165322580004) (lf 87420906365063)) (node (lf 26941189349391) (lf 7822194185559232315408) (lf 26941189349391) (lf 26941189349391)) (node (lf 12249124504285802504266) (lf 8855355985369596788782) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 132507057873101) (lf 666607514862911496) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1237015) (lf 711654507528044572) (lf 108857020432432) (lf 1237015)) (node (lf 101716973740181) (lf 774704902110019612) (lf 101716973740181) (lf 101716973740181)) (node (lf 16443482325) (lf 1008918473160097856) (lf 16443482325) (lf 16443482325)) (node (lf 132507124990184) (lf 8781713103371979554824) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 105014031999119) (lf 900814488306475052) (lf 1071986461069115472) (lf 105014031999119)) (node (lf 4362543145) (lf 819741997895434270) (lf 4362543145) (lf 4362543145)) (node (lf 680011) (lf 85221546786828) (lf 680011) (lf 680011)) (node (lf 139104664527037) (lf 7305649321597894688782) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1335429) (lf 794689) (lf 8707908115977032499214) (lf 1335429)) (node (lf 29140078370853) (lf 1008901984982138926) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548459) (lf 9298077834343338311710) (lf 1548459) (lf 1548459)) (node (lf 15101305045) (lf 738675560972320788) (lf 15101305045) (lf 15101305045))) (node (node (lf 1006739467) (lf 3178801) (lf 972859988790083606) (lf 1006739467)) (node (lf 128105521160357) (lf 1135023665269669972) (lf 128105521160357) (lf 128105521160357)) (node (lf 12027736550504384708614) (lf 900814488306450476) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577798375) (lf 1044943975603830854) (lf 16577798375) (lf 16577798375))) (node (node (lf 44533509398543) (lf 3162479) (lf 1062939679261327396) (lf 44533509398543)) (node (lf 1071952929991475342) (lf 7527091316375616405520) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15973531790) (lf 8265042163909842763828) (lf 15973531790) (lf 15973531790)) (node (lf 1957999) (lf 7969732104954111623176) (lf 1957999) (lf 1957999))) (node (node (lf 963870386419851398) (lf 1008895937198424092) (lf 8560181064089500958776) (lf 963870386419851398)) (node (lf 65424767508531) (lf 900805692213428252) (lf 65424767508531) (lf 65424767508531)) (node (lf 135804250415303) (lf 9298167929425630068808) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664461493) (lf 6125057699778824273932) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 10000343173) (lf 3293449) (lf 8560027921910960783380) (lf 10000343173)) (node (lf 8412526037914533249156) (lf 918834384642531382) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4094009373) (lf 8264916056523206393896) (lf 4094009373) (lf 4094009373)) (node (lf 15101305049) (lf 891797948437413910) (lf 15101305049) (lf 15101305049))) (node (node (lf 86321394720907) (lf 3506491) (lf 8707754997987748134934) (lf 86321394720907)) (node (lf 8633859947400709554314) (lf 702640711002193936) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333810761) (lf 9298077842039919706156) (lf 57730333810761) (lf 57730333810761)) (node (lf 132506789404841) (lf 1071984265065775208) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 12013707411) (lf 3539325) (lf 972868784883105830) (lf 12013707411)) (node (lf 35737416605713) (lf 9298077826646756917264) (lf 35737416605713) (lf 35737416605713)) (node (lf 5839167571) (lf 954863182198341686) (lf 5839167571) (lf 5839167571)) (node (lf 16040943791) (lf 1062924286098276360) (lf 16040943791) (lf 16040943791))) (node (node (lf 237595) (lf 900806791725080606) (lf 8781695115361749106744) (lf 237595)) (node (lf 135802102669463) (lf 8855392004271011168284) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510288983) (lf 9298239994716249522262) (lf 6510288983) (lf 6510288983)) (node (lf 1112522164304265398) (lf 7305739392490930634764) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4764852231) (lf 3424537) (lf 891794095449096212) (lf 4764852231)) (node (lf 8486285992611741450374) (lf 117658683621440) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4228243487) (lf 954855485616947240) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 1044925283906158628) (lf 1990891) (lf 1990891))) (node (node (lf 7527046280383705464964) (lf 3539273) (lf 9076861016248450646038) (lf 7527046280383705464964)) (node (lf 130303739125901) (lf 6641584550441164013584) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668906121) (lf 918829986595995694) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726059) (lf 7969624018563054534664) (lf 15906726059) (lf 15906726059))) (node (node (lf 117108525670547) (lf 900809545336029200) (lf 8707836071577133973542) (lf 117108525670547)) (node (lf 16308953267) (lf 7895918118056491204636) (lf 16308953267) (lf 16308953267)) (node (lf 14564368595) (lf 9298122883533751631926) (lf 14564368595) (lf 14564368595)) (node (lf 62129722695761) (lf 972852292208951304) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14832345229) (lf 918826693899681832) (lf 9003056051943247773766) (lf 14832345229)) (node (lf 3825655861) (lf 7822194193255813709854) (lf 3825655861) (lf 3825655861)) (node (lf 1008925627905638600) (lf 972862740790706184) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 7852466233) (lf 9076842996352382992396) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 4899020807) (lf 3195173) (lf 738672805482364950) (lf 4899020807)) (node (lf 57727649128485) (lf 954875282128011340) (lf 57727649128485) (lf 57727649128485)) (node (lf 15369674953) (lf 8855446054063609479208) (lf 15369674953) (lf 15369674953)) (node (lf 15906676901) (lf 108862053597232) (lf 15906676901) (lf 15906676901))) (node (node (lf 10671497359) (lf 3539287) (lf 1071946878650023972) (lf 10671497359)) (node (lf 61026184060943) (lf 783705504295010320) (lf 61026184060943) (lf 61026184060943)) (node (lf 12249124504285601153036) (lf 8855401021365870575662) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 130307900154029) (lf 7969660047360073564168) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5838725143) (lf 783715955829489692) (lf 127550328799280) (lf 5838725143)) (node (lf 103916265447573) (lf 7895981168451274506268) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 1008922871206674496) (lf 1761367) (lf 1761367)) (node (lf 1990771) (lf 639588116121894924) (lf 1990771) (lf 1990771))) (node (node (lf 15100797073) (lf 963864889196724268) (lf 8781695132953935151192) (lf 15100797073)) (node (lf 101717040857256) (lf 8264961087021922041886) (lf 101717040857256) (lf 101717040857256)) (node (lf 1810587) (lf 972862741059141644) (lf 1810587) (lf 1810587)) (node (lf 139104060407996) (lf 8707601871202370748430) (lf 139104060407996) (lf 139104060407996))))) (node (node (node (node (lf 1204363) (lf 3195139) (lf 6051207677487115059220) (lf 1204363)) (node (lf 88255274414894044026257412) (lf 819754099167117364) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564827) (lf 8265105202209998159902) (lf 1564827) (lf 1564827)) (node (lf 14832804045) (lf 828747553519894548) (lf 14832804045) (lf 14832804045))) (node (node (lf 11476787339) (lf 3391797) (lf 1098960780235505686) (lf 11476787339)) (node (lf 1044936279962468516) (lf 1080981565829988419) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 127008023060679) (lf 1008900880973955116) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911047) (lf 1107994370387132486) (lf 16040911047) (lf 16040911047))) (node (node (lf 44533509398537) (lf 3482023) (lf 8560262117887677497380) (lf 44533509398537)) (node (lf 35737416622125) (lf 954842291477413904) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535388905489) (lf 9298077846437966217268) (lf 44535388905489) (lf 44535388905489)) (node (lf 1648379043718676526) (lf 747672308155727880) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 5972877333) (lf 1134996726765027356) (lf 9076689898154307928120) (lf 5972877333)) (node (lf 30239992635415) (lf 1008892084880932892) (lf 30239992635415) (lf 30239992635415)) (node (lf 118211661586583) (lf 8855401037858544992332) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135041812513980596) (lf 738667310071709708) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 11074117765) (lf 3162383) (lf 81369229557780) (lf 11074117765)) (node (lf 56628540203047) (lf 963870381587324982) (lf 56628540203047) (lf 56628540203047)) (node (lf 12685058205) (lf 783718698434543656) (lf 12685058205) (lf 12685058205)) (node (lf 876647) (lf 1044920335768289302) (lf 876647) (lf 876647))) (node (node (lf 86321394720901) (lf 3440961) (lf 1062931982679932950) (lf 86321394720901)) (node (lf 26941055082509) (lf 6198817656675055681552) (lf 26941055082509) (lf 26941055082509)) (node (lf 12101532535098593321030) (lf 8855446056262632734764) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 128108474212521) (lf 1108015258624950299) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 14161436819) (lf 702640711203520528) (lf 7305739406784581795878) (lf 14161436819)) (node (lf 62126769446953) (lf 8265105194513416765456) (lf 62126769446953) (lf 62126769446953)) (node (lf 14295916691) (lf 1135007169977516086) (lf 14295916691) (lf 14295916691)) (node (lf 1958063) (lf 7969822176946659196936) (lf 1958063) (lf 1958063))) (node (node (lf 1269907) (lf 954849988058832926) (lf 9076861034940148318264) (lf 1269907)) (node (lf 135802505322663) (lf 9298167905236374257692) (lf 135802505322663) (lf 135802505322663)) (node (lf 729175) (lf 698134917183275016) (lf 729175) (lf 729175)) (node (lf 7986913337) (lf 891789697402585100) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 9597689991) (lf 3391773) (lf 1044916484390387732) (lf 9597689991)) (node (lf 26940786663461) (lf 131952334995520) (lf 26940786663461) (lf 26940786663461)) (node (lf 12819226783) (lf 7822320299542938452008) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 1098968479434702884) (lf 1876069) (lf 1876069))) (node (node (lf 1171471) (lf 3539277) (lf 747687703466000420) (lf 1171471)) (node (lf 846771849111306380) (lf 8855193839290336739344) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15772262603) (lf 1080959575597252654) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 5460875831733246869512) (lf 1941613) (lf 1941613))) (node (node (lf 117110136348821) (lf 963849490866397200) (lf 891813885987192880) (lf 117110136348821)) (node (lf 64324987412517) (lf 6641584557038233780252) (lf 64324987412517) (lf 64324987412517)) (node (lf 14295916693) (lf 918844280247222336) (lf 14295916693) (lf 14295916693)) (node (lf 62129722499121) (lf 1107960283043332104) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10551816850382935736334) (lf 1134999476013858856) (lf 1044953867785797712) (lf 10551816850382935736334)) (node (lf 3825655849) (lf 7379481342685233922078) (lf 3825655849) (lf 3825655849)) (node (lf 123159866671304) (lf 1098963530357309448) (lf 123159866671304) (lf 123159866671304)) (node (lf 7047159865) (lf 666610815545278478) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 79791760605864921497911300) (lf 3162407) (lf 7969732112650693017622) (lf 79791760605864921497911300)) (node (lf 31339370061833) (lf 1008918477656555596) (lf 31339370061833) (lf 31339370061833)) (node (lf 14295867525) (lf 7379481350381815316524) (lf 14295867525) (lf 14295867525)) (node (lf 1892455) (lf 129752774836272) (lf 1892455) (lf 1892455))) (node (node (lf 11745222795) (lf 3318163) (lf 828752496758816804) (lf 11745222795)) (node (lf 91276186993368266130636814) (lf 8264925050528321617936) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130305886871693) (lf 9298239972726016966702) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091597) (lf 675614714117668872) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 47832447049751) (lf 819744752848519196) (lf 1044953867785797680) (lf 47832447049751)) (node (lf 134702591025301) (lf 7379481341585722294300) (lf 134702591025301) (lf 134702591025301)) (node (lf 47834326425623) (lf 1080981565829988416) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577880275) (lf 6124985642184786214924) (lf 16577880275) (lf 16577880275))) (node (node (lf 123155906789520) (lf 1080958479508570156) (lf 9076897081329353392216) (lf 123155906789520)) (node (lf 12416630952) (lf 918821190502973470) (lf 12416630952) (lf 12416630952)) (node (lf 120960373571738) (lf 1107970729880502284) (lf 120960373571738) (lf 120960373571738)) (node (lf 16510730430) (lf 828740400520232974) (lf 16510730430) (lf 16510730430)))))) (node (node (node (node (node (lf 286725) (lf 1024097) (lf 7969822180245194080270) (lf 286725)) (node (lf 319523) (lf 95662008434734) (lf 9076870070726705397868) (lf 319523)) (node (lf 516147) (lf 1134993975837982750) (lf 516147) (lf 516147)) (node (lf 6510321693) (lf 891797947900542990) (lf 6510321693) (lf 6510321693))) (node (node (lf 756683911430455428) (lf 3506473) (lf 747680004737122326) (lf 756683911430455428)) (node (lf 101716168335525) (lf 1135019264605519939) (lf 101716168335525) (lf 101716168335525)) (node (lf 125358554316932) (lf 7379508371979579588652) (lf 125358554316932) (lf 125358554316932)) (node (lf 7986864231) (lf 101165472284728) (lf 7986864231) (lf 7986864231))) (node (node (lf 6420178585566483398790) (lf 3162467) (lf 7969885242734605287460) (lf 6420178585566483398790)) (node (lf 131403384971407) (lf 7527082309176361648144) (lf 131403384971407) (lf 131403384971407)) (node (lf 16040681671) (lf 918833285130879028) (lf 16040681671) (lf 16040681671)) (node (lf 139104127393965) (lf 8559964864919107715080) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118208171532423) (lf 900805692213452828) (lf 1108013059601662000) (lf 118208171532423)) (node (lf 9002857885867424759972) (lf 7896017197248293535772) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103366625961301253300994070) (lf 7822338331533634011208) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8389566517) (lf 8559955859918876213260) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 872488965) (lf 3449251) (lf 8707538824106122330132) (lf 872488965)) (node (lf 125906229469349) (lf 963869287243235380) (lf 125906229469349) (lf 125906229469349)) (node (lf 1548349) (lf 9298239963929923944478) (lf 1548349) (lf 1548349)) (node (lf 16980353181) (lf 1044920335634071572) (lf 16980353181) (lf 16980353181))) (node (node (lf 42333143932939) (lf 3424567) (lf 8560117995003019984918) (lf 42333143932939)) (node (lf 1400875) (lf 1135030262339436640) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 7896107278036934131756) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 134150821412944) (lf 1908841) (lf 1908841))) (node (node (lf 9731956877) (lf 3424633) (lf 8781695104366632828964) (lf 9731956877)) (node (lf 62125695688745) (lf 7527172381168909221904) (lf 62125695688745) (lf 62125695688745)) (node (lf 62128917192721) (lf 8265105214304626065460) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194343) (lf 8560036922513145774088) (lf 16175194343) (lf 16175194343))) (node (node (lf 5972860937) (lf 783715955963707422) (lf 1098979471933440056) (lf 5972860937)) (node (lf 93696104703966975552176150) (lf 8265042150715703230492) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1108004270019068054) (lf 8265105231896812109908) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 7986667575) (lf 891789696731316236) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1105927) (lf 3408145) (lf 7305739396888977145876) (lf 1105927)) (node (lf 100617059377319) (lf 109955995140131) (lf 100617059377319) (lf 100617059377319)) (node (lf 1135011022027194524) (lf 810740296198815784) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 1892581) (lf 747687708499165220) (lf 1892581) (lf 1892581))) (node (node (lf 112711552868493) (lf 3211591) (lf 8707836062781040951318) (lf 112711552868493)) (node (lf 90671650296583557193433100) (lf 7526983229984559317008) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13490512009) (lf 8855247898978539700270) (lf 13490512009) (lf 13490512009)) (node (lf 1049465172316979368) (lf 5239505895649074839560) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1946329093) (lf 774698305241579536) (lf 891803991053746214) (lf 1946329093)) (node (lf 91882494649641645356941328) (lf 9298239956233342550032) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1744981) (lf 9298059833138968330294) (lf 1744981) (lf 1744981)) (node (lf 7584211049) (lf 9076626821371245559816) (lf 7584211049) (lf 7584211049))) (node (node (lf 10478164980977407000588) (lf 1080953531370700830) (lf 1062958370958999622) (lf 10478164980977407000588)) (node (lf 9076653869361651925142) (lf 7527028273677414498334) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 729173) (lf 747682759421771784) (lf 729173) (lf 729173)) (node (lf 7986815033) (lf 1062926485121794060) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 11208351879) (lf 3359007) (lf 8707836061681529323540) (lf 11208351879)) (node (lf 26940786663433) (lf 954873077803057219) (lf 26940786663433) (lf 26940786663433)) (node (lf 11806208975238779568176) (lf 9298077839840896450600) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852564517) (lf 91269867634726) (lf 7852564517) (lf 7852564517))) (node (node (lf 9961448974183116652550) (lf 3424597) (lf 9076545771971115532324) (lf 9961448974183116652550)) (node (lf 1062952877763625100) (lf 774698305040252944) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1679437) (lf 8265042160611307880494) (lf 1679437) (lf 1679437)) (node (lf 110016382146554406048989228) (lf 7969633025762309292040) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 954862087049461892) (lf 1134996725959720976) (lf 1071957873766367280) (lf 954862087049461892)) (node (lf 93091568025198314593337364) (lf 6420241642551826022428) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443449557) (lf 1135017065582231616) (lf 16443449557) (lf 16443449557)) (node (lf 132507192107241) (lf 8707908112678497615880) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671546511) (lf 94568939257900) (lf 1071984262045827152) (lf 10671546511)) (node (lf 4362543157) (lf 7822230222052832739358) (lf 4362543157) (lf 4362543157)) (node (lf 778323) (lf 698140415009931276) (lf 778323) (lf 778323)) (node (lf 8389566557) (lf 6125057700878335901710) (lf 8389566557) (lf 8389566557))))) (node (node (node (node (lf 1106053) (lf 8389402689) (lf 1062927584633421838) (lf 1106053)) (node (lf 1400995) (lf 954858784151855150) (lf 1400995) (lf 1400995)) (node (lf 94905178124558540946620442) (lf 7822338308443889827870) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369933) (lf 1062934733740933134) (lf 8389369933) (lf 8389369933))) (node (node (lf 900812294115631238) (lf 3506477) (lf 8707610882799672016918) (lf 900812294115631238)) (node (lf 128105521160359) (lf 1008922871206674499) (lf 128105521160359) (lf 128105521160359)) (node (lf 12027664485213765386246) (lf 7379517379178834346028) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986798631) (lf 1107986673805738040) (lf 7986798631) (lf 7986798631))) (node (node (lf 44531361898509) (lf 3309929) (lf 9076689887159191650340) (lf 44531361898509)) (node (lf 131404458745999) (lf 9297969740255699828752) (lf 131404458745999) (lf 131404458745999)) (node (lf 15973564614) (lf 1080962874132135988) (lf 15973564614) (lf 15973564614)) (node (lf 9298240007368015970476) (lf 6789140484234552836104) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 963857191810515078) (lf 954848888547205148) (lf 1108016358136594480) (lf 963857191810515078)) (node (lf 9002857885867424645268) (lf 7896026204447548293148) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748167) (lf 8265105225299742343240) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664576181) (lf 6789077436038792790028) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 2483134469) (lf 3178761) (lf 7305649324896429572116) (lf 2483134469)) (node (lf 6641602578041397330052) (lf 1135006073083625524) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8389140541) (lf 7379472340983537303592) (lf 8389140541) (lf 8389140541)) (node (lf 1843297) (lf 747682760361295894) (lf 1843297) (lf 1843297))) (node (node (lf 42334217805837) (lf 3391803) (lf 9076626829067826954262) (lf 42334217805837)) (node (lf 15772000427) (lf 6198808649475800924176) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745223) (lf 7896125292435443646508) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047028777) (lf 1071975468972752984) (lf 7047028777) (lf 7047028777))) (node (node (lf 1204243) (lf 3375485) (lf 9076870031144286797860) (lf 1204243)) (node (lf 35737416605737) (lf 8855337954478412857360) (lf 35737416605737) (lf 35737416605737)) (node (lf 12396716473473078722576) (lf 9298239976024551850036) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16175194287) (lf 74772159791112) (lf 16175194287) (lf 16175194287))) (node (node (lf 1261056277933637640) (lf 819741998096760862) (lf 9002983986652628320312) (lf 1261056277933637640)) (node (lf 105015777091735) (lf 9298077833243826683932) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106603593) (lf 9298239993616737894484) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577781975) (lf 1062926485121531916) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 4764803079) (lf 3178773) (lf 8707691946493453205524) (lf 4764803079)) (node (lf 127005875364007) (lf 112155286855744) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362592287) (lf 7379517376979811090472) (lf 4362592287) (lf 4362592287)) (node (lf 1925351) (lf 90170356006948) (lf 1925351) (lf 1925351))) (node (node (lf 112711552966797) (lf 3408201) (lf 9003056025554968707094) (lf 112711552966797)) (node (lf 90673421238059478307602444) (lf 9297870661063897497616) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15638143177) (lf 8264961095818015064110) (lf 15638143177) (lf 15638143177)) (node (lf 7449976939) (lf 630578717843881992) (lf 7449976939) (lf 7449976939))) (node (node (lf 46732801187861) (lf 819744752043212816) (lf 1062940778772955174) (lf 46732801187861)) (node (lf 12148170899) (lf 711654507326717980) (lf 12148170899) (lf 12148170899)) (node (lf 12544308436063486623764) (lf 8855392018564662329398) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7584210993) (lf 8707754990291166740488) (lf 7584210993) (lf 7584210993))) (node (node (lf 10537312397) (lf 774711505823563816) (lf 8560262136579375169606) (lf 10537312397)) (node (lf 1515577) (lf 774706001621647390) (lf 1515577) (lf 1515577)) (node (lf 119311441764553) (lf 74772159619080) (lf 119311441764553) (lf 119311441764553)) (node (lf 958521) (lf 9002983962463372509196) (lf 958521) (lf 958521)))) (node (node (node (lf 13356032135) (lf 3490079) (lf 9003074038853966594068) (lf 13356032135)) (node (lf 57727112241161) (lf 1080973872671359048) (lf 57727112241161) (lf 57727112241161)) (node (lf 14295867593) (lf 9298113868637915480104) (lf 14295867593) (lf 14295867593)) (node (lf 15638241445) (lf 1071947981182058534) (lf 15638241445) (lf 15638241445))) (node (node (lf 96216999387271) (lf 3408215) (lf 972867685371478052) (lf 96216999387271)) (node (lf 26941189316623) (lf 7895981161854204739600) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249052440094493458444) (lf 9298077843139431333934) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 132507057873069) (lf 6789068426640514777096) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 2080563219) (lf 756694358065217564) (lf 1062958370958917680) (lf 2080563219)) (node (lf 99517816152213) (lf 7379472334386467536924) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832803989) (lf 1080976068271767616) (lf 14832803989) (lf 14832803989)) (node (lf 16175186156) (lf 9003074032256896827400) (lf 16175186156) (lf 16175186156))) (node (node (lf 855771350710796430) (lf 918828892922937388) (lf 1099008059235991632) (lf 855771350710796430)) (node (lf 532537) (lf 7379517371482252951582) (lf 532537) (lf 532537)) (node (lf 104576584825608356753915930) (lf 828747552983023628) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104597410012) (lf 738668409583337486) (lf 139104597410012) (lf 139104597410012))))) (node (node (node (node (lf 1138823) (lf 7584096321) (lf 9076842997451894620174) (lf 1138823)) (node (lf 88253503491431971867082756) (lf 1008901980485607470) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1548443) (lf 8265096195010743402526) (lf 1548443) (lf 1548443)) (node (lf 15101305037) (lf 747682760227078164) (lf 15101305037) (lf 15101305037))) (node (node (lf 9597722763) (lf 3211569) (lf 1044917583901753366) (lf 9597722763)) (node (lf 128104447385737) (lf 1135023662652096579) (lf 128104447385737) (lf 128104447385737)) (node (lf 14430052551) (lf 918828887084367916) (lf 14430052551) (lf 14430052551)) (node (lf 15638257863) (lf 1062958374113345606) (lf 15638257863) (lf 15638257863))) (node (node (lf 26939175837705) (lf 3244399) (lf 1071946878650286116) (lf 26939175837705)) (node (lf 1071961176664260750) (lf 8855256889685120040976) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130855441318030) (lf 8855337974269622157364) (lf 130855441318030) (lf 130855441318030)) (node (lf 1648379043718709350) (lf 8560027915313891016712) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 7896026205551422750854) (lf 1008892084880957468) (lf 8707755016679445807160) (lf 7896026205551422750854)) (node (lf 31339772698647) (lf 918820090991345692) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441649815) (lf 9298239987019668127816) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664330421) (lf 738667307924226060) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 11074084997) (lf 3326217) (lf 8707601874500905631764) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 954863187500105782) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8389107757) (lf 8855211866882985787432) (lf 8389107757) (lf 8389107757)) (node (lf 15101296856) (lf 85222218137622) (lf 15101296856) (lf 15101296856))) (node (node (lf 95117487743115) (lf 3350935) (lf 9002902903167637831702) (lf 95117487743115)) (node (lf 1417261) (lf 7526974222785304559632) (lf 1417261) (lf 1417261)) (node (lf 48933703852041) (lf 8855392013067104190508) (lf 48933703852041) (lf 48933703852041)) (node (lf 128108608430249) (lf 1099005862830047336) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14161191059) (lf 3383707) (lf 1044926379994775590) (lf 14161191059)) (node (lf 62126769446957) (lf 7896161305839299887120) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839151123) (lf 963870381587300406) (lf 5839151123) (lf 5839151123)) (node (lf 1958119) (lf 1098953083654111240) (lf 1958119) (lf 1958119))) (node (node (lf 253979) (lf 918823944785068062) (lf 9003056044246666379320) (lf 253979)) (node (lf 100617327796375) (lf 8855401011470265925660) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288983) (lf 9298240000213807661152) (lf 6510288983) (lf 6510288983)) (node (lf 974965) (lf 828739302619283468) (lf 974965) (lf 974965)))) (node (node (node (lf 2617434119) (lf 3490073) (lf 8560181044298291658772) (lf 2617434119)) (node (lf 8486322021408760414342) (lf 117653516083264) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12819292335) (lf 1008898681950699560) (lf 12819292335) (lf 12819292335)) (node (lf 1925283) (lf 1044925281758674980) (lf 1925283) (lf 1925283))) (node (node (lf 7527046286980976582794) (lf 3391821) (lf 747687701318516772) (lf 7527046286980976582794)) (node (lf 103915460010125) (lf 756683906530738192) (lf 103915460010125) (lf 103915460010125)) (node (lf 1044953874296258696) (lf 954858784151830574) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040943819) (lf 8559919828922833928200) (lf 16040943819) (lf 16040943819))) (node (node (lf 117110136283283) (lf 954852740864573456) (lf 8707908129171172032550) (lf 117110136283283)) (node (lf 8929043885775664726162) (lf 8855148809891132719132) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704738771155) (lf 8855446061760190873654) (lf 134704738771155) (lf 134704738771155)) (node (lf 62129722695729) (lf 1044909887320621064) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 121506572181645) (lf 963862690173468712) (lf 9076843028238220197958) (lf 121506572181645)) (node (lf 35737953558569) (lf 8855211861385427648542) (lf 35737953558569) (lf 35737953558569)) (node (lf 123159866687700) (lf 1044920334828765192) (lf 123159866687700) (lf 123159866687700)) (node (lf 860249) (lf 9076861010750892507148) (lf 860249) (lf 860249)))) (node (node (node (lf 2751602697) (lf 3227941) (lf 6789140491931134230550) (lf 2751602697)) (node (lf 31338833158153) (lf 954875276826345539) (lf 31338833158153) (lf 31338833158153)) (node (lf 14295834757) (lf 9298167911833444024360) (lf 14295834757) (lf 14295834757)) (node (lf 2007269) (lf 10402529328) (lf 2007269) (lf 2007269))) (node (node (lf 11745239183) (lf 3359067) (lf 1098968476816900132) (lf 11745239183)) (node (lf 25841409253391) (lf 7379481334988652527632) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249124504285802504204) (lf 9298122879135705120814) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 139104396091621) (lf 8559955857719852957704) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5838921751) (lf 783712101566103580) (lf 129749620490288) (lf 5838921751)) (node (lf 134702859493557) (lf 8264916049926136627228) (lf 134702859493557) (lf 134702859493557)) (node (lf 65426915254343) (lf 1080980466318344256) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577896691) (lf 6789041407241773760524) (lf 16577896691) (lf 16577896691))) (node (node (lf 15100780689) (lf 963864884029186092) (lf 9003056061838852423768) (lf 15100780689)) (node (lf 101717040857256) (lf 8855256897381701435422) (lf 101717040857256) (lf 101717040857256)) (node (lf 1728715) (lf 1044920335097200652) (lf 1728715) (lf 1728715)) (node (lf 1139544861982818492) (lf 8781388847497343172622) (lf 1139544861982818492) (lf 1139544861982818492))))) (node (node (node (node (lf 1335435) (lf 3219847) (lf 675621311187435540) (lf 1335435)) (node (lf 99517413531813) (lf 98966985769012) (lf 99517413531813) (lf 99517413531813)) (node (lf 1466539) (lf 8855401012569777553438) (lf 1466539) (lf 1466539)) (node (lf 16980353237) (lf 891797948303196180) (lf 16980353237) (lf 16980353237))) (node (node (lf 13624270987) (lf 3424565) (lf 1107967979624464406) (lf 13624270987)) (node (lf 1044928033423917192) (lf 1135024764781297750) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 118210990497927) (lf 1080958476085624876) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911015) (lf 118757658394704) (lf 16040911015) (lf 16040911015))) (node (node (lf 10035389090457605750796) (lf 3277173) (lf 8781623046772594769956) (lf 10035389090457605750796)) (node (lf 26941189365777) (lf 963849490866372624) (lf 26941189365777) (lf 26941189365777)) (node (lf 62128917192781) (lf 7896161325630509187124) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194347) (lf 6789149491433807593480) (lf 16175194347) (lf 16175194347))) (node (node (lf 3825393673) (lf 1134992876326379548) (lf 972878680488017976) (lf 3825393673)) (node (lf 34638307581975) (lf 1080949679992602652) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804116164759) (lf 9298122895628379537484) (lf 135804116164759) (lf 135804116164759)) (node (lf 1135041812513849524) (lf 7969732107153134878732) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 1155205) (lf 3211535) (lf 972858889278455828) (lf 1155205)) (node (lf 88858040197222780681601030) (lf 1008906383028650038) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16980091061) (lf 7379481348182792060968) (lf 16980091061) (lf 16980091061)) (node (lf 843843) (lf 1062934734277804054) (lf 843843) (lf 843843))) (node (node (lf 95117487743109) (lf 3473729) (lf 1071939182068891670) (lf 95117487743109)) (node (lf 59926672416805) (lf 6346391609265000529936) (lf 59926672416805) (lf 59926672416805)) (node (lf 12101460473106039095304) (lf 9298167914032467279916) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 132506789159081) (lf 1108015261108060268) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7748434236364146507923) (lf 734173610343907344) (lf 828753596270444582) (lf 7748434236364146507923)) (node (lf 62125695639569) (lf 8855401004873196158992) (lf 62125695639569) (lf 62125695639569)) (node (lf 16309215443) (lf 7527172402059630149686) (lf 16309215443) (lf 16309215443)) (node (lf 1974385) (lf 8560117987306438590472) (lf 1974385) (lf 1974385))) (node (node (lf 1269899) (lf 963859941058854942) (lf 9003083065844430651448) (lf 1269899)) (node (lf 135802505322647) (lf 9298239962830412316700) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510288981) (lf 698136016694919176) (lf 6510288981) (lf 6510288981)) (node (lf 974953) (lf 8707754992490189996044) (lf 974953) (lf 974953)))) (node (node (node (lf 10134560903) (lf 3440925) (lf 1062930883168305172) (lf 10134560903)) (node (lf 31338833174565) (lf 131948912074816) (lf 31338833174565) (lf 31338833174565)) (node (lf 1564847) (lf 7896107275837910876200) (lf 1564847) (lf 1564847)) (node (lf 7315726437) (lf 1107975678689460260) (lf 7315726437) (lf 7315726437))) (node (node (lf 25840603766799) (lf 3178833) (lf 7969741127546529169444) (lf 25840603766799)) (node (lf 1062952877763674276) (lf 9297915697060171284496) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 13758980235) (lf 1135002771931004974) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930637) (lf 5534662808028219293704) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117110136283269) (lf 1008895936393117712) (lf 101160438923312) (lf 117110136283269)) (node (lf 31339638464533) (lf 756690503600504860) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470319253) (lf 954873077803057216) (lf 134704470319253) (lf 134704470319253)) (node (lf 7584161873) (lf 8560262102494514708488) (lf 7584161873) (lf 7584161873))) (node (node (lf 10551960965571011592206) (lf 783720904101576748) (lf 1062968266563715152) (lf 10551960965571011592206)) (node (lf 3825655849) (lf 7527055295275178770462) (lf 3825655849) (lf 3825655849)) (node (lf 778333) (lf 1107970729612066824) (lf 778333) (lf 778333)) (node (lf 13872483031964266987576) (lf 6051207674188580175886) (lf 13872483031964266987576) (lf 13872483031964266987576)))) (node (node (node (lf 92918464454791) (lf 3211559) (lf 8560027923010472411158) (lf 92918464454791)) (node (lf 57728186064937) (lf 1008918473160097859) (lf 57728186064937) (lf 57728186064937)) (node (lf 125358554317000) (lf 7527055302971760164908) (lf 125358554317000) (lf 125358554317000)) (node (lf 7449944167) (lf 130852286480432) (lf 7449944167) (lf 7449944167))) (node (node (lf 96217938911367) (lf 3375457) (lf 7969822192339821985828) (lf 96217938911367)) (node (lf 91277957943850287122169870) (lf 8855220860888101011472) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15906611405) (lf 819754092523339828) (lf 15906611405) (lf 15906611405)) (node (lf 139104396091565) (lf 6789077433839769534472) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 100615985488019) (lf 819740898585133084) (lf 1062968266563715120) (lf 100615985488019)) (node (lf 103915996881045) (lf 8855220867485170778140) (lf 103915996881045) (lf 103915996881045)) (node (lf 65427317907527) (lf 1135024762163740736) (lf 65427317907527) (lf 65427317907527)) (node (lf 16577880243) (lf 666609713886167052) (lf 16577880243) (lf 16577880243))) (node (node (lf 15033680016) (lf 1080958476085649452) (lf 8781713156148537688168) (lf 15033680016)) (node (lf 12416614568) (lf 954849988058808350) (lf 12416614568) (lf 12416614568)) (node (lf 1810525) (lf 698140415144149006) (lf 1810525) (lf 1810525)) (node (lf 2015422) (lf 78070694674446) (lf 2015422) (lf 2015422)))))) (node (node (node (node (node (lf 548869) (lf 1024065) (lf 891790796914212878) (lf 548869)) (node (lf 417827) (lf 900815593925050414) (lf 9076897092324469669996) (lf 417827)) (node (lf 516139) (lf 7527172388865490616350) (lf 516139) (lf 516139)) (node (lf 6241820749) (lf 85221681266702) (lf 6241820749) (lf 6241820749))) (node (node (lf 900799099506311300) (lf 3375405) (lf 6789149499130388987926) (lf 900799099506311300)) (node (lf 92919941079177) (lf 963886879429279828) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630279) (lf 7527082324569524437036) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 1044936279022436408) (lf 7449927751) (lf 7449927751))) (node (node (lf 1187857) (lf 3178857) (lf 8560181053094384680996) (lf 1187857)) (node (lf 105015105872015) (lf 7822230214356251344912) (lf 105015105872015) (lf 105015105872015)) (node (lf 13624729743) (lf 954862082686713908) (lf 13624729743) (lf 13624729743)) (node (lf 9298240007368016167116) (lf 8707538817509052563464) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 118209782210711) (lf 918823944650850332) (lf 1071986461069115440) (lf 118209782210711)) (node (lf 9002857885867424759956) (lf 8855247889082935050268) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151126) (lf 8265096218100487585864) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852433461) (lf 8707529812508821061644) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 6125057704176870785044) (lf 1409359877)) (node (lf 125905424130181) (lf 1008905283517022260) (lf 125905424130181) (lf 125905424130181)) (node (lf 4362575925) (lf 6420241649148895789096) (lf 4362575925) (lf 4362575925)) (node (lf 6510338135) (lf 1062934734143586324) (lf 6510338135) (lf 6510338135))) (node (node (lf 24740957921293) (lf 3506487) (lf 8707691947592964833302) (lf 24740957921293)) (node (lf 3154485291) (lf 1135030259721961539) (lf 3154485291) (lf 3154485291)) (node (lf 48933703852103) (lf 8855337969871575646252) (lf 48933703852103) (lf 48933703852103)) (node (lf 7584161865) (lf 135250333057104) (lf 7584161865) (lf 7584161865))) (node (node (lf 9731956873) (lf 3449251) (lf 9003056033251550101540) (lf 9731956873)) (node (lf 35737416622097) (lf 7822320286348798918672) (lf 35737416622097) (lf 35737416622097)) (node (lf 12396644407632368042000) (lf 8855401024664405458996) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 132507192058031) (lf 8707610875103090622472) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5973155861) (lf 783713201077731358) (lf 1107986671322398776) (lf 5973155861)) (node (lf 93696104730989123407757334) (lf 8855337961075482624028) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108004270018969750) (lf 8855401042256591503444) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16577880279) (lf 76971183046668) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1006706695) (lf 3440913) (lf 828743700665794580) (lf 1006706695)) (node (lf 96218610196615) (lf 109962102112320) (lf 96218610196615) (lf 96218610196615)) (node (lf 1564735) (lf 7822230227550390878248) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 90170355744804) (lf 1925349) (lf 1925349))) (node (node (lf 95118293049477) (lf 3227975) (lf 8781623039076013375510) (lf 95118293049477)) (node (lf 90673421238059478307651620) (lf 7822131135164449013776) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128107668906183) (lf 819750793988456494) (lf 128107668906183) (lf 128107668906183)) (node (lf 1080992019110232232) (lf 5460866824533992112136) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 3557007381) (lf 783715955024183312) (lf 8560181054193896308774) (lf 3557007381)) (node (lf 1466419) (lf 6198817663272125448220) (lf 1466419) (lf 1466419)) (node (lf 12544308438262711230546) (lf 7896125297933001785398) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 62129856913489) (lf 891787498379329544) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10478164998020038606868) (lf 1080950779504255006) (lf 1071965570347958342) (lf 10478164998020038606868)) (node (lf 9076626847213796245654) (lf 7822176178857304195102) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 794713) (lf 85221278351368) (lf 794713) (lf 794713)) (node (lf 7986683961) (lf 1098955282677628940) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 13355835527) (lf 3408159) (lf 9002983966861419020308) (lf 13355835527)) (node (lf 57727649128487) (lf 963880277192015907) (lf 57727649128487) (lf 57727649128487)) (node (lf 581699) (lf 7896161319033439420456) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 972868789379727398) (lf 15906709733) (lf 15906709733))) (node (node (lf 9961448981879765196806) (lf 3473749) (lf 828752495148138532) (lf 9961448981879765196806)) (node (lf 1433647) (lf 7379472327789397770256) (lf 1433647) (lf 1433647)) (node (lf 44535388921869) (lf 8855337970971087274030) (lf 44535388921869) (lf 44535388921869)) (node (lf 110016824881924623227781164) (lf 8707502788712033533960) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 7822230220957683957892) (lf 1134986279256612880) (lf 1098979471933243440) (lf 7822230220957683957892)) (node (lf 93091568025198314593222676) (lf 6641602571436743295004) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14564368533) (lf 954875276826345536) (lf 14564368533) (lf 14564368533)) (node (lf 132507124990184) (lf 9003056017858387312648) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 12819095703) (lf 94562496806956) (lf 1099005860212703312) (lf 12819095703)) (node (lf 3825639465) (lf 8855247890182446678046) (lf 3825639465) (lf 3825639465)) (node (lf 778315) (lf 738675560435449868) (lf 778315) (lf 778315)) (node (lf 114852565098911132447113276) (lf 738668407435853838) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1138821) (lf 925793) (lf 1071934784022380558) (lf 1138821)) (node (lf 1466531) (lf 963865988708352046) (lf 1466531) (lf 1466531)) (node (lf 1564861) (lf 7896125284738862252062) (lf 1564861) (lf 1564861)) (node (lf 6241755165) (lf 1071941932995690510) (lf 6241755165) (lf 6241755165))) (node (node (lf 900812294115631236) (lf 3359023) (lf 828744798566744086) (lf 900812294115631236)) (node (lf 128104447402121) (lf 1080980469741125716) (lf 128104447402121) (lf 128104447402121)) (node (lf 12027736542807803314182) (lf 7527091331768779194412) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6912794663) (lf 108862053679174) (lf 6912794663) (lf 6912794663))) (node (node (lf 26939175854089) (lf 3342697) (lf 972867685371740196) (lf 26939175854089)) (node (lf 855780147877691534) (lf 819734301314039824) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 13557612686) (lf 1135006070465888308) (lf 13557612686) (lf 13557612686)) (node (lf 9298226494919463764140) (lf 7305649318299359805448) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 963870386419851410) (lf 963859940924637212) (lf 891813886658396216) (lf 963870386419851410)) (node (lf 1499191) (lf 8264961085922410414108) (lf 1499191) (lf 1499191)) (node (lf 135804250415315) (lf 8855401035659521736776) (lf 135804250415315) (lf 135804250415315)) (node (lf 134706483601589) (lf 7969669056758351577100) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 2483200005) (lf 3211529) (lf 738671708118220820) (lf 2483200005)) (node (lf 8412526040113757855906) (lf 100066497396790) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4094074925) (lf 7527046293573482151976) (lf 4094074925) (lf 4094074925)) (node (lf 6510288977) (lf 85222217875478) (lf 6510288977) (lf 6510288977))) (node (node (lf 81000833945388945089052676) (lf 3440955) (lf 891795194960723990) (lf 81000833945388945089052676)) (node (lf 11745452171) (lf 6346382602065745772560) (lf 11745452171) (lf 11745452171)) (node (lf 48933166964745) (lf 8265060173910305767468) (lf 48933166964745) (lf 48933166964745)) (node (lf 108807456308923179341512744) (lf 1108004265991782488) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1543675923) (lf 3391869) (lf 828753594659766310) (lf 1543675923)) (node (lf 26941055115281) (lf 9298059812248247402512) (lf 26941055115281) (lf 26941055115281)) (node (lf 101553901350691461164236816) (lf 900819985864589366) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1958123) (lf 972852292208689160) (lf 1958123) (lf 1958123))) (node (node (lf 1261056277933621256) (lf 89620801388574) (lf 9076770962947600744504) (lf 1261056277933621256)) (node (lf 101717107859607) (lf 7896161312436369653788) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401685) (lf 8855446079352376918102) (lf 5973401685) (lf 5973401685)) (node (lf 16577781943) (lf 1098955282677366796) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1543626759) (lf 3375385) (lf 8781478922788425629716) (lf 1543626759)) (node (lf 6715398561535624495238) (lf 116559171977280) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4228309039) (lf 8264961092519480180776) (lf 4228309039) (lf 4228309039)) (node (lf 1990887) (lf 972867689868099620) (lf 1990887) (lf 1990887))) (node (node (lf 6346382602072256233604) (lf 3424585) (lf 9076843001849941131286) (lf 6346382602072256233604)) (node (lf 95119232770189) (lf 6346436645261274316816) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564270217) (lf 8855256906177794457646) (lf 14564270217) (lf 14564270217)) (node (lf 16040960235) (lf 6789032397843495747592) (lf 16040960235) (lf 16040960235))) (node (node (lf 83418980840616371454885892) (lf 89619861864464) (lf 1071947978161913894) (lf 83418980840616371454885892)) (node (lf 16308936883) (lf 7379409283991684235292) (lf 16308936883) (lf 16308936883)) (node (lf 12544308438262509879316) (lf 8265105215404137693238) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 62129856716849) (lf 9002902895471056437256) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12684861589) (lf 783718705078321192) (lf 8707836089169320017990) (lf 12684861589)) (node (lf 35737953558581) (lf 7379472335485979164702) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622509769) (lf 85221278613512) (lf 123709622509769) (lf 123709622509769)) (node (lf 7852597337) (lf 8707908114877520871436) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 1122313) (lf 3522847) (lf 9076861015148939018260) (lf 1122313)) (node (lf 31339370061861) (lf 1080973869248479299) (lf 31339370061861) (lf 31339370061861)) (node (lf 15369609417) (lf 8855401018067335692328) (lf 15369609417) (lf 15369609417)) (node (lf 16443613413) (lf 1107976778201088038) (lf 16443613413) (lf 16443613413))) (node (node (lf 9731956871) (lf 3424599) (lf 1044925280483147812) (lf 9731956871)) (node (lf 61026184060967) (lf 8855211853688846254096) (lf 61026184060967) (lf 61026184060967)) (node (lf 12249124497688531386380) (lf 8855392014166615818286) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 139104127639757) (lf 7305577260705321746440) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5838659603) (lf 774708756574732316) (lf 1098987168514752560) (lf 5838659603)) (node (lf 134702322573477) (lf 7527046286976412385308) (lf 134702322573477) (lf 134702322573477)) (node (lf 16443416725) (lf 1135019264605519936) (lf 16443416725) (lf 16443416725)) (node (lf 16175186152) (lf 9076861008551869251592) (lf 16175186152) (lf 16175186152))) (node (node (lf 10671595665) (lf 954857689941966892) (lf 1108015258624950352) (lf 10671595665)) (node (lf 466985) (lf 7527091324072197799966) (lf 466985) (lf 466985)) (node (lf 1810643) (lf 891797947766325260) (lf 1810643) (lf 1810643)) (node (lf 139104597409980) (lf 7969732108252646506510) (lf 139104597409980) (lf 139104597409980))))) (node (node (node (node (lf 1204359) (lf 3162371) (lf 9003074035555431710734) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 1080959579020197934) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564851) (lf 8855392005370522796062) (lf 1564851) (lf 1564851)) (node (lf 16980386013) (lf 85222083657748) (lf 16980386013) (lf 16980386013))) (node (node (lf 11476770955) (lf 3244337) (lf 1062931982679670806) (lf 11476770955)) (node (lf 128105521160329) (lf 1008923970718318659) (lf 128105521160329) (lf 128105521160329)) (node (lf 15503794375) (lf 954857684640202796) (lf 15503794375) (lf 15503794375)) (node (lf 15638257831) (lf 1071965573368102982) (lf 15638257831) (lf 15638257831))) (node (node (lf 44531361882121) (lf 3285391) (lf 1098968476817162276) (lf 44531361882121)) (node (lf 1071961176664227982) (lf 900799095143661584) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750395977) (lf 9298059832039456702516) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503521126143666995246) (lf 8707601867903835865096) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1543675913) (lf 1080953531236483100) (lf 8781541992974418231352) (lf 1543675913)) (node (lf 65424767508519) (lf 954848888547180572) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415255) (lf 8855392030659290234956) (lf 135804250415255) (lf 135804250415255)) (node (lf 134705544077493) (lf 6789140486433576091660) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 1122437) (lf 3195149) (lf 747678907372978196) (lf 1122437)) (node (lf 1368103) (lf 954863182198366262) (lf 1368103) (lf 1368103)) (node (lf 8389107741) (lf 9297933724652820332584) (lf 8389107741) (lf 8389107741)) (node (lf 843877) (lf 972862741730230294) (lf 843877) (lf 843877))) (node (node (lf 112709673787531) (lf 3375425) (lf 972859988790345750) (lf 112709673787531)) (node (lf 26941055131685) (lf 7895909104260166680592) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874249) (lf 8855401020266358947884) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789388489) (lf 1108013062084804712) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 12013723795) (lf 98966985793588) (lf 1098969576328527910) (lf 12013723795)) (node (lf 62125695672337) (lf 8855391997673941401616) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430150867) (lf 1008906378532094006) (lf 14430150867) (lf 14430150867)) (node (lf 16040911023) (lf 7305739390291907379208) (lf 16040911023) (lf 16040911023))) (node (node (lf 1286299) (lf 918821190502998046) (lf 9076843020541638803512) (lf 1286299)) (node (lf 135801968418983) (lf 9298122869240100470812) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973401673) (lf 10402881584) (lf 5973401673) (lf 5973401673)) (node (lf 7986913385) (lf 7969822179145682452492) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 4764917767) (lf 3522841) (lf 8707754996888236507156) (lf 4764917767)) (node (lf 8486322024707295297670) (lf 123156241842240) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12819292319) (lf 1080956277062369320) (lf 12819292319) (lf 12819292319)) (node (lf 1990819) (lf 1062939682415673380) (lf 1990819) (lf 1990819))) (node (node (lf 7527046286980775231620) (lf 3440973) (lf 6789149506826970382372) (lf 7527046286980775231620)) (node (lf 130304812884133) (lf 7895963147455695224848) (lf 130304812884133) (lf 130304812884133)) (node (lf 1663051) (lf 963865983540789294) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 8707493781512778776584) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516339626117) (lf 954842291477438480) (lf 9076843010646034153510) (lf 99516339626117)) (node (lf 1482805) (lf 9297870667660967264284) (lf 1482805) (lf 1482805)) (node (lf 119311307530389) (lf 9298167919530025418806) (lf 119311307530389) (lf 119311307530389)) (node (lf 7584194641) (lf 1062924286098538504) (lf 7584194641) (lf 7584194641))) (node (node (lf 8117414155484147122316) (lf 1008898686447255592) (lf 9003074066341757288518) (lf 8117414155484147122316)) (node (lf 4362543159) (lf 9297933719155262193694) (lf 4362543159) (lf 4362543159)) (node (lf 119311374647496) (lf 1062934733338279944) (lf 119311374647496) (lf 119311374647496)) (node (lf 860217) (lf 6051198666989325418510) (lf 860217) (lf 860217)))) (node (node (node (lf 4899086345) (lf 3260709) (lf 7305649325995941199894) (lf 4899086345)) (node (lf 57728185999397) (lf 963882481382768716) (lf 57728185999397) (lf 57728185999397)) (node (lf 15369576581) (lf 9298239969427482083368) (lf 15369576581) (lf 15369576581)) (node (lf 16443547813) (lf 118757658394672) (lf 16443547813) (lf 16443547813))) (node (node (lf 96217938911371) (lf 3391835) (lf 1107975676205858852) (lf 96217938911371)) (node (lf 34637770711055) (lf 7527055287578597376016) (lf 34637770711055) (lf 34637770711055)) (node (lf 15906480331) (lf 8855446057362144362542) (lf 15906480331) (lf 15906480331)) (node (lf 132507057823949) (lf 8707529810309797806088) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 30238650327059) (lf 810737553593761820) (lf 130849266335792) (lf 30238650327059)) (node (lf 101716973625493) (lf 8855211860285916020764) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 1135023662652096576) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662547) (lf 639588118269378572) (lf 16443662547) (lf 16443662547))) (node (node (lf 10604478608) (lf 1008900885470511148) (lf 9076843038133824847960) (lf 10604478608)) (node (lf 12416630964) (lf 9297978755151535980574) (lf 12416630964) (lf 12416630964)) (node (lf 1728667) (lf 1062934733606715404) (lf 1728667) (lf 1728667)) (node (lf 16577847487) (lf 9002749776382260445198) (lf 16577847487) (lf 16577847487))))) (node (node (node (node (lf 1335443) (lf 3227907) (lf 6789077440436839301140) (lf 1335443)) (node (lf 95119098552453) (lf 900818886352986164) (lf 95119098552453) (lf 95119098552453)) (node (lf 1466523) (lf 9298122870339612098590) (lf 1466523) (lf 1466523)) (node (lf 14832803997) (lf 85222083919892) (lf 14832803997) (lf 14832803997))) (node (node (lf 7453250302387237781643) (lf 3522869) (lf 7305739397988488773654) (lf 7453250302387237781643)) (node (lf 8560118005452542083208) (lf 1135024762163740739) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15503909063) (lf 1135001672419377196) (lf 15503909063) (lf 15503909063)) (node (lf 16577781959) (lf 127553751547984) (lf 16577781959) (lf 16577781959))) (node (node (lf 10035389090457605750792) (lf 3252619) (lf 9002983975657512042532) (lf 10035389090457605750792)) (node (lf 62125695688749) (lf 1008885487811166224) (lf 62125695688749) (lf 62125695688749)) (node (lf 53331750395921) (lf 8265096207105371308084) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194347) (lf 7305658325498614562824) (lf 16175194347) (lf 16175194347))) (node (node (lf 5972877321) (lf 756694358199435294) (lf 1044936275599687736) (lf 5972877321)) (node (lf 65424633159703) (lf 1134992876326354972) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 8855446073854818779212) (lf 135804116066455) (lf 135804116066455)) (node (lf 1103514964915290292) (lf 8560027917512914272268) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 11074183301) (lf 3244303) (lf 1044916484390125588) (lf 11074183301)) (node (lf 88859811084653856798556166) (lf 1008906378532118582) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12684992669) (lf 8264925063722461151272) (lf 12684992669) (lf 12684992669)) (node (lf 843811) (lf 1071941933532561430) (lf 843811) (lf 843811))) (node (node (lf 112709673787525) (lf 3522881) (lf 1098960780235767830) (lf 112709673787525)) (node (lf 59926672416781) (lf 6715326490739862650896) (lf 59926672416781) (lf 59926672416781)) (node (lf 12101532535098593320968) (lf 9298239971626505338924) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1080992019110461640) (lf 1108015258960576620) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1220629) (lf 711647910458277904) (lf 7969822193439333613606) (lf 1220629)) (node (lf 62126769446929) (lf 9298122862643030704144) (lf 62126769446929) (lf 62126769446929)) (node (lf 14430134419) (lf 7896107283534492270646) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946281) (lf 8707691939896383438856) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1286173) (lf 963857187447791646) (lf 9076897063737167347768) (lf 1286173)) (node (lf 135801968320663) (lf 6346436652957855711262) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288981) (lf 698139315229851656) (lf 6510288981) (lf 6510288981)) (node (lf 974937) (lf 9002902897670079692812) (lf 974937) (lf 974937)))) (node (node (node (lf 11208302727) (lf 3473693) (lf 1098959680724140052) (lf 11208302727)) (node (lf 22542605918217) (lf 138549404860480) (lf 22542605918217) (lf 22542605918217)) (node (lf 1564831) (lf 8265042157312772997160) (lf 1564831) (lf 1564831)) (node (lf 7852597349) (lf 91269867372582) (lf 7852597349) (lf 7852597349))) (node (node (lf 25840603750411) (lf 3244369) (lf 8560036937906308562980) (lf 25840603750411)) (node (lf 1062944631225090188) (lf 6420241635954756255760) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1925323) (lf 7527172397661583638574) (lf 1925323) (lf 1925323)) (node (lf 68727060930605) (lf 639585917098639368) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 810733704834072708) (lf 1008885487811190800) (lf 972878680487821360) (lf 810733704834072708)) (node (lf 64325255864357) (lf 7527028272577902870556) (lf 64325255864357) (lf 64325255864357)) (node (lf 14832836821) (lf 963880277192015936) (lf 14832836821) (lf 14832836821)) (node (lf 7584161841) (lf 8707836055084459556872) (lf 7584161841) (lf 7584161841))) (node (node (lf 10551960982613777399830) (lf 810742501865848876) (lf 1071975465952673872) (lf 10551960982613777399830)) (node (lf 466999) (lf 7822203200455068467230) (lf 466999) (lf 466999)) (node (lf 761939) (lf 698136016963354636) (lf 761939) (lf 761939)) (node (lf 1024123) (lf 675618012652552206) (lf 1024123) (lf 1024123)))) (node (node (node (lf 110512261111943) (lf 3227943) (lf 8707601875600417259542) (lf 110512261111943)) (node (lf 57727649128457) (lf 1080976071694614604) (lf 57727649128457) (lf 57727649128457)) (node (lf 116561924391044) (lf 8264925065921484406828) (lf 116561924391044) (lf 116561924391044)) (node (lf 7986815079) (lf 134150821412912) (lf 7986815079) (lf 7986815079))) (node (node (lf 10671480967) (lf 3408225) (lf 8560118002699601379364) (lf 10671480967)) (node (lf 91277957943850287122137102) (lf 9297942718657935556624) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14832738445) (lf 7379517383576880857140) (lf 14832738445) (lf 14832738445)) (node (lf 132507057627309) (lf 7305586267904576503816) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 118208171532435) (lf 89620667170844) (lf 1062977062656868400) (lf 118208171532435)) (node (lf 134702859460773) (lf 810733699129049116) (lf 134702859460773) (lf 134702859460773)) (node (lf 52232641372183) (lf 1080987063388209216) (lf 52232641372183) (lf 52232641372183)) (node (lf 1108019665060905138) (lf 6789068428839538032652) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 15033663632) (lf 1135001675037114412) (lf 9003074085033454960744) (lf 15033663632)) (node (lf 516157) (lf 963857187447767070) (lf 516157) (lf 516157)) (node (lf 6510321749) (lf 738675560569667598) (lf 6510321749) (lf 6510321749)) (node (lf 1949886) (lf 972855590743572494) (lf 1949886) (lf 1949886)))))))
set_option maxRecDepth 524288 in
private def p41526 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x95412b828d05ce43ac9b890faa6e71a5c105928d077e43ec12b82e721d64dc63ac936f88c60d0a9aec04d26d64d7403d536b8046009c9b5536d80f6065c011936ba05e159c3359369899a120a9b3c027237d4d960f28feca6c3443c3ec90fb26c2436c34b9358a6c3443c881936126ae43ac3ec90fb07661a3c102804d08ce06942dd902f0922493c46481e511f63fb4440936385da08fa9b0d1030d1e0814887804d22324d4446488c311f624a4440882d048201ec1c7839f034a008c98f9079205e073409892ab0322156c2d0535f91924cec11f535d906a4d6e45a88cb12394d669469357833e41e29aac1a921f54d4e0e6803925554d46233868b0aea12429a7c00d0cea4d362b28482a697073400680172693159c0b053478f92445a9a2c3b30b2e063c0f387ff26871a649a0c7c9267f497c88b533d801a005c2b4837b02c94cee47d8880a6731ef488c45918b2217ea99bc9170c834acc483400580d2436c03591030d1e018c7f680030002001400382ed262608fc0ec8883116a232c24885730aea063c1d991188c77190431d933585de08fa999c835266322d44658916891b119c246532f898a4afa996c5370b494cae3ba93298cea1962993c6750aca4b02992c0392647073496d438d873e0e32990c7db0f9e43ec1bd9116a63f00a40128f9aa63b1a2c2c08490a63723ec419531980ba022a1e4c69f00c2128a1e3c3c7082e0f2298bc6690d894c56027809300150e36102838ca6270814176823f01c24c4643f930f923e20fa986c59509454c2e008800d03154c26006818c871b1a0c02a824084470a5c269808e82bb088c0ae8389871a10441c45307892a168291ec06d24794c1639487f8a48b1174922419388b21ff20c7c193002e063a3d0c4d90a1d1e76098815e8e231e84324879c8e1b1c44323870ca607103c3ff488b9236222a980c7850f0e35da97fc5130a1a027408252fd8cf208d297dc3b305354be62ad85faa5ef025406752f588ae116c12b52f388aa0f02978c13103191cfe8cf91a30e7e4682487c8b5121d4bbe49488c3122d085e101802d0586085a976c13102c94bae367870ea5d3025408252e7812a034a972c7750f3d4b8e8ba91770e7e45ca970c20b25bf1a8412b52dd8c26185424248a5924e229296dc09501a14b660de81b701a14b5e29c877ea3f708341558020a37f013496351af872e090248ec68f122f119c247487790ee1f443e791ae90ef46fc3ed91fa8f13199410d878910ee245c48e52d58696108a8d4c7bb0f7246a2969c04102c14b46105869d0cb14b3e45f882ca57704e42c88542967312ac95d4b0d85161a7402f8252960f2ce45868783160d2ce63c2878716714b3603d887390e624ac4174897923e225a965c6af047e22fc48352c39252224a95dd2bb258601ea964d2b311b94b1e233848f258b01ec46192c3925220b2472c92711c94b0626792bf806e120a95ec6590ef617ea95dc467040a21ec46182410f4a124295cc4cd0d7d4ade34886c0a56b0f7c1f68d2e924b103445b89351155209641289248917119c24552b39252230a958c203042d4abe02e80868eef1ddc2fd52ad8f2a1fc2955c13102c1036622f87fe81ab035400780d8a553147c08e52a78f621ff2952c1b508a205c40ef52a38f221e2c32c44f58fe61b3c94b44ef89de178427a52a18c5606d40b981dd253f161c94ec8ef10d14a6e31087f2a533137c39787ff08321b6294bc7f10fe61dd4337865882c7058c0088168a52b082401a867706f20a44119408f811e00340465293808211fa40ec00b103a206a429c92710a54a4622e8800a51f19ac23e528d84160ebc1468254a517198410b528988b21fea943c5690ba94a162c984a28ad715642b585faa507026c1808104a50307f430c81f6a4ff0d4c211527d8c36140a93dc34b078549e60208164a4ef010493ac56f02c949ce263876ea4e304c40c8526f8412010c010526d8a6e17ea935c67109fa11f2934c61b0bf5244e49489129c1f383c2fd5267a4c22422932c67900861202931c1e50316006c0825261925621ca92fc7750f6549760998422813f06f404f518d8cfa19fc8c6525b8d361a8c188524780360652432d24710c9496612b869d0d42200292bc6a104a9495639d924ca4a7082c12b5251826e062a927c1310315493626c8510a4971cec924c1030629491e49a88fc82a705640a98020a48b1cec3ff524384161a8c12b4839923e20e2488c91f1221227e3ba8798905320a444f52418c2e48fe21e87f2a47b1a8c12a48eb926a23aa91dc85b11fd2226498888891df209447748f191e2240c4535239913a249c42e5237867e0ca457a46c98d261afa363c6c70c8a1b2291ac20d041e108a919c2a905c148c6224921ca45f22e442dc93110b548b610e843905b548ae1b288b9113724c444d495392a60082914c5af0a66152a913c34b24454896216842b1751488e1548439084548860d98611038d20ae41588eb0b0d487e2258449199148761a483a2a43719d4241490590e222fe494887a903320a445f464390322414321489192362242447c935111d48660988020a42f14dc2b8492f926224ba90ac8b7242724d4432486d920621b2430c43905b9209e4138860a42306cc05381c9023a483e42d8931108948360da8629089a077a905c6d9084217ea904c4df0a19) (ReplayFast.packedGroup 6 0x232a07c05708ce041c12c828f21b61a3c1ca937b110622d446584910aee443c26993efa81e021a9cbc63b1e2244449cb93eea82f082c91e5415840a04a40938f9b1fda024c17680510486503698880e4a72f1a5426584a3281a4c342cf910f2232505487d8297262e4e5aa0ac6950996128ca06859f22324c343e3910ea81b5034a09c297273d503683c90fb280643ec83c84cb276a5034a08c08b281f00cc0cc902ea81b43ec14783c72569502e0198084a81300cca03c1a7205d501626994038342443a9f7c63b1e2244449f784d128014fc69f888c6a8030a5c9ffc03701154fe62b9818ea7e3247c41f80e0a62b0afc889481b8d1e0164102846701260bb498a88231042206c45a88fb1256232c440883d0922090c0bd80e0a7df440c87d93f127f2134c88781a1034e41e481793e700663e6c042812721d63fb49f7809300a6082c34b825504a60efc173911927ee4d429fcc08f011600cc018902f1f36066483c812721d63fb49ce93efa1b6098c9f753f1a1f6096414790db21d64fc4269910f0d1e016423383df0b764dec9e18490a7e3096487d93f107da2c5a9f8d3f920f204a49f88f9aa7fb1a3c02c8467110622d446584910ae64fee2b385d6a7f31a3c02c8467072a4dec4418129024e22d47cd8fed1196024c989817309214fde07293f5a61e231a99dd33b04854fce34986c0a7e34fbc0938feca7df1a3c02c820508ce0bb4049823f262621f444181d9125622d440d88cb092215cc978818d205e04b4015800aa7db436c87d812721d63fb413182ed189a30f49f5d2f308aa107418753e98d821964158872106294f9e018812901094f9611f834325874b0c43d53318d1e016499853e3806204a4043539d8d2e0a3c946c4d1273918ee888928d0c754f1601e93c4a7c3436c998937aa7bf0dcc1fe53dd8b2e0ecc0c753db86f615a43cf53d986f60ff29ebc3b307f50dae1b9836b08454f563098634a35f08148d75387872e0e549c39118a79f06740d49079261a443a9e6c1cd01a14a3603a928d279e3e6a946d3cd251a43aa9e9c1cd03ed4a3694691031c9a4f4c83c8507261a443c0d2902f0cd600f42618481090613fc97c530d8d2a4c329e9c6951c9a067c0cb910f205e131c99184a309b216342fd93d18c66158c2ed530d898e4c329e7c11521d54f367f6810f21d54f2e37f876ca6af1944010528da51a4d5a9e4c467073e4c749bd93c3a67623229adc38f26b64dea946d0eb021e04547f6928d1f354d66991802109fe13e409a85faa51b1a5c9ac8697041639349e190fb251a0a3483c825304aa065c22a8301075240bc2118039039a159c1b98168a78f199c01e84c3278b140424053bf89fe4e229c9c66b27254d5e86d93bf221e43ac083810f022a3fb49ab8f9aa77f4efc87553c3833a068c83c902f278304c401c81cd26914d5e347804b040a4d5c173823f26b74d6c4415357a5d207949ab53bf822a3e6c72693bd8cd613349ddc03d0902120c9dcc4ff09f24ede2a985faa76b1a4c2639284a7674df487d53b18d0e245a991c039020e043c9918feca75f073401c80d0a75b1dd49d5c7cd222d4cc69988882a6f3012c1cb824110f624a4416937900f54ea60269350876f0edc1dd8422a74f18dc8df471980f606a40cf81a500464c7c87d9079205e07341bd879c8c77444438c863aa74b1ed488b53a3832e41e29d0c20b04a94d6688781a926b14e7e34a84c3273b19ac362538580824bb238cc71921f64e1486d939b84ca43aa9ccc56f06f61e7a9cbc7b9222d4e563da9118a70b1a5c9469079270a4e3e0cf910ea70b065c817935d8ace19ac9b4471984f643aa31dd1110e324d749c2910f0c761efc88c51af8d1a46ba9c6c6cf0e1518ee9c2910f0d2a199c9c790db00964e3441a8833116a23ec48c888109861afc39e8765222a43ac344863b05de1c5a9c9c4c30d7d4e3e34a820b271e43ec1469391876209529c7d383270b1a5426384a30b2a164c83c804926da20d441988b511f6246444091190cce1afc362873d0eca445487586850e2a1f0431d90fb051a436a9bcd36b27054d76888935d0e314d8639e936ea6bb440c333935d21f64d8486d93730046009c98f936b205e443c28084850ade4e3a9b9c68f237d4d86026846704161a5c946828d20f209541d89119263a1efc461910f125220b49b6535d809a1f64887936b00f620d445a88cb26f21f64887937326ba06740d19079205e165c938535d877e4df238cd11122264d749b0910f270a436c025938d106a22d448c84c30d2a19ac35f871921d54e3e3e591168e331cf439491150d9a0bbc38c538d8d2a393403d81a500464c7c81784c30cd6120c24084a3271714dc2b6938989f217ea9c3c59f20f14e168899361221e1a549c29359a6b243ea9c2d11326c24e0e0d4910ea703216c43353618d2a131c25185950b2641e488c804926da20d441988b511f62464440936121b60814346839f04814d8634a84c70946164c9b09118a6ff16549be536184161f0487d828d04a61b1c173873d0e5a445436686850e2d4d76889911122064d849ae9110a6fb067483c536980824da29bdc2050d1e09029bcc91d21b54dde34b928ca6e71f0488c535da6d64d7488c93718d1646fa9aed35d21b601349b5807b106623ec44c937320f24dc41d89375833a43ea9b8c6970416)) (q (ReplayFast.packedGroup 6 0x15b4a07531580d64df2365d0fb2222023400284a5262a443c365828f280e01b49fe5315811a444400284a500da43ec986907926da444498a808c8d971b2c788531580da4f3a365d111011a01b49e790fa811b0234022910308ce444498a8f1100ba017c02d907921b63fb4102868f0d961a44349911522320be42c0839f28011b2e98a8f110d96444414b928c8d97440c04693151e22017c86d868f00ba41e40228467222243ec87582630c76220c45a88cb0d961a4c9f65389834241e2365d0eb011a4c54788805f21b6017483c90fb22061a3c022846704c618ec44188b511964fb488886cb0cd24eaa365c08d262a3c44022910300ba41e402f90db04c618ec44188b51232016c7f682ed0d1e006400284a522221afc9d6873d0cb21b2c38b871d22294c560468045001a440c00284a522223934257910f0cd64d742408483205e186c2a993150cf61a5c34890db222a0814875826505de065c11f907910fe018c48f8fed107e043c072809327123e6a98ad103000a12bc887808d001a444433584a50906154c240861b26ba40bc0228e4d0d8a1afc12c873d28060a3487590db0d1e065c83c80631fda0bb4087936310f624a444983410bf613e427b93151f35500e0469103000a1294257910f269e445c3e690faa8035014121536b806e0a3c045408da20600142529111011a4dac88784af28023c429ddc9291075245648f8914a6d70014252911128024daa9d1c7e30dcd4dae7889111000a4d74817936b0d2e436c8758265032e41e433d804d040a1a4488a82ef047e21fc48f883f0cd61294a0c803d1f3604549d181d903ca3fb404980e0a747001425290eb1e224444335936b0d2e436c348911526ba40bc132819720f25064008867b009a0814177823f110622d44659402a6d744440028f110cd643ac2528e4d26d604549dd8f9aa6d743ac78893a322220014252866b0d8a0a3486d868f04b24dac0269419002200f47cd941b1fda04ac9b1809310fa4c4c49581d903fa20dc0c681f70b9606fc94784e5015d506e00890db0d1e119c0f2930b031a0e3c2b9940526f5506672684810906504630d8553281f13642fd5409a5860d029d1d11126ba4e8c817408da1f602343ec910ea80b220c45a88cb09254f9610293e4811b023488153fd8066022a9e0c717110622d448c53bd812203929c9c1e50319023604693931e22436c87d90eb04c61a3c02c8205000a12949fe8fed05da08fc43f891f107e4f04072809327794ff604693931e22001425293fca807119c0c6857309254ff601b93ef824e021a9f6d1190b02124a9e0c10b277b4f8c7cd5393a1b643ec875826300b20014252911100de0a64363866b0e7a1b143488693222a446417791af10f624a444993930906118c01e8343022a3e6a9c9d0fb0ace4da60d1902e811b4da4046910ea6eb094c07a808ea6d3001488884af273a3c42046d0fb22224dd4046911926d219a49bcc7bb222d4dd683c911121f60014252937526db3c441479410a6d3444434b90fb000a1294362828f1e22068c817856726d122ae49a88ab081902368888697041600142528597077e09541478f110346175c2b3902e800b4444046800500ce3fb40308f1100d641e403690db008a4e3c87584c7040a1a54132810f05da4db441988fb11024d8c11e868d0d120e3c88c91150b261ecc39486490d7d4d9634a9392800b0234888910326ca001402f90db00b63fb487582ed008a017483c868f040a0a5c2339379221e15dc24888c911f62204121839f22321a4c946537980be436c02d8fed21d60bb4022805d20f21a3c102829709a6088c08381291f364de481793fd04864ece1c783faa72b196c2b392c0a6f304bc015881a800b4444046910326f2436c3478f1126ca4e5400290eaa72f10e41c5400580c63fb40228265021e4d8c43d8929105a01ec9b58005221d4d8e102826526c54e5687590791e224e540cf910f032e40bc08a934b1f354e567889079033e443c9b593792206436c022939b00f61a3c2338835106622d447d88cb110212440ba937aa7074a0431a81fca6f33c440349079271e01a483c9365051a065c817933d07f6445c1d89394a6cb4d9487d805d20f2500c02f805b1fda017472684d327064de4875810b277a3e6a9c1d0db21f641e41ca93ed011d4de602f90db21f6017483c839500b63fb403e90eb16220bb41f48af516060d2c9795365a1f6440c788938321f6011400693b300d2018c86d8fed034640bc9b2810927823e6a9b2c68f04d208149b5807b26f220cc88c88fb0b2e22042b3937b255617541c781f1031d4d6e33386cf0eca1c2a31dc39526f50236888863b1e224e5c083808d09964d6c14b808ea6b7132c08390fb26b64c348879409010d4d6e083907921f6132c9f7533b8066021a046d397020e18ec78891112206023414b808526b64ddc86d933b21d54d6e31d8f1122224e5c0468297020e0214019902f0446443c0cd9078811b440c08390fb26b6023404284d30066503a9add0fb280a41e4233810704b20a3c86d90eb040a0164347933b010e134ca0c935b0922232447d888126f608fc1c782ed26ca493a9adc57321b60164098935b0321506687d940fa80e443a99dc68f00b20814083800f002200c47cd810b1fda0794082818b123a0b9c1c7933b11915016083940f280a) (q (ReplayFast.packedGroup 6 0x4d7e09c8542a5f315b497c5359840a0be411f53558e8a1aba120c205048104de09b90ea891f119c1c7848f26f54d0e10293b105f24d7a9a0d3430009123e44188b5091d4cfe3e29118a66b042403d4f11877e3c42247c8cb091d4b7e034820b077e4b7a788c0050fa24cfa419c8cb000a1c663408916826f3c4409b88330ae61c648818005033e41e42cf923c9f371f5400248c38c721aba38cc005097209fc2338681009a124446189290352067c0d2882d21f641e481781310f9e445c1bd8719022a3e6c01c8919839a057a419c0051e2204dc48c8833033e41e403581a5205e49c41d9923d8f864462726c20b2479316e07d80209233001478881370b561a9426a883312320a74002827f097231742d585b50b62317c9ea8c5a923324640cf907900d20ebc938483f8aee1242419cf1126aa04da38dc205266904de41f910f1e22393441984a5026e16542c69079032e1c6c8174137a6b23c4441984a5221e04dc9fd9341205d4d66788883f221e43ec9bf90fb1e224da441984a527f6443a419cf11221e04dc419902f034643ec9a0c19720f24f5c98a4833907e443c9ac910f10f643ec41f8f11106641e4035813103220ecc98a4833800a01249bc90db1066193c322869f27b64df488c4833800a09fc9b0883300f6043c9c38fec90670014341883311f622049c39340a6c34c7c9a584c126c148f61d7923ca7131a0c9b1538780ce095a41fc83f221d4d069b18fec907f21ec87d8005026e20fc83c93d7267120fe43d90fb107e436c8818f11009a0014258827f279244640cb902f268e444e3ba8675273120fe09b887b21f620fc83c83af07f520fe00291030d02119c78884b1009a444c2b98491118624a4416887b21f6082c09b827f02d6065c817883f0b9a4d04020807b263e4d2c0e6816906f6445c3db911926471a849c8511390f6444c87d487b8fae001241dc6d10bf504de00286a5053a4c8c83c8069026e1646351859504af13042514137800a1a94151932320f20a74034820b1e2209fc726910308ce1a04258804d10f604dc2b985cd0922230c494882d271240bc098804126824aac010807b263e075404c8590826f21ec026800509620ebc034820b1c9a06440c7801b002204c409b81d9205e4e2441a882d03ce079445a89291fda232c41d810f2762445434e825705ce0c0c070842301263e6c1fb81d12446033c06b81f308da175243dc04d000a12c43408467075e01a410593870ae612444618929105a4e248178131009a39349e8859110f6008c98f809900414e26026800509620ebc034827f1c9a009c03d8107021e04547f68f9b03ca498c9289283060e108c0e881f6a70f00142ec818f03e607947f6810f16522c443d29345a68a4462991c0050d4a0a8c14e932326f301b49bc9314a6fb1edc88b537984160ec492292dea6c3128c9acc593262b4c5488c53239e22065c817804902d6001435282a3053a09fc88184670d0212c441f85670082444c2b985cf0922230c494882d26464d0403d931f039a058409a85a8a68301041058e4d021e04547f68f9b00ca02549ac53238416001413f8e4d0d42163c991807b263e4d2c0e681ff03f2049497a81eca647393408a8f9b277e4c8a889c0052672001435083b1268120fe002910309621a04233827f26c215cc24888c911f624349bc937d00464c7c2b392930906140432d883f22254df600291030d02119c25885730922230c494882d041609fc03d810f022a3fb47cd85a900ca025401c853f00414de69b093d11c9a163c2fd887b263e159c27c929290f700143408467096209fc9b085730922230c494882d119223ec486807b022a3e6c99184fb10f54d8600285d70ad24d1a487c835121e1aba98ac7bd00094c364878834a2231cec948487ba226197441fc7550d5d1c6e2b392930bb61b2e30a940e811b1ca43b640058d960014788808d28264442002c87b273644440468695000a1294726871b20f201ac251930d0b36443c33593148e371c6c43d839f22324e3c38d838f10f6012c1029111011a1a5400284a5276a164c03387b31fda192435f872921d620fc88a82ed0d1208fa38dd11121d619ac38d533d80d64c322abc5570bf51c6e888808d0d2a00142528e4d0e36443c0cf907900d6128c2cd9315a6da24660d2902e8e374c5488c808d0d961c6c0359079032e40bc99e93a48e3721ec102804b262a44643468241110622d448c8005094a444404686950d7e1cf472684a3261a163483c8197205e4f442fd85070a0a3fb488a82ed0e354c5600284a52222023434a91af20f24e3c43d804b040a023488893b5107e019c9be823ca35f01ac2cf84a2907f21fc48f883f10f6012c888808d276a01ac03390791fda043c17680e50126065c7cd934b205d21ee86d808d22221b2c146939e8d971b2c86d91af22321a3498a887b205e00cc87d86cb21b602348888695000a129498a806109464e1c0438107282a43aa43dc87b221e069c87d51afa62a444400284a5011a1a5443d910f21f60184251859f271121ee888808d262a01849da911921f64de436590db2222023498a8061261a41e402a93b522321a5400284a521f619a498b86bf04b206648d790eb205e21ec99d8929020e224c9b0812726fb0bb47f65315a1f6023478893151e2243ec88893cf01194db602084830902) (ReplayFast.packedGroup 6 0x4c4987819110fe0e3c11e420780ba022c02e9127040e0a3c043812914ce48c4289869126f5299e083923126ee299c09892f10372143c27080210c964db2533d23104b240b499d81a713070b947f790ed267243722bec05326710bc697e891c840f0f3402e93450536082c9b1939500ba449c0438107268a4f8c28983cd0536484488593a90fae119c0b590ef1fe2394472a91291f3e40cc029868b012600ac48b88c711964c3c07280e305d60bc40ec818d025a208c1038a670afa077c433881f084a07040eb8982a75b19c42405395879a4d1414d8513272a4ea639d92dea72b4e5488d87c522414e563e387db22514e263b0875b22454d161e6805d247a0a6a893c05d224e48c42898691268a4dee3d088c10d7212029bbc5f50a1d40b68748feb21b240b47cc820505da0144015809301ca20f4987887f047a08fc1c7863d032204b440e53638262143c2708020a24f4d14002936309524c9c3e69126a6c74d1402e83cd053648f4885d107264e1f448855345879a0174002933f2462144c90886910cd6120426c80870252140c9a1c7650d7d4cfe14d923d248502ce0598020a6770b948148fd7204e4ce648e868f05da4bf298ec09305f24c560729311047d490e92191050952446a989c91d0d1e0bb413192fd91964e9411f52f5a5ea43bc13190dea5eb09ac13e90d4a5971a7412952b9a81a090a953c62d0bb14a2e8748761220d4a0e0ec9263871e063a92cd033095240b292bc9150e2d490e25984a7220d48f635184a2a4631a5425152118be2143a59cc68d1671206e085881aa3530144989478984061e2249ac433242124c601c934492571a0c96549298d0e4d0a493c06324c5247e10592589237011c9c4490380964d8a47dc059279123e6233931c8c77016431d48f78f6e46a247ac2032515230633592b8838f06cc0e341db836a076a0f0c1b503c11f9e3ef87e68437080c10d42158406085210cc203043107260d981c8839706cc0e541c38366070a0e2c1b3038922d61e7923083c706d40f141df836a077a0eec1b503b9090e1028242847b081411e449188ce124211fc205047d124e233849291532304454486f918221ba431c8c110c5215e460885690972304425485592062152411c8b5104520d645a8834904323ec41048c991f62322420c8fb1081236648d88d891a3246c468484992362122467c927119d2276493889c916324c4458481f9262207a46ac93111a922ce49a88b2914324d445048df923e237a41bc92b106d205e49488168bdb23e42f648b391ea17b2458c8f70bd91036459840c915f22bc20648ad9162103240fc8ad0819002e40f800a902f205c00548219042002a411c823001546be02993b0a23301749f3511780b24dea887c4af2751440e10592f4a1f7082497e4b0d84162c3210bc663042d247602c891ca1d70194941413d837604f2159c20d0565094e105825284a3082c12841d7836e075a11ac209046908ce1048232845f08241174231841208c2127c20b049d0d561078354845b082411641ed837207b286dc06924ad41e634f91ae9f3701a49bb487b88b24a9a419c06d24850b9602980591fc900160028f9b220620cc02c90db026e0b9402e887b24ae4ce243dcf9b220620cc02c90db05ca04dc145887b21f540be29b85a09f3704dc0028f9b262a443a7f6c6390e2d39361458e4c9f370b9400287db0f861f3c87d9119222e167c34f83b324bd0b9609b800520f23e6c02f923d21f606640d0902f221e0b9499d81271fda013c875883285cb48f487d90790342443c09b84c9267e015c88142df85be104c17253758be21442990c72d0ed548f691e910f267e04dc91e910f1f360a2c02f820b20f2015c02791031fda1a8c2649374a47b04dc7cd828b00be41e491e804f1fda066c8178127281548f691e8f9ba0f2436c7cd813700aa4c8291ec005026e4e5499f910f275648f29cad33f221e41e40d090faa71f00dc262808aa68f024c0725345839a057c00d80cea67f04dc990c833000a4c567889338a597099c96550eba67e3c462648593079120ce09b8005220620cc78884ad221e4c9c88b87d10f6e4d1487d4f11800a4eb487580051e224ce288ac6cf0e0d3c469e78f1121f620cc00291030d0204dc9d585970766436c13392cb22293c46419800522061a041f783df27c221ee00287db1e22443a419c005026e41e4419902f033621ea441c1d903f920ce87581372206001441984ad10f74d1c8874833a0f2440c002887b21b6099c9e491191066196c32f9395222e443c2b7877526421e7a419d103000a099c3408467106622d4441937b02ea4e3a43dc87b21f604dc9d59314877b0ef49edc1e703154f1633893c4a44f115491353d1824e144a12ac28b00be082c586869d06060c2412a53cf826e001432f9327222d4eb63ea910ea757017c1459322a74b22d44414f118f8a446435085971e214e6e26e850284ab09549ccc3a908454e569ca8136a68f4c9c9a3539189b2140a965c20505de1d24965538f8922232447d890d0ebe1aba9c3c037099e4c629bfc6cf2411495e10583bf24ad190632086ae83a3074406b537d87620fea9a0c4d90a1905a61b981cf02d14c8e1059322a22b4d0488a48e39262238a917d22f08c93e6e7cd910e907f119c41f53798d420ec492f53698ab217ea9b0c4df0e0d)))) (q (q (ReplayFast.packedGroup 6 0x31361c7910a825f018409793fe840f081ca038bc398ba05cc5e1420798ba05d4626412f80c2128c33d93cf001604b40028259025e081c08393e3263a44943b78d8f02ea05cc6a194071811081e03080870062081c48acb2902ea05cc58894071585230e176823e825f41f4838908100a20be43a3823f10fe22fc48a890711861c5a005c005001604bc7f2805f247a4dac9d4412f825a002c7ee90e5000a015409794151fd61a3c335939509ca39540478107280a17643638ff90c5a1cf42c08493259214aa72ac12d00163f7400290e5025e4d747eb829703323fa2097d3a91fe20f249938ff90f6e3fda005c00b00be4dac005805f247a43940968005262200dc045828b025e1e8423f412fa762159c9a2400ba1ca04b40059259025e0ff472a83fa9f171a3c17692b89cab0d2c993866b26ba50141c5840f079504be00290e5224e002c92c812d011e041c0948f8b27120014872912700164964096808f020e04a47c593f508ce4d74097933f21cd04be102804f05da39547cb902b012604bc015941f01c939561318e54a7eb013c0478129020e001486c90e927ea3e62a13c4e527293e2e83b907120e63e2c02993f5a72a0bb43b1809309ca03949dd88dd254e14aa9cac03725fb19ac24052598016449c872812d000a096414b9259272a4bf408990e7264e1f3487a5395852e4e2686b935d0332409a97ec005025a449c12c800b052e4964027938921f2439c01b866b0d1e0bb497e92430ec6120411f809309ca21fc7cb88df0252509a9c4d12704b2002c14b90e51cab00140969259009e0e5472a868f0c7622044648493271205cc97e5389a6ba4cfe0cc90289cab43a4176876308c6395292cd07720ea41c483980530d1e044c17687632059002e89390e5025a0014988804f27ea0814a019389011e041ca188129267e4e54411809305da119c072930f118e21fc249824302f2002c01593fb24b150c60478107280600140969311009e04a499f941327294e26893800527ea500c0969311009e09649ca8113271201f49f1933f2827024c9215389809e4e541769403047e21fc46f8897022600dc04380152826024c99f938906820ad406984e525fa509e0ec81fd0c5a14aaa09d4030226490aa01c6830d1e441a9fad0d90952437a9a2c19924b14cfe7cf84a91f31449e03093cf09461914893524385da4c52893c037249a1202890c11325f94396002912121ca4d147f79415094e3faa890c03700be48f4045828f24854396002812d21ca449c92194030cd60a5c027808f020e04a4a1394130126501499f84a721ba448434782ed0b0203949fa8492a67f19aca02804f21b20bb499f910d073e4ae2a02c6930d894cfe33d86c4a24f00dc03092310946021c045867b020e09640949126a1cb0014096933f284e044c8729403009e5014a1884a721ba1a3c31d92fd110223240b98492a8630684882533f806e0184918933f01154fae87c907721b20e54874811305da2c449f58af4a627014c83a9071262641caa17c65b090150b683d90750fb641f2a15d07100a241dc83e907304ce4ce2a14c3952215509e87684a721d15096147805f0111508e105869d27420084a10c35102794bd697a90ff21ae099c873541fa61e002aa0ec05f26d5506e3389390a83315bc90d541580c248c2a09cf99094e3e72872d40521ca129c876826321b950363d9940788ae07b2a02d0f9094e43f2a01d07b094e41daa00c4dd013d4f2672585faa62341f42549076825b00dc096527185ca3f94885891d0d1e231c46588df274a14a41928242a1cb436487c826321d1299e029891d118e4c3c07180e701260bb47ca4823a20e436413390e8840f044c0868f94825b0174045805d025a48c4103800504b20a3c14b90d71fd2439c87c868f05da0144089823f10fe4c3c0728093010e04a47cb412d840e01740378005010e022c083812926224394096828b1fd243fc87390f90ec21a040298917118e237c296862d0b8e176487e412d84b2299c0969283104618b42ec8982825b4354096910b26760e3c93848238b8e4a0a096c2e508ce3f9c86a8f95040a247488580930056232c1c78823025a0642872c259020e05ac00284a320f248f49e7867b263a449487285ab0bb207cc3b78c091b1e358c0d6862b089a213c90981dea1cb0a6c87293c91fde4ff67f887c31ff1439686e90df0f8643929f6c4e50a514f2612c931d00a20bb497e823f03b221fc0c7930f075a039418b809319c616ec7ce531d9fce43548798f9500a24c72988c05d011609640438129020e081c002931127924ea49ca8a6709520b9486f8e511f3d4c4602e93cf20f21fe2893d127268a4c4402882ed047e21fc98780e501263e7c2598f9ca5074a0c7f88feb1fca1d849f2d36312394a0e941852d11ba22fc95993e5220e247486f53e5a51643641728718a51701441768683047d4a0e945876121be1a3c97e928322154f8646f852ca79f1a6c25153c985164ec687f84a921f14ea67f884a91fd54e269ca93c527114e5687484a921dd4dee3408761122e4d8e964852ca68b3fbc2598ff0a623437425990dea5fb0144176823f2622039a892c7610e9e4492893d0ed096643ba885c91d20674f0c88b502d88c64f9272ac343258608f2728c2ed01261a3c98a4a679fd63e6404990d921d20bb4028902d01ca) (q (ReplayFast.packedGroup 6 0x231c98780e505ce2c342894243a04e039c02f828b27ce4eac002907105ca002c81380e7099e014c2528681122e231c987805f05164f9c9d582431f42024c81880e522320b9c5864fa19f3a1f0c7d05119a25a1f0c88e50278016133c81342d385a61b4c1e4510d89ca1c1a38bc6390e2d090e12190eca063014c8d782f327ed409e81390312235409e3ea9026a20b121c289502b8ec21d1c87942e580160b942d5902a85cb0b948819107220a039c9d587c32219440e262800aa1bb0d4c96b507d85621962172c00b20620b927c9d10303d90b967c982e49fef0ebc0c7416f82de245a7f2c5f90a1d1c5e17987169ee315bc24248558c9a1c1a361c4230c7f1b5c1e4c09705650b96172910709a64412172c4c90996446a121c7db0f86439c9d590f681cf002c073885501ce18fc7f38005079204647b891191fba3f9400584c51fd61a3c17284a50aee124446593a50faa3fc431d8fe90d860c8c121838f073e3fe4349925f0f963fda361d3b3048118ee131863a8793039c005885501ce3f94002800b098a3fac7f384a50ec618bc9f240e78016039c1e484cf21b90f26005911f000a039c86a84a509a2437c08980530791039e00584d10016129488f8005123a232c9d288c7261e1a3c02984870d86044c17680e7048641f40b8942a8d87002c87c86c2a0fb41f4073511f8016131426891070faa40aa87ec68304ce490a87cc7d521dd43960ec90818c5a07e283ec1d924c6090a83bc6910cce1d943605071821a1ef47d050318faa1f6487f502b899e13148825027a2363e4e3eb90fc9cab19a49f94c4d8c2a18d25e1c4590845260e0738171048524a627f8484922b017404248858c2e1fb241ed2110c6918fe00584a504b218fc26984cb0d6a0a5c41e90d70fb2437241ec83d1fd23fbc7f587d30f8e3fdc7fc8775189a1eca41ec051107a441499c90ec907b20f42be87d921f120f63ec90e68c7f002c12c84a50c7e3fc486f90ef0afa131488346418c2617ea31fc00b110a0014005864104b2129402784c50c7e435486c81130ec21a0448b88c711be20f4296463f8016096425287d50d864a2c44088c9123a18fa320c00b0c8222163ea8855899e3fba320c0050016131412c84a52856190486a90d902264a0c41ec4cf0b8e260a320c0050faa1a0c12c8641071e063c0ec91210d87133c8764641894a442c31fc4cf2209174e0e681628507245c3a38640825f241c096d2b31239038e367932a80170014096800b01c6017c0978fdd27fe017c91e8feb00ae0964147828b1fe23fa47f386810ec2081c483890b2566237c24885771fde4f8c7b88119006e06647eb85670ba611fc31684e50a5d081e357865f0fb63fdc9938fee825f038c02f936b01c6017c09793fe82df4b24294412f800a04b400580e3025e013c02f923d051605bc1038113122a0204141863f210243fa31fc5d903e60fb46af817317f10a0e14190ff21fa0f263408761122e231c2e393e0850706840cc911b20621f44a0c911e840f439c0d0820682ab055409e4207a1de439c87693270fa243d20b7d1070fae43e2097c05f27fe41f402f923d20ee1a040298917118e237c145942d20e6044c3b092a70a59038e0718fe7025e50547f58fe5025a3f740058005123a231c46f816f011e081c083942724e214a40ba833b1abd05be12c82971251038e09786a5001604b403780050792023c0838bc308ce014c361907121aa081c0948f9301263954141888510aa409c071883d261e231c48b848d0c7e15dc0b7881d005606ba813c09300a605cc24688c7261e237c072832527da4e5272ac1a1033243749ae90268d872f0c002812d001604bc1e4808f020e505448e88c711be144c348866b272a1b0c272873d0a512f0e097941521b243a4176812d20ee013c002800b0792023c08393f5025244147cc8093284e03949dd88dd0c5e149a1e4c259052e0f249898bc321ae06640d0933b26ba260a5e1c053267250a487343c9852e505483b90d921d24fac08982ed009e096414b90f9072a08f443f930f01ca024c0948f98825f002c0968005025e3f747f28ff11fce1d8413383c91fd639540478c5d178615dc0f985d91fdd3956097812d1fca002c7f88fe71caa00127f9c2412786124272acfdd0ec20f247f582670d06395448e811925663dc448386af0cba4f147f943c980c20f227fac1750921395613387610d063f7448a808100fa0f247f5891d14cf231c95988df120e44921e4c2670d0601541e493cf1ff23fd41c682ef125621fc31c9256925350a47f448238ace120a097c00b025a00140978929011e04a4a15804f011e041c103882314ce437c7c990d50d02024c3b08917118e4c3c46f80e301ca14a40b9831909ca13a46c78ca5006e438437c848094cf119c02782052806247453388c5119605c40b693a504860bb406f90ef1f2a2074011802b2052506487a87cf27f643b2494c12f001604b4002942b009e096472a811321de43a486a86811252442c48e88fb21e60e3c95990f7120e1a6492f90f50cbe1d743574e55a856013c12c8915010204a472a902b091a231c95988df120e439486f90d50d021d84892c5290d5e1394a1750e5a21605c4533502b809e15dc4c1902b21be4354840c6810ec2245c2ec88c70c5a4f82815d10b02f6299a72ad10721b243a47cc86832825) (ReplayFast.packedGroup 6 0x5b47cf912521a600dc957512582d6462c8f791251faa04640b69103079a0a54147912b05be45641e382bb072a2b8a892c16d009e440c2698031255e434c9ae91a882db05b47cfd103009e4d749c38b0da352434a0b6d103051e45647cf8107224a05b48c580512486024c5865125a206462c75e826f04c644ac8929158a35306648374fdd80a23f720b6d1030cf6013c8c584d323de05b412c826f0d8a19b4895416d809e462c0b6939d22b21a3c34491d9240a4cf428590d3203201541ca82ed047905b643f930f02da4e748ac416d809e134c8c5868f0d1247649028061267a142c869901900aa0bb408980e527c605b2818c02d05764ac27f7c04f0cbe4c9c9034fdd8126042c9214e4d91ca17b24c1c6770465013e02784c5009e01847268983225600d40454e4d930644ac14a920123f20a447ee404f930644ac02791f923b240c490084ad1fde393412c828722b23e7c2be918a9fdf04a40274e4d9fde260c8958035235208cc21c8e4ca353260c33c912a9c9b3fbc91991f923b240c490084ad1c9a260c8958035009e462c931915923523e7a931c05f011546a613382ed187940c68ec91f92062129c8f75031809e3e7c4c1912b052a19b472691d9009e041c0949030a24b0a5401a805f159140c68c58fd5012640c490286910d893fbe72691d9130644ac01a804f020e47e48c58127203247bc02984a71fde480414a8ff98cda08c27f7c6810ec2245c46388df27da49927cfc127203139362689201130644ac8fc87cf240e1f6c94a91ba9863498448486ae9307013c09391ef231630c48698f9f203247e42e391f913060144029915923b2393426291bb283a46a24c1c04f020e3fbc4c18ff92401260e027810723f2462c259876126f614b48ec88dd117e4a2c4c14ff9806e013c33593950906186c26c81290a0530c6027812918613fbe8c584a5098a13448ec937b240130c610891f923163f5416f82bb186244948f78fef00c200dc8fc81a123765064903808b052e1f3c9004fef82d647e48ec85a70aee129c6524c31a3163f5415d821105be05ac02791f9098a134404191d90b4e48042bb827318612c360948fd4809f00dc8fc804f161a47647fc8fef2402017492cc4d1010d3fbe89580371fba198425686811fde462c48a828b22b247bc88dc761025e1aba7fcc04f23f200d47fc92010fb646ec14889149ff300d4027829512293fbe8c582591f3e44ac01a89149f3f09cc12d826f240245647cd91ba961b00dc02784c5255d260e8ac8e4d1fb905b60498fd481130b54116404f809e4764030816d1faa00c42628086809f434c7fc901902da3f5401891f9090e169c4c1804f22b2017ca12808924020a2c7ee404f809e462c3478b0d11964e944618259011d2c3689391ee9307434c2bb9019009e462c252898324021a0424888cb274a2c348ac826711852c368f789832402434c2bb901923161d840898b3d0ed61cb45868fee930712948698577090e4064027918b23de044c24688c71196144c98793a50d22260c8ac828f00be121c289825328160b9c7cf4983809e462c176868f13053fe60b68fd50062016c04290d323f2496488d915905160a3c7fc51a98fb6480288dc4a52352446c89582590d1e3fbc0968297120e480433086af0eba47ba92cc16d1faa016c92bc031010d449e2bb84a709213fa61778fe923b1446e1488fee82db434c8fc816d2032446c02d9126a237446c8d4c4c523b1446e8fc90d32352495c24385770b4e2b5c2689201231609f413991bb223644aa92bd18b023247ba8d4d1f904b21294869918b24c645640d091bb05220a5c8959201005a0aec330868311ea498448486af16531d848f7416da1a647e48c5809302162ca4252816d03b2495c92c940b04b246a48ac926385163fba8d4d18b23521a3c34191d90996480292cc04f2316018402f91d922b215dc34782ed27e2124292bd12521a52b2634b866d10374e841298233244e08c20b6cb29094a462c08590d323f213148ec85a70aee068456491bb033605b483792571036456402f828b2815495e019802d22560a441bb912d8cf208ca894c16d102d2ca68c5810b01b6028486991f9225a44a486985c9165205cc561512da3f244b492b85bb1651495e8c581ed081e106422d82e10b722bb458e831b15f144b686991f92253169c0309127810e00cc892c19b20dd447e20c82e0a23b19e4118511ba52a44663e79206a2071f5c90050718f92481a7fccfdd24013fc63ea92009fdf06848dd4feb80b6021a7f4c50b24093f763ed91ba9faf1a0c136823e94cf1a3c02c82ef05e120fe34084a914ce245a2b1c30b0d3a494a2abc30b259509561228103031d090e2b18556840f0d5c0b140e780ae20fa005c24301ce002c00291031fd63fe47ee82071fe23fbc7f485131bfe09540cd93df1fad409e0ec81f89fd3090c7fc8fdd1fe23fbc0d08fe89fe3133c00542079fba015c2528259051e0a2c7f88fe91fce1a043b09337040d3fe612180e70016409c86d8ff9099e3fbc8388f9b0f8e3fa2838c24301ce409c00584cf1fde436c9fe50278486039c147828b1fe21f5c7f44243848613440054fa18ec614a27cfc053091a231c9bb930f277a508a172c8630391090e073805f0016129400282e5090e014c813828b27564f9c12191291f3e1a2c0868093122e))) (q (ReplayFast.packedGroup 6 0x1c4000931b121a4d52038c04f1ede0114024804b008e01c48699159203220fc8ec809124020a44902812503ca4ba48c5876b0e922b6c596849504a9000600093118522013c7b7807b0e2f4e2c8c541d580020a440278f6f03aa4064023871700f6441608891ee8e2f075480c92050122480433e8291105a4c6c489890d23161d2438b86ae9253013c7b7819727390756092883f23b20754837918b240a024490091ef0e8e013c7b7811b0ed62cb40d284c123f1242e14291ba83ab00ec1048001107e47649028091240219f4148804f1ede242c80c809500ce008409890d3009224a403d931b121a07548f787470d5e197c882920683ab013c7b7803b107e4764104890b2032019c04a80210262434c0248001052224a403d883111be04d441f91d9012248049028ebd271247bc0ea87470a52139496d4929a7fe47ba485c03b0002462c0278f6f008e481404892010cfa0a443a482f3021e01ec418931b112e24341a086af056a197c87d8381240d000e17c8fd6800320fc8ec804f1ede3af40008023000600a4013912b20de47bc48593ff125240649028091240247bc3a3867d0522013c7b7918b0ed6490c56d8b2d22b213041429310a80706a48dd49298cf20254033926f026a141c9c492f912514ffe02793f11edd4ff61678422921747bc04892010046013c7b780292256009c8379105240e197c083883f23b2481433e82910e8e1abc48588df0a52139493284c123f2067c0d490d323764fee0e68131279b0ddc0af51058cf215bc1c08485018a08d241fd2050122480433e8291009e3dbc243804d220a041c48b91bf118e008c014802711be44ac837867923de1d1c1418529107e197c27284d5240e15a42425105807a4f3488253f78fa2481a9fac567252544662b7911923f14f3604a804f1ede01349028091240219f49fa802720de4f3427291ef23161d1c08d816ea7eb47bc0278f6f240a0244900867d052246fc9f8c11b23150a0e33e82828123013c7b7918b01224e2e08d91eea6274bbc4384091809e3dbc98991d91fde481498991d923160a440488a6722b10246902931323b21a1c0278f6f01220a4475e8065271644ac01491bea717010c564536b80825062989c04f1ede4dac024804b21a64c4c8ac536ba7164daa9e1c66520614e2e04891ef00ce013c7b78ebd27da4f0c0118029004a44ac7ea866d0986120c932938b24614fb60278f6f096a4d748fc53c3a31648148f7874f0522013c7b7807b1062237c02093c30a514f868958ac985122b229e1c4e50cd646a29c4c5070bf51c6e344871aa597073409292f68123462c1489205009e3dbc80c804705e6043c96591bb27d64fb445f92b327764f0c8ac8697051a039404880931faa4f848ec806d282e094c1d5831505524fc40e6803901ae13948f7874f271201ec29488df10614fc680c92cb2376013c7b7920523164fb445f93c322b23e6c99d53eda59646ec9f5804f1ede462c0878047052220b403d804f1ede440c8ec931d20de4d748fc84b523dd4fae0278f6f004600a4013912b20de4f96149866d26df0ddc11952cb809e3dbc9b7802720de4d7496553e1a20646ba9e1c68912050d7e1af93c2a6df462c902829105e6013c7b7810f008e2c3441888970e9a4dba586c04f1ede01ec9f091d923de12d48fc935d267a2c329f0c04f1ede12bc9d4533f8d120094084933ea7bf068c8dd53c38cca08629dec6872767009408b91bea763136c36c412d825a20b29d5c1a320dd4ea60d191f926ba41ba9cec1e521a54e260278f6f09564e7c8ec53878d2a130c98b536ba63a41ba9a2c6890096044499fc2f900f649c6967823e85230a449389201009e3dbc8c5826504f609c48ac91bb22563e6c01f933b82da434a99cc695266f131c362531d809e3dbc0cb81a521a64cf48fc5313809e3dbc7cd933d262346ec965c1a923f14ae60cb90d2a54f3fbc8ec4f9f84b2013c7b78ebd0cda08cc94190d31f3e4a560348ac8a507013c7b7819d032e46ec1bb906ea4e3013c7b7827f231546a62618480a24b1a8c1294291809e3dbc148912b04e2462a881c04f1ede3fbe25591ee9ca318b40ff4291809e3dbc72891bb05223e7e8ac8265231539460278f6f04f6462a148c259009e3dbc8c5827f240219b47cd823321a60ddc0b6c19720dd02261b88088809f013c728829102da09648c584d32402099c8ac805f27cd39460b68259052204a4047416d809e0a440b691d900c213249f1416d852200c4027816d23763944340868f24024564269829724c53946148804f02da46ec72892010252088a728d18b1fde394402f805b22b2406494588bf120e440a728c291006205b48dd918b1ca2022c043828b024645648f79019095215f2728c4cf009d0a46728825902da46ec145915923163e7c8698055052e4804341829122563f5401682bb11ea21c445f88c3203208fc177920524c224247f7850b23b2440e8f78fe98ec212a43574e51a3de3f540278fe91ca200dc267808a9ca3462c08c804500c2017c02d91d922b2394480c4fe9a316013c01b84cf0116017c8ac825b04ce44ac900866d0d8e1b14348876c9f3f3f54027938702da46ec8c5825905220a5c145912b2402456433082bb0d0640c4438887524c222fc44b8909251640648f7876102321abc1a084a91fd105b6027910309a6) (q (ReplayFast.packedGroup 6 0xe042b7883f846a121441bc0cd02c5081e7f8882d256602bc7ea855f008202248ac8ebd0cd647bc9f6891d23b2130c8d4848309f24be2057c55f00822264900883f2832481c05787cf23f102be44c92010abe010441f9419240e197c0449159009e3dbc13690190212024c01280470ace120c23f867909ca44ac057882f00e102be0278f6f004a20dc93080af043206fc103483f811245640278f6f113248041369019094a1d1441692b3240a47e4260883ea40b3fc444cd019009e3dbc08480250abe0104044915926ba47e490291d90d1e12bc8df825f11314816335855f008246a426c855f0cd6010426184830ada46a405085028abf013c7b7906f0abe4f7a594c03b0461157e837855f24022ca48c54fef8cf24ffa594c08922b2013c7b7826d004e4064023810f2516220498d807180e201ea2afc04f1ede009c04491592032011c2af912b04be4c748ec868f2316043c461888126363fbc03d490b8c5e14ba41fc91d23b1157e8c582930cda0004348804f1ede009c04491592032011c132810f263a476434789030d8a0f1644084a5263601ea044c04f1ede022490083c523763e6c869855f02d9208e43982188abf022490083c523763e6c2af481b807e4f922afd0d3009e3dbc9ae934c878b013c7b78089240206a49d4422d851208ca0b7c6790086206a044c16f009e3dbc000869d011241bc116813327bd08b60278f6f01124cea099c069075e4e82044c83f02de013c7b7918b04fe406408780010d3a011c75e808900d204c412993a106120c0c1d783b5084646ec099912b0052198403d882f24c20d7c10c920706ae49da099c03f06fa08b421f879c811320fc0b7804f1ede40648c5810f008e434c09983c50112008c014912d225502260278f6f2032011c8c5810f011205bc41f90d302660f1413f807b105e49842af912b00823e7c47a8fd5056a013c7b7827f039a058c0af801b23de035c3b0846d18c1157e41f804f1ede4064023918b021e05bc8698133078a00fc89643c5a40e197c0278f6f04fe0d5c411882f24c2157c10c83c48abf013c2af8f6e9047013c7b7807b0abf00a41e2d283225504ce869804f1ede04cc1bd933482670104099927482d300fc33b8381046504ce869816f009e3dbc000869d1d7a004400b813304a64e841848303078a108c0b48569269905be000816f23b201b441f8089009e3dbc80c918b021e3af459487d523f2130491e8b2d0a0a075409584ff0abe0d5601e847e86871304411416f809e3dbc8c5827f2032043c1a191f9165205ba1a1c04f1ede12c43409019008e462c08793331215022680c918b01120d541a1416f809e3dbc02393fd22561a04258920509ca05bc8f75205809e3dbc586856726ce41ba485c259009e3dbc03d80290352242c8954f9f8cc240c2586c679008612121aac6a50ee10d0e12c873d009e3dbc087804724021af4144828d225646ec0148463161a20bc4189261112e0d7c1a2920705763f540278f6f007a50649d540898e7a40648c580010d3a022490091ef273a0d0c8dd8f9b21a6013c7b7810f008e003403691d906aa09c444ccf9f22550d560278f6f09564fac03d882d10624acc46f848d0a5a15cc2bb862d23f213342ec4343809e3dbc087804708c60d540278f6f04f6000434e8ebd04a60b9c1a1889926362c34011802927c10226000869d011248149cec72d04a548160278f6f06ab01a49024089809e3dbc13f873d021e000434e80471d7a46ec9ce8251282e4e84184830323b2005c00693fd22560224211836906aa1924119539da376013c7b7827f0e7a043c000872d273902260278f6f008e4ff4895808927663f529fec68109624ff29cec3a90756000434e804f1ede011c1298015001a01b48ec84b10d024e7489593fd80521984487539d9d7a4e749d98fd501124ff29d9c681009e3dbc2588025237d4e76116823106e2191c1598422a6ab1b5c159534d833e47e299ac19d237548160ce90d295b704d42a140918ca6191c3cf400181224804902829115b6000489586610cfa4d549a690d3009e3dbc486931b273930c6330867d0e9230c48184745804a011c99a4001a40a02449008745283a47e4a09931b121a2b6c0008fd5240a0244900867d0522013c7b786af0cb6197c8f78043240e4ecc2b291d90982120aa0ed413105a22fc9028291009e3dbca0e915900961c6c8c5541d81224804902941d28264c6c4868adb240a0244900867d05221abc32d865f0fb6010c90391bb06f20a14119541d8e8e47baa09d34d21a6013c7b7939da73a01140258047009a456480c91d90b2247e40f2804f1ede06940d4906f23760ebc927539d95b6013c7b780011faa0094148939ca69b2b6c0278f6f00023f54012829100924d349cec07b022a462a9a6d39d2256013c7b7804915b600047ea92050122480433e829123de4ecc9c591d90cb6197c9038043282646ec3ed91f909824d32a09d39d2256024490080011faa47bc021804f1ede48141488adb00924e2c32f92070cb620b445f837904660a148c5871b22b14ffe0218482a73b0244900920505222b6c330804f1ede00047ea804923de4e2e012867d022e1d1c487c90f00f52b6e0489201107f013c0388f6e83ab16342fd4001812248040278f6f000201c625b91ee8003024490081d522561984902867d0522) (ReplayFast.packedGroup 6 0x50d6041829ca86706ec0de820b004150c634091bea85f06ec0de89dd004150b615e8de683bb05cc0ee52ad8c3a10f4956416f8d4601b40b7422f86f208baa15c0ad039150a635e829d041200841138658a84f1bac37b8658a84b229445d46d58daa17eaa11c20d04160c3a0c2c6051fad05fe0bf81850041507e2d385a90a6e176aa0ec2af0629506637a86e90cb1505e3c687930cb1505632786450f3d4da622186250df613649b487f4859b19d49b58483019303240eb42c9859a100c16454138866029c0e4540383aa143a9ffc4430fe14cd63129334a7cb10a418d93e4a7f73c5c891826d21c14fde33b8234a7e317ac2a443178e760c4e18b841906254fb603384a2a7d70c649f2c2a705954f8621e86db0fe54f7e39593a8a7670f941ec8cfea75711643d953a988ba1ffa127c065049d027e270809ea73b19cc11840898cde0224385538d83aa175a9b3c673045d223640f88a30741072e446882703954d36153831f05954cee371860d0fcd4cd622187f2a66710141b253318e5a03d4288531d8a6616bc2c353118cde4e32966c4e101d2027a963c7a90f5e4ae637c86ed0cb14aa630b844108b21fcc3fe87ff0de244aa8acc44122b149de05e9276a54f0aa407a873b08ba0c52941c21d070549de05a8020a4eb087414c52198ce2120a903c7a3240b1a943ee520186ca47e641488e8a3df17d428151d9888246ee30b87f083c71144315817b0f4a078c1d1918b914a21a28acc6171fe5094634e8250a2571a6494b511984be44d2882c86311d1440e16d90d38ce608ca844c21d070941c629b85a2a0df127c32c501981ba3f7a7f9c6fd0fe53fc63bb879e9faf051c0e34fd5883a0b722f3c5e709e13dbe3718bbc9df323942a34ebf8aaa17ea75dc175074524a61ad88aa8fa31f4427648ad885e181c0568899829a072a443c0f1062920fe34b82508fa3236442f435f8cee08ba1a1c85b10a10a4616d82ad0e0d081e122830e82db02ac06e831d03c24aa4424886a80ab05b402a805900ae3be202ac16d1e3e015477f416d8092012c026908880e3132ca0a404f80c64862000c7d1068601c4000804f1ede3af4284816d004600a4013912b20de19b497c848282db05b400080710a1647640278f6f23de12ac1038291107d05b600080710fa2142c8ec804f1ede47bc2558207068605b4148882f105a4984959891d122e456431b8289051a462c89591bb206200a41af82191faa481c1ae906f007250623e8c207068605b41488071009e3dbc25284c3099a47648fc87d1105e20b493092b3123a245c24691590c6e15dc105806505120a34869918b225646ec818802904323f541ae8095007a486483747d1a3de12941038291009e3dbc3e8883fa7e201ea3e8c343099a47e40278f6f27d6500a38bd031022a4b32103c00100e2013c1038f6e868701c4000804f1ede0d0c103c04d040d0d0e0388001040e013c7b787170046009c83780251faa0d0c895867924021f441bb883f0ace44623e8c343225619e490091bb0fa2226241bc83704691c5e0278f6f240212c4340933326211b5e9aa84228abf01942b14167887e059a2abc661005220bc4169261117e23d410c8fd7085e0a9c1864343809e3dbc900834323b212c4340802905221c5c8df448f805204549668f9e868701c42858000861b1a0c0258fd7061a09020b6c0710002142c0b6430d8692113c17e889111590bde34186610ec21aba0b6c04f1ede1c5c8ec816d2256000403880af22b21a3c17b804f1ede00a40258291258d0bde03880010a16440c8ec416d80e200040278f6f02da142c953416d800201c40b682078a1647620b6c20700e23af41a192010cda123c186816d21a60bdc1b48371008608c48fd842303d60eb40c542f7868648043368043046505b60278f6f05ee05b2186c48f009e3dbc17b906f004e0d0c900866d00021a4403880af22b21a3c103820905223af4008823306d20de41b892b9003604e43bf86590dae108c18681eb0aae0412247c04f1ede0bdc9ef906e85ef0d0c9008001040e01c40579159007e4f9417b81310d1e013c7b7804b052201c40f29393249e15cc1c78ff28687013c7b783432376068c837816927ed0d0e0008071015e4564347804f1ede012c148834325060ddc869906f004e123c88b823f071e0b9c4938557820e46fa247c00100e202bc9989158868701c42ab834320de24a4869800100e202bc8ac868f009e3dbc02582910cf208cc247930a8aaf013c2ab8f6e840f013c7b7807100c6434c10392010aaf065c837834382d241c217bc00100e202bc8ac90d3052250a48dd420780e2018c869800d0cda4a0c11940af80ca155a044c6530f3d01c62af808922b2013c7b79019008e3aec75f8041015e3fc410391f926ba48041a1912b00520bdc038804f220a3dba17bc66100521a0c023882f105a498445f88f50432246c7eb8241069210bc17a82f71156221c1654343811245642af80411fe2081c8fc935d2402159c0278f6f203219e45868343090613948ec84a523de247408888c711be1d742944ff18abe02248ac804f1ede097c134826d225646ec9f29200840f157c80c804f1ede3fc490091ef02224fb41034ff1809e3dbc80c84b9220a081e10380af1faa157c020804f1ede4064023807b033e06a401490d323764fec8954899a40e))))) (q (q (q (ReplayFast.packedGroup 6 0x2d9e08d8df0921f01343aa865d04fe12c4340890e955f2d9c08a82bf00de037ca14841508420b842fc85f30a06383c9c384e91d3e3a3c021827f000a080c7cf88710a1604ac7038047155d4e1e70785f90be6140c5b38115057e01bc06f9429082a10841708ae902564e1c15f943b289b12dc2858e92a87701040db8b6f194211d4655850b1d4b052470e4e0f8bf217cc2818b67022a0afca14841508420b847078ea50eb64e8e3b88cb09d4b01340dd81bd1d3e1d5413f93fd24de0012707c04d022a13a474f80430eaa09fc9fe800496cf0afc06f94290046105421082e10bf206dc2f9841f1c1e0844101866304e240c4438944d0a064e8c233804d0e2e12ac75280410716387c1b08b67190e02940a08816a74717e42f98503289a09c4331903110ea20e448888710406045415f806f0046105421082e128762abc095850b1d1e3a643ad84e927452abe01181b715d22abc4a284e9014a010440b81411c3d50ee0048047016213a4a1d544d84e2198c8188875112e20e44888115057e008ca2680b100121c5c25286690d22045415f86bf0e7a1b9c4038344a89b09c4331802309d20104a2684a509861c5c0268e8ea89b13a4272928f0aca387c0d28e9ca877381c9c3c50b1d1d383e06f81bb037a4e1c9378115057e01bc20a842105c217e42f9943b0a060014707875b19621af42858ca10956392a9c3d387057e01bc20a842105c217e42f99447287e140c00284e9185d4e1e08a82bf00de037c20a842105c24e1c13d944d015e04ac567544d85124e1ca2a9428a70f4e1c144828d1c914e1e06f8115057e511c9c353e98ca64fa29c3c0af00de383e20a842105c217e42f98503025600142748ae8845f107c2fb8de71bea37b43368697264608ba06fd4290842106c06f83111c1e4e1c138944c845f1964117877ea89b010c34253879c1e0964210841b01be0c442f985f90bee482ca148013083e5134a2b827304de37546e486970cd64c8c32c877f270e1432707c0df05ce50a4a298e0f006e36ec08c8dce9c1f383ca2c945d806e36eaa2dd261112951663a182bf06822254930821728af010c01b8dc2a8a7108420d80df06220b9ca148023288e50b43428663256221d444b89fd0eb20d024fec11b022a37c24f0c3af26151b9670e81a31d051a160208e1306bb06ec0dc81a3032e392471583af0315037ea14841508420b84a23942d01be1d0ca26835d0d0a370c08a86e513c24b0c72249e1a88e513434286e506ba370c08a841508420b84a1480df0e8650b401189e113fa494ca29828d1c9251560d19448a8a7370c15183af1c56065ca24c0411c2550ee274800493fb19ec35186971c96394c026865d0962243a4f0d44918691b966e18259287e09fc12986971ca51a16a2694470d0a0964a1f827104e6094c34b8dd48d0b198c1ae944d082a10841709429288e037c3a186cd285a085c43a89110dca13a46e7835d082a10841709429288e037c366942d0e86198c10b887512221b94274889710f204541a082ef1cca080ca1694290046105421082e10bf206dc0208e1f0a1a1a8c129868516ee02944f084a5098630c474f49e193fa06dc5bb8ca7028201cc41046859c3e1dac14681a31d090d76a26841508420b84a14944701be1d0ca1685f30bf217dc90580231bce36ec3318271256221c445f943b06ba37a4025871a86bb1b343a18de70cc6008c13892b124c2242443894531bea1a5c146835d24a5190e0d48df286bb37b46f382030026105420f80410cd637841c1865906ba1dcc4f086430d0a1ea46fd54538cfa1abc25884b91bde37cc020859128a337840cb8de4a877105421082e1287630d4a248de8a89f041c0fb544d806e50a206fd42d1cb2037c707c0371bb1037e6fc802304e2085c43a883901be010471440df9bf204546fc85f90be6140c75184e90bf206ec2f985f7037231f45e880b101be383c0d281971d5a38fc28685952725512e34b8252a893094c34b876aa8770bbc1328c26a5870bbc344804b06824b0c11f5429a85250e620d87fea85b50e4a168df6a8730aec15f8e56a86750cc17982ed1cd950ce2fc85f30bee38041778e0ea853105421082e10bf217cca148e7b1bd6511c2818e47058651042748e74a85306ec0de926f0836105421082e1286650a4187943b037606f4a249439004151266f48ddf1bce0bb415e942ea87350ec15f841508420b84a1d9429286651244e6864b0bf250e42875449a86617e42f9944b0a065122a21c1bb037a510aa25c259289550a6a1d841508420b84a1985f90be6140ca1482592892512e6f4825b04ce379c7fc8df4a89306ec0de82bf288213a49378e6504b60012a14c50b037606f4a1482bf288213a49378e651d1e0084002868f00b2192c10b848110e24bbe25292eea85306ec0de81b91be21d6ca238de7057a008432b864b0ca219544e689fb09021cb4a1480830209511e0dd81bd24dd5116967807aa88708240105441837606f44f68020a87f50fc12d82711b8950fe72282651b8550f6a1e827304ce3912a1ece5304b639a2a1dc41508420b84a1981bb037a37dc73580210412192c72b82bb04b62734a1c8e950d1e37dc1048e57057627340db896f005a192ca1d89ed090202a42528943237e020c6eb543b8bf217cc28154398bf217cca1b8503090150de26284c30539) (q (ReplayFast.packedGroup 6 0x95e48480df0faa19fc0dd81bd04ae38249378e4e9c1309fc2478c31008e3ab42858e0884af037c48486a504ae1dba4f0c6530e1d095e0dd81bd0d3649bc3de89e10b26095a707c27f091e30c402380491c1e38fc2858dfc8cff27f439e827f1be619f69a893791bce1984014935726362434357867d0cfe13046fc89e10b264f3a9abc07b00924d5a9bcc27f26a206ec0de8209004200fc6f0819726af383c6f25351837606f49379350955f009455753519bce37bc889c04d27f93b0618d8ae69cff17e42864e6f8a1604aa708c2731f3d24263ea8dd31b76037c0048421037610540de926f05b6370c15d866104e63e7c61892611bb224243678e110e7a1abc33f86810d061f243eb8ddd1b9637146ed8dc90b264de2708c671037606f43858dcf0ec2329c4fd8db788e200823cec0410f39278613f8dfb1cba123c618804d008e3b0474d850b1c211f6e3ed869d0d3239ba3edcec10d4239b2100c6cf25a1037e06f8e79040227843ed8e7093c3080406f8e79037606e44f0818b07661f0c7404b67824e04124f0ce2f01be39e410087c31d02066c70b91130f9e39fa100c0df1cf208046db89e1006e371a4f0c279050209b47238e711cbe00fc70b81b913c22d9a6dbc0df1cf208046db80371b8e12dc73a4e0f837606e42ca818c9b6f080401b80df1cf208049728db7004639dc6f58dc726a2383c62f807aa5cb19840218e469c1f20bc93087bd1d02383c01180430082391c70b821906ae0d849728e7e9c1f498401180431c8e383c10c5351837606e4026804b009239cc72f8e2f0b2a06541df83af1d021f147384db78ce2002262fc1171ce908061008e76861b096414082791ce24dbc72342c1837606dc0b0420181be39e46db8deb001206ec0d881bd1cea0084104820b0c96391c72f802d0cc21a0c130820118be1abc4848907121a498445f931b2562086416082b91c1e486496084c11b8e39cc9de87450619383e2b385651c2e0d8473f4c5f8c96129425b84a90906371c73985651e2239fc3db8e808403037c73c875d1ce9037e0dd81bd01be0804010493784a61fc2100cc5f1cee1054210820905b6037c00486671bd639d41048e47005a4d5c20a81b7083e4d742668e170906159473f838b0cca0d844bb89df014e028c058894b126e06dc4bb820b1cbe0824723820104b2383c10c8dc710f2049c701814100a2208262fcdeb0412391c016820b01be4d5c0048c5f04b24fa42528e75286e13447398dc7009a4d4408b882d00f54fa633386bf08361d943ff4c5f8b56317c6e380df26ae4a329a8c20b1cbe016434782091c8e06ec0dc88bf2566039c9a884911c5e3a042b9819507660e3c738825d222d317e6f582091c8e00b41058e5f082a108416d81b704be012c4e6896d18be029c252807b105a4acc261891d1ce54d5e0dd81bd26ad4e1e83b94389d7317e434886950a192446326870e81bf008c00486671bd6105420f8043006e01047238dc71c2e037c48884cd1d7239d408b8e0f1cbe1afc362828d1ce20e0c9c385650e221bec94753878f9a39fa98bc6672685383e7078e730d1e12ac8df4eb99c2e371c0dc867b0d2e1a5472f8e730096065c7178eb90ae64c2c1c79117110223242494eb9837606e40c64c5f9cee17cc31a8e750c5e12d462f40df84b209d412f8e711cbe3e6c34b8e2f0162066c73b40b1899a1b12004d42901be010c01b8e471b8e2444004825904f2097c73c8e5f0cd6133434b86c4801350a406f8e7b1bd624440218e47058600dc6e38023042e21d443c883926363ae473c8e7509d2045c25b80b1001201ea75cc043008213346f58e7b1c8e0b0c70b841508420b842fc85f3083e140c73a928f09d2159473f838b06c2321a707d33d16cf065c71749118082385c01b8dc7034a39da06fd42901be2442557c27f286124466fb8023008600dc020942d1cae375c7138271022a244455781a51d56065c71e8b671d6223d443888bf037606e40d1930b031a3a241c78595075e3a5488b8e6a96cf008c0cb8e3d267a3a54026807b09563a82557c271105e498495882150cb619941ab8eb9155e06947554aaf882a159423e929b0e21244601b8dd7022a010c72b82710082389c011847708ea2444417882d24c24acc95882151f3e19941ab8eb11d72130c2668e951d56443c3cf87751d792446252807b034a013475584c11d291b9e0db822f845e32aa06fd429006e037a117c14916dd037e06f9429045e1b9ca2e490f8126042c05846e79ba60afc20a842105c217e42f985031b9e13a431a862f195d037e20a842105c250a406f822f28ba0afc01185f90be600dc2818dcf0eb613a408c8ae90256515c33180411b7e2abc650850b121e372c43a84a912223754373928f0aca1f8c6ed4aaf8cc613342608dd51b9609cc3408fe924ce085a487c66304220afc10b821b04b250fc13983610d3a375498b8dda84a719a435f422f955e08bc6f7806f01be06dc0dc850b025607da117caaf01be50a40118b671bbe043c4878df50d2208bc12984ab1be1094e011810f009a01ec4179261288e379c3318e0e845f37d4a148013082a1084170841b04b20994138827b1bd2379c11782530cda4fa25b3c02316ce243c6fa8df109564e1c12c8265015e37a29c3c04d00f646fc41786370d1e49846f480af0512383ea1692b11bcd) (ReplayFast.packedGroup 6 0x121c0a185f9024e143a373c1bb037a27340104643837606f49378df10286037c21081bb082a06f416d80050576250c2c8c03700410d767328df10286037c21081bb082a106c0de830f1c0e0bb44a38021006a0b6c00282bb15bd095e2438e7e82870d746e781431d1e013437380df13fa37c412b86430bf2143428788930e2a3994057883904b2164400248938286037c12b8643001210840dd8415037a129431c926f05b51c5613293728dcf06ec0de926f0d090d761ae84e501be095c0a18643001217e421081bb082a06f493782db0e290d760dd81bd06ba1b9c9378dc290730a24057471781ea04aa373c35d028617e428684150842084416d8dbb01be0aec00482570286190c33381bb037a1d94348935b0d7e11c455780208c73199c373435d8012037c12b81430c86199c21081bb082a06f41ae84a5095649bc16d86391d2e1b9e36787650d2220e438446398bf21c4c286435d81be27f412b81430c8606ec0de835d1bde18e413886e68c7306ec0de86390dcf49bc6f34639809a002433380df08421054108802905b601ec41688312566237c4898df90eca4d6c38b891d1bd10d7631c80df06ba09c420a842104220b6c44989fd028629b4a208ca1008211d437388951c3929b620a842104220b6c06f82570286190c0dd81bd14da00844f486bd155f1d8c4fd4a6d882a108410882db01be27f40a181b7008211c423d8b6d19463a9444ac271004a01342c84893837606f44e68c2f1b6e30b21aec0df04ae050c32180090bf210840dd84150be617dc0de944705b64f24449943f04160d74a2480209127013401289fd0cce4ef403d8e59105a1d949ad92b311291b9634b86c08c73037c12b81430c860aec31c882d25661b94a23889292271d3c29448938bf217cc2fb93c91c920134449828d1f364c8c71588f91cb91b9631c882d2566037c15d82b50012095c0a186430cce09ec37293bd288e39643b2935b112b1c5c449c91d1c891c5e34881bb037a082c01084710d7d1c569ad850c8dcb0aec0dd81bd24de392a31cc0df0576095c0a186430c72013402580491cc6392c71994431f3600fc372463981be0aec01289fd04ae050c321807b04ca09ec31c8e631c963a0c7cd881b1c66065c70e463981be0cc413d8265057627f412b81430c8600240dd81bd0a52237495989170d0e49bc7228e590c723922321cdf51baa3a7c74989fd009a12ac01281bb037a49bc72982710b234e9c38b414384ae050c3218dd5037a06ec1058021008238940cb8e3b0b2229b2321c009186250e231cc28d20ed158e3218dec8a57065c71a414381be06ec0de81431b76373c6e281190a5618e46ec82ef0d121d3c9378dc3005a0aec1a08895112649844898fed256114ae06f81bb037a49bca1f414380122abc33380df02860964132827b287e398440d93391c2a069473341438a56050c6f4804b01be27f40dd81bd24de18e43428df900f64b3c38d452b828637c455784b51be64d7499e945082872abc0a1852b1cca12d4733935d267a38540cb8e2c8a57050c2528aaf0d2a18e425180090cce14ac75184b50ac518e65578c310011158e756935d267a158a295c04b082a10840de81bb24de0b6c252802501be27f40db841b03721c4c177871b062221f443f9261112e237c31c84b50e9e0d0415d81f91c9e18b42e5852b09ca11f231cc1bd037649bc0db8005057608545b2942f028e010470f414381be27f45578695001210840dd8415083606f493784c305b630c40a1804b009238b483c8800828706f40dd926f004a199c03d882d1226050c7328e6d1c8a1d3c38b86390c6e1c520a1c02500f620c446f882d117e20bc93081bd037649bc0db82050e36396415d821513d627a45b68021008238a435f81430e7a207405285291d4530c63b29364955f095c06f8421037610540de8df51baa3a7c734811504ca2abc759926f05b6394c14e82bb1cde2b3a557c04b04ca04540dd81bd0e9e0bbc38d887f112e0d0415d926f1ca529b60d28ea8926f09ec74349099212243c572831f1641243e18d832915dd242656f8afd066a2bca41cc4150be624da342c029004a379a33fc04d258a443a33ec6910d7d095e004867d0d9e095c25280df084206ec20a841f0bee06f4338926f05b619fc6dd8dc31b9e0aec01682731f3e12a4259811910ea372c6e988390d36142c9e78dbd0256164c487894309ca196423e870f0f161dfa33fc415084206f40dd825724de0b6c33e84a501be06e425c827f096e12c44fe8e9d1be24c7c0028e8f04060aec7cf850b279e21c40958e070b2a251455e8093008e44a471a467d837606f49378257094a037c33e8dbb1bb2370c6e78749057609cc7cf84a90966046443a8dcb1ba6225c1a082ef1b8a48f42c987bd1bb919f60dd81bd097209fc25b84b113fa3a746f88ea3000a3a3c3a482bb1f3e21d444b834105de39941058591004238d402081971c3d158e71481971c7d095e06f890904fe1f544fe82571be637c43b0867c84af06f40dd926f01be24244fe87d5155e158c12b8e0f1c11095e06f890913fa2abc2b1825704fe1f5435281bb037a393c0028761098229b463080210d0a0a7212bc0df121209fc3ea89fd0cfe009412b94472862158e13f86a50bf217cc2fb93c9091e30c4025804700923a5c7318e051c6602bc2b183af0545))) (q (ReplayFast.packedGroup 6 0x39ac0bb80a1047a30b62fc85f30a0612ac25b8e951d6219ac8d48b67801a002211ec093021a011c735823d1c7a00943a2882d01c20bb473d423d9cd6011c11e8bbf0e8a20b4959891d1d2a30b445f8241071e2d9a616c6830d1a3ac475e84c320f12efe25584b7096a3a54758933d1d552d9e41692b3037606e448e8e9500d6062a40bc2f90d124c5211ece6b02ef099473d40e1840a4eec45f823f047a038431e8177102d2abe02d800894db12aca2648bd80da449243ac8b908c9210644588bc8e9b12a49bd4709837606dc9a4463b8c76397c13f8e688c7709941368e7886bb018428743459c22516c1a0421789564ef20a1ce3d033a3a22076c12f0146003421084151b8e0d746de806700ca018c6e58dc51b8203b40a182e10e121d3410b82931b9218ec1a2887e842f028c0068dc706ba36f403280ed082a10840a182e10e1204bc6eb8dbb1b86085c43a8345912e0d146dd8dd7057e17e42f98dcf0a061d6c2748cb0868b36ec6eb82bf0bf210542f9873d068a373c28187f309d2201c659474d814600346e3835d1b7a019407684150842050c17087091bae36ec15f80671b9637140318dc103722efc7fc8dc3042e21c445f8171222d1c2612c8ff9287d050e6e381430e121d346ec470981da1c2412c90768e131b3c076869102861cf433380a306ba36f40318dc100ca37140338dcb0032108420a85f3108241dc14982db0e121afc25288fb252e3772420c0631b8201946e280671b9637241ca910b094a254a0a1c0ed01460d746de80671b9601946e2868f00c637046dd8dc7025e0114006841b083e17dc5578a6d0576050c6e182931b920f041ca8b670eca21046e985a30aee35425b3cdc51b8e3764177902c955f17e412c90770a1929b607680a306ba36f40318dc100ca37140338dcb1b8e04bc02285f713fa37643b288411ba6168c2bb80ef167921060768953094a21024fec2ef28121c6a4a9c667112b1a449a1484181da028c1ae8dbd00c637040328dc500ce372c6e388fb14ce37746ec86930eca2302076c0a306ba36f40338dcb00ca371434780631b8236ec6e3812f0032375413380ed05de37646e784a911f6377434c88410d9e4cac6ed865f223521066ea8dcf1b8e1d846dd85f9084210542f982e11bae140c15f84e9274503b66de80651b8a371c6ea826700ce372c3478063008a006411f887f117e225c48386391bae1b9c0768841112a373c133868f1fd2299c32f8dd91bb61b3c34c932a912b372c2548dce908337046e28dcb0836107c2fb8ddd079616a42c0839f19951b9e0db8643837207da1aecdbb1b8e04bc051804501260d746e5806d1b8a190c87e8dd48c87371c051835d1b9601b4035841b01b610841878dc505da190c4a98dc11b76003420a88410286199c373889505b5254e6e08dc50836107c6e483c104c60e5461c4895a672206c6e9819b1b7d1b9e7fc86e69083190c6e380a306ba372c0368dc505da106c06d8421061e36ec006841505c2375c7fc82bf0dcf50fc61346439b8e028c1ae8dcb00da3714176841b01b610841878dbb025e105432182e11bae0afc0958ade8c87190c06d85f90dce1d9428846e786ba372c05184990c86199c1ae8dcb0d2a1afa321c25901460d746e58dc700da37146dd8093025e01146ea8683248518e615f875506810d7606d887c82870ad415d939d1b8504be0a1812f06ba27f46dd4493837606dc0138685279a37821aec143025e046408a8dce85ef1a3c2494143825e028c02d81431bbe046470341438216044c6f8412f814637ac0978e03021a39d2097c05b18be371a06fc0512485028e0a180a304161642051c1430842106c0de81b90146037c1888b6681bf028c09784150842190c16d835d01be06f40dc86e70cb604146f786390e5a046457782f70ec23a4a373c0a3024e050a31cc5f90be617dc6f782bb2791028e20a84210c860b6c1ae814301be18e405194330dce0aec2c88729155d1b9e72282ed1bfd028e1ae80df0c72046420d8421061e04bc20a864305b600242fc81b70dce27744b982bb0146392c7228dff00a214440728841110230c4722943d2516394a373c1430b2306ec0de85908c73050c0dd81bd0b2200242fc814306ba106c210830f025e37bc3218de701be37a412d8ddf02260bb4288864b139e251c04193cf140e4cbc31c8c311be918e60db81b9096637cc2e581f8825f17e4243850f090e1054210864305b60d740a180df001204bc73f82f7287a04640dd81bd006e008431c889512a60aec37380831285254e08c81bd0372394c3b08127020a1cb44b04895837606f409389528c73105420f84a50952129c90c8e531d5215942b382bb1d6a38941c5836113bd0bde00481430cce3ae43b284d10d7d04be24385f91bd2379c0978df509a218e4286412f84b612a409782f691271cb4188487d8bf2121c2874643828606ec0de86428e73134c362435d828606ec0de835d0c87082401a802086bb0d747328df10286037c210841508360b6c00282bb04b6049c1878e0705da309c040942e86bb190c7478df101be196c703810b06b9196e210841b037a06e4082850b0621190e7328df101be17e40de81b9090e01643478643020e042c70381050a1a1ce439682e7288e001412d823f10fa220493088c91f3e40c448e8e9f0cb6129435f46438c86) (q (ReplayFast.packedGroup 6 0x14a40738133036e06f406b92d9056a041c18688f510f24c6c03d804b008e0494700430da5b2041c00481bd036e035c16c82b5040a04cc7238e450ec2012c4fe807b1cb220b445f891b061914a624780e7001206dc0de80230052009c3388501278a121406b84c105b2393c709856f0f9e396a186c50b0619123e073806f001239fc367867b091e008c01480270a0206dc0de80d705b2384c33893c5090a159c26a413781ae0b6409b448f801206dc0de803d091e041c294448f8e12123c7474709807a04cc08d8745105e01ec022804d008e1c240928e048e8b498408d806f026600242fc81b70be617dc0de86710a024f1424280d709aa159415a82d911ea4f2472d804d0d02197c03d930d1fd11c260de81b9009a012c0238e631c0a0c2c082467b826600240db81bd1ce60134340867b071a01ec417931b24c22434384850101ae4b94357873d155d1c260998009056a0b6447a8e46871b06dc0de838c8cf7041c00481b7037a00f4294c50101a1124e98988f4891f04cca18430d836e06f41868dfe871b008c0148e47061b140416c80d681cf50e4051874500ca0c34097867b01ce39e47498df51cd2009438a40e7861a1d1433d80a300c60114006812f02660e34440931b119201ec01280271bde37946f087090d02039c6f9438d82660c343a284930cf6002436780a300c601940228019025e10542f9838d0d0246fc48b8025118e19c46f58df11872237c3b08699252e4434294438d82660c343a2867b00121b3c051806300ca011400c812f0bf217cc2fb8e731bde398c719848f071a4f2474d86730d32318432c467b94da3a7c2588e8e8927002436780a30e8a018c032830d008a04bc33d84930146006400486710cb119ee39e81330d3219ec7498def1cc638cc7478e9b004a12dca22838c8cf704cc61c80250cf624dc7348e3b11f63ada33dc67b0962444c03d882d26364acc48686af0cbe32847168e351672390a650c67b11f2039c72e8eaf1d8606742b28e8d06f2505261ccdf51bca37a46fd84b111f5124e051874500c6003461c80251bca06742498dec987304cc09780a3008a0c343a2806500c6318461c8e79126e1c547344c619d2637bc7318e331d1e009425b807b105a22fc1c68e9b0f921dd474c4c5f882a17cc94b8c3d88361ff261cc681096204bc09991be978b1a3c48140e381c63ad249bc4ab1d3d1d161868fe48c771a2438d823f05f2380a186c06f0146019c09586e681c3381c71a8df11cca0c34012809305da0382186c07b0e8a124a099c00904b230e4186863b126e2f14051806d04b230e41868937178a028c31d8065026524de49b8e7904f2391a49bc27f04e2394a099c30d0bf204cc28a430d98720d7412c80ed1b8e37545e282731b8504ce61c82590c761a7449b8133061a09fc1388e3b1ca619cc5e280a3001a08cc1bb81971c490c3661c82591c5e39e413c8e470ce62f14051800d061a065c70b4937926e0a0413f8e70926f24dc73c4c3984b24e1a5e2c03b178930b6a1f8e5f1c8e097c6e34bc58ce60b641184bbf8246028a1aec35d16cf003401880a2955f10542f9870d0e1619bc3f84557837606f432a802086bb088c12c8085047b04a405142238bf2016c1ae400980123a820bcc107011d0386070882c82ef2b840568b04825b15943cf400982ee00246fb812d0842105416e8129028505de6eb817702f108160dd81bd041601b40104179825a395c0148e7b04e205e47068111008e01ec41888df037a00246fb803d036e108420a82dd01ae13947d041b185ba050a0bcc12d001237dc210841505ba04940a1c1b7037a00f4067412d837606f4937812d1c7a081473d412d836217e42878e7b00b6375c0a18e6b03623a540bc80091bee046c132812d008a01ec013819f1c4e4d2c755420583623a540bc81431cd6018c02e8e0d1bae09942be41b180d638f40338e0d00c2375c0228179028639ac210841b036239ec18782ed04ca30f4260819f1d5506c670681111c7a05e40a18e6b001237dc01d825903623ac40ce8e891cf60bb448d876110fe220444b931b068201ec15a802721f60ddc71341b19c7a383473584210836107c26182931cf60c3c74483c105da0e54664417982f2375c0bbc4b7096a2efc7588eab1c7a4d740bb4179a88e12940048df70076105420f80611d2a12a42538eb11d560a543368ff9272a4d749a78233018a088c1c341438bf2050c0328c3882ef065c7134143801237dc01d94428013028411e8e0d185a317c5578dd702ee06c45578dd7022e08f470680a10aae3ac40048025009601ec41692b3117e20bc10285f90be6028428181b70372019c0318e951c7a050c233868f222e1244149817b02f22f145a380a51039155e5578dd7022e0094025807b105a4acc45f81b1047a38340dd81bd0d060904937806700c63a547fa8e3c83632abc6eb8025022e08f46dc81b11cae2d9c75884b704f219846308e6b00964e2c03d848f0aad318611e8e0d014201940044b67847a38340508b6718bf39ac03280a296cf395c6168aaf1bae097c5b34c2d955e375c0508c2c96cf2abc6eb804b0cd6009408b85f90be60284281807b105a4acc62f8b670901317e261891d1d292abe11e8e0d01422aba11ec23d1bae036c2fc80a10a1e0184004423d81b617e4050823d014630e6036850e847b) (ReplayFast.packedGroup 6 0x422c982863780ca4b8217fc5631ab613dc6b0845d19a2117c5fc8b1701ba116469784470836103c389872f0e521fdc39a83911ac6148431b8d5f0c5605ec0f0886b10d221244488853023a0bfc05080a91726075c0c7813f0c6a43042d58397035518de58b8d5b1ac614841c88cd117f2037431b85fb0a123ff231bca470a7a196433787f10c5f200c6b245778f0642fa2b1c4f71ac2136430a85630aed15f65fc8b1701ba18ac0f0886b11220bf41538c93019a07da247c48f0a2115de20d85fb243215be2a986348ac7185426c845d08be106c007800d020a14443d093cf280618d2294c04125f24862293c705253513de22f84cb8c5a07f2249c0a90391123e97480670a1912364028d648817117439587fa874f4ad40d543a5843a0a8a1c8c391074a2c5c1958d62874b0ca41938b2c8723339c91b8cd0871b117c0f6434188161124232839105f50c3601d82d904690bc627b84fd0bf5095e1429322847b04949924223874e10141d2412f80823dc2076c071099619ac997939501cf186c26c926c81c717242e385bb1b1903861b0821880ff1a7c94240458012038403f80ed01c601149e38dca808b011443e40e380fe038407180ed0012039c26a93c481cf038403f8dcf1baa371c3b080451b7a044c0768133001206dc0de80e7040a3714176928b10fe140444b80d7056a0d02073c03d01d90116070807f01ce019c6e580e31ba6018c6e080651b8a1a3c2fb85a3008a371c0998dcf094e299c89388fb1bb2232c6ee93a50d32445c1c7925f0f96376a073c0e301c201fc6e980ed026606e409792e905ce373c1118dc50cb6372c25380e6844704bc293807f01c203b42fc856f0a1904be070807f024a03b203fc07f025e016c5df412f80fe08f40308fe480ff2d9c004807f05e2028a03fc22316ce038c09980090bee018402f807f00b601742d18257025e0bc628092d884af106c210830f03722b4455d8ad702e638bc71682ed1bf9088e5b38223010d038e12b80e300c21324178425781c61304070830c81c7095c07080e3061b00249e280ec84af038c2fc825705e34f8c05140e3899e038a12bc05b0a1d039e02c80e681c7129407180e1026600240768dc71b96095c01e85011b8a4b642be81251b79095e6ea8dcb0d02082c2528133001206ec0db81bd0ce200f42808021090a035c0228567056a0b646df8dc3005e124a071c4cd01c60024333867d1cfd038e00487651cfd038600480e301c2129433388951cfe038c00485f905e2028c03382570a210bc607084a5278a0022070c30d01c20bc41c68008861b038407193c70011095e34a86670eca126435f40e18a5204cc178830d04ae028c09780e1091e011400c800901c6199c6f7802500f620b445f8fe500ca398c38d8e970d9e1d94348848d0e0d14a609982f1061a095c051812f01c2123c00480e30cce46a2070c0451d1e081403580671c6a03840ce8e84891f1394051812f061a0bc400480e300de108420d8529091e0814033830f02562bd46189432891f028c022812f04ae0c340718133001237bc4a9802500f620c446f848e8a5313940518045025e095c18680e30266130c2668def1d22009403d883111be1d8c485448f92263a5a12bc0e304ae0094013848f0d0a37849ae881b0ac5123e00482f1090e0e362fc85010cf64b6212bc257071a002407186670d9e1d9424785010e0d149e0de81b906160194082448f85e20e34004848f090e17e433d448f836e06f40688705019d12363678c5e871b028c0718487071a3f940318065009a04cc097807b105a4acc186804d0e2a12347168577099a399a1c6c0e30012254c12b430d81c604cc004830d1ce6123c73a8527071a18ec73e8529014618dc317467b824a143a31dc0090a4e39d41868e73091e04cc9de93c51bd518de3499316871b00941c68dea8a4f038c26685268c5f3a0431781111c0601940318e5f11f638ba317d3711d01149e73a8009061a39cc247804d01c6199c09984150be639dc29480a3025e37ac00c8025277a01ec33f8e7d10623a0436787650d22237c94b862f0e0e1394293452980120bc41868e73091e013409981b7037a0e3428080d725b20ad416c81071c8e01ec4179261274e4ac2247c4ab1ce90c3618684a5091e019c70182f1040a397c02580e3026600244a98e7d0c760be443f930f278e04bc9a38dea861b123c0338e0305e2081472f804b01c604cc004830d1cee131c4a98e7d267e37ac1c693451ce90c36247806b0619123e0718009278e028a186c19f1c5d0bc6006803d0145039e34782f081c7002407380e3094a4f1209bc20900760082071c13701ce39e40998009037606dc0de8671007a14049e2848501ae4b6415a82d9020e394c014830d1cd2082c10280211d260114032806900f6382c71d882f105a498495992b1235e23e43328eb31d6e1f6c071430d8052041c037804b00f620bc4169261117e4ac438d86370cca3acc4818eb51c16159428584d4826f039c0378009036e06f4186848f004600a42808136891f0c3424780e70a5215bc33d452981ce123c294856f807a0812294c48f061a15bc0dd81bd24de00147518e751cca1984294456f8266011403680671cea15bc732467b9cca012c73a81330a1615be703810f288a246a294c04b12550c36073803d01ce0024280848f040a)))) (q (q (ReplayFast.packedGroup 6 0x3a8e76f8f73022e3ff2750cedf1d9a04347964e9d892a1432749c611112a05247494e9b80b63a540424e978d261fea74ac00f02093a4e88292289d231ecc32486c086db0db42114e8d91422162744c4d709e13a0e11c83db1e393a066dc8d80872308ac1c84e7f849a0c4273ec13f071536e66dc8db49cf7041c0fe4915a616245273cc2a91cbf116c72f4e7382e20e8a738c71305f939be394876e9b83187c6e0425188b21ec4731424f84a2093a736c0cd1cd7188c9c84db9820e36e2127c833049e144a734c10703fd36d64038db4923f117c48f4e2d9c5a355a733c41d071539963d888009cc71ca44004e61911621aa72fc72d2491397621e8e329cb748bc0e14e598806119272bc0db03b5394e37593b09c9f1cdc9484e4b8dfe0b7a722c8111841390e42093e49bdf1bf499a42fb85f617a40f046a1a22237bc35083109c7f117439b83110d42370a704c7a32221247e48f8e091b8538f64088bb89b6b20446da4e358f464c12719c6fb253538be21584929c5b31d411c8cf89c571ca42474e29892a144a713c20f1bf5223e156842285f706d4909888f05f622aa6fcc0cd1bf103fe22c87fe81f303fc07c4e25a42a077a3a2d24d09b203fc3a24e1d88a6078262dc10118b5055e0dd834d244503de07e80f68193055c0644d8d81ba114c6c64e17a7ca3856445885e989f0fac6274e1388b2384639487fe9c1f1e641c34e0d82a2055c0104e0b8f320e22627c3d9189d03e607c8020923f4b7c48f8065071938262af891f00d207b2703c1750355381620e8413084237da701c41d08260e1207bc0f700412fce6a7817317e538061a7877e84630e141c3803f046137fe4fb865895432a8432c4dfd89be1b626fdc34d00410bee17d839b03b537e631181d69b771ebc6dd4c3386720ccc6194def862237bc18a45f989b6137415941438be617e40a185029bef48d483e84229beb11342248bf29be700ec7fc4ccd889633326f8c065264537be03293a09bdb087414e4ccd889233326f5c34f084537a632486450f650b8e171838a9bcf08ac16f4de5a42a11926f0c03d0909377e00d81909bb70ce41938c3e9bb3016c1c64dd7900635fa6e5d24519b1371e06681fe9b8b026c159422984520b7a1b4c3690845370e22f88009b83056c0eb4dbf8872188c06681d706ee0b7a6dec7370cb136ee3d486589b7313dc0fe4db7855a4ec26c6c62b03c1332e06e81e299431cc49d84c6188ae108a62fc17b187318ac0ef4c318c22504a171c41d05c52efe17e888f116d1c9e38f87250cb1169e24a85a68e431c84393865882db114c0b64837807220da5b3c0591f15205e02888168e9b044c3a64ad7836e4da22f0c5e127e119fe257867e850712a41414abb8d023fa2144c28925290b3633a82cc81c31994070490f864e243a0eec62b03b902c633580b0955f10c47eb4a6d88724222533c0632725000e02580029187014446149538866240a17fc43705fd24de30a9390926b01749784877886a4cea116c66d04591f16133928a8f8721dc3db87c50f8646b2186c673061904be33a812e9257010c88e491d8c4a4ffa48dc4d12729244e036923c9217010c87d49038c1e50aa47dc60f245e50aa47cd265278a0b6a47ac15903ad22563048149086e071a43ec24525e52136214833308c90b3623e86230599212630594128927183c24947db88b6040c0f647cfa2e2067c84847458a1a17ec38ac69f0b32128a384c17124191a1639580d88cfb061ca03467ba53e077a32dc419081e0b7231dc5110be218d22bec62b02e6077a2b1c3371269081e22a82068a6b117c3fe44f78e5203621d3c41d0822087416e439188723f541c242ff8c2207220a7c3a708be111c22e85631abe0bfc0a7808d17f2334458b80dd0c5607844358849072218ec29a87131ab615f49c843a788be2fe4223845d19a22c5c06e85631abe18ac0f0886910a61164697817b05fe053c27b8d61081e02849c88d5b01522e4c0eb813f074d18ee6688bf9162e037429a8d5b09b2123c281456385fe053c27b8d6108ba334422f8bf9162e037422c8d2f088e103c3f98d6502e2076c43488250c6a16ac2e58d5d256a1e0c2b185779006358a2b1c729260a481c3b34535962e0e446b1852102390bfe27b8d6108ba334422f8bf9162e037422c8d2f088e17f430c86150c2e2e4c17f8d5a829f13dc6b0845d19a2117c5fc8b1701ba116469784470ac6356c0a785fd0c32185c5c982ff9aca02a421b81c910b2484c0f1c17103b5053e22e8cd108be2fe458b80dd088e1164697817103b621a4429886b1092078c0a782ff0ac6356c27b8d61081e14d41c8811d014202a45c981d7027e1164697845f17f205c41d3c6350b560e9a29aca47260a18d42c985970f4e1eb42e592090cb250646ae866f0aee35920f1c14f05fe158c6ad84f71ac22c5c22c8d2f08be2fe4523845d0a42358c98286350b26165c3d387ad0b964bfc28992090cb250646ae800d0df219bc6b2817119264b9c3c180ab1f21053e2b18d5b09ee358422e8cd108be2fe458b80dd08b234bc2238d5f0c5605ec0f0886910a62294477863b0a42358c98286350f4616ac2c3858b0a6a14cc0fb92b5037e078c0d581ad04460d24013814f123a4acc426463b85fe117c5fc845d19a22c5c06e8d5f08b234bc0bd818f1fc642f4848839105de) (q (ReplayFast.packedGroup 6 0x104c1c55135a8ee44bc89a82811e3551dea3b8f3104d63caaa3bc26d04d24582a3ac4a30c9e150aa39cb0d0715309e0548b6a95a32b44613546d8c0618046b74dfb887606dc91a8dfb0845518e08781131ea5309e613946328da30aa613cc7918760cbc5794ad1984e2b42736c6ff1cd951c62f8850ca8df3ea416190eca8db0c6418e8ad4a8d7075c01085ef027914562fa8514a8cb51a479781a32079383e1c387750cef19dc7074adfa1263cbc0cb903c95a3519456f832d15a1309e19983270672309a3e7c7cf1e5951a68af8f2b034a40e22c1c6270b05519e1ef8b0e9bbf00546ef546586360c84567546386460c645725461a702317a17ac453036a0bd2a2fc4d9018a49f2942c45f25094a6630e92990fda1fcc951840f0e6a1ffa1acc0ad0dc20d62a2ec4530af94c4648e93112669516e30e92a30fe151660d5884f10a2228442d83a308023e82a2bc5bb02e648f42be53cd8f0e4f32a2ad21325490bd690988a11156076c17a83a0a8a716048394e69820e39a40fe4c1b82e63a025f9cc1b17e550ee31292969ce7114473953bba8764eec695543b8f0a50eaa28d39d0cb13a5602d8e95010d449e9b391268daf006c1a886d69cd339a46da928b88be06dc221928aa89b0ecc1fb544987d20fb468554459da23f040d28f80916b112445a53678036005c082435f86be4d9c3f65285837248d494250f9a1f243b2a21c349231711448c548998862182c44c4df9887e37e247ac61f087e031c47a416983ae05a416d544184c23d52a1fc3470f024f325d8c147176150f63608f70a8771e0c68f543386924f32a18c42706c950be15c8362a85b061c3ed542b8a7a17ea174c2e9074150a634f92bca84b052c9144e7390d2229473954138b9206baa04c2a7085e207a739c34907a239ca9ffc5e925494ff644d8364a7e30f441b242c79112207c1ad82c68ef31de439953e98882108a9f2c1390bf522d61e788b4a7c719d43cf53cd88624de49a4539d803a0064082480188b24e743978800a77b117c0dc9235277a1fca9e4c3d107454f1e3c39228a77b1bc47cf53bb8f0e36aa9d3c6a500de0a72703c5bb1c0d4e8e91c8aaea73b19646dd873510014e5620882e0a727107c96b538b892a13525d8c14b17614e1e37f87708a4f1104293537b8412082c14d5379829a4d1a9b9c21f01960b7a9b8c6fb0fd94da642d81c2a6cb1af43b8535785364d5c1504e6588b239929a6c14d22331e1c1b24e158c421bec9c849038c421bec88c4359a69a385448142c586b20b12911d22310b94b16224884c860b0c149625357806a4fda15bc2b708194d4622684648cdb0b6c3399350846719b4119535584f245829a8c035046522d645a934ba84a11929a4c4310c1605340e34c5f88a2317a6ebc45b1bad44b6021912ca31705ec31583a32316077a9a3d23906c924ce308843712660bfa01dc2e105ba00ec4c15345803a004c06841099f6a3ce408490029f173e8c7c58ffaa497116c92553438d7a0a8a99fc18307194cee3688510a6733cb43ae8f30a65300340b051af887a46bc3fa5325802a0034069531f887a1e5430e87f4a62f0f7c1f68d369b0f17242e28d86989f313c69b83db18a94c562248464a627040c9864c1b82ea05c460d530d8e5a0c4a329c6530c9a1eca979c85310d14b9e1978c54813f0abc04f52e589be49b26ded16321ce0b0c7d14b29887637040ad8b288e671ccc6de52e1830605f40104dd782061f6c6eb8069061d375e18a830f0d3a4e826dacdb51bad4b6630d926ca58b026c9aa528ba46a4a2a94fc45f10023a8e1c6859f0a253a867508ea3021204447d352958b8a3692945c625266a3e7c36780d8a50b188494d86ef1f3d37666ec80868193188c21d80c88e8b1d146e1525f8d7a1dba75dc7a51d75492629f85faa48738c440f523d90d2488e42981aaa4431e0409f9228a0df144428984df20dd2ca633b8b29070536e6734843b036e36e431293351cf6117c06c92350d9e3e7a33bc3830cee0e1a6ebcdd71b01483e39484d9091d210642082caa40f137c387503180d6064238fc4d90a221c7c8184c6186963182755c62b0b623aaa8dfc87b1b5d46be1c28673046146a63ba90890f3144ae70a82caa2530f5c232512780c6062a892c3ef00ea06ba88ec69724a5446e02d8084a2334e4401e92f6a2271b847e2510f8c1605242e28550a21b0fbc0d6510b8f4a14cc2d7817b0b0d43f670a82c4a1f709dc89a493390c624ca844c66f0cd21d9a83ecf1d1e1209dc79250318a221c949944e538e3a394a816c1171dc13a5e3488e969ffb1e947fac5330cf718ac33d4eb98e5e3ae27f6d20f02410d0e1a181ae9f43182c7d04fe9a5d2003496d4f719ee243bc88c8f309ee33dc4136827921a93f5e9568d729fab182c2158fa18292071a1b7c41d06de0b727cfc535225603627c8c3ed07de31527c5c1091e55376e6ed8c55064633627b9c43907020b640eb4f719e16098478d4edf8dfa1db2761c14924513af63ff87fd0e5e36ea75cc735282d3ad621c87930e061fba759c0a90389124e21b84929d6309ec13f826522813a0674088689b7336e422f8e7a9d5f10dc9104ead892e144a6fed2b91bfa1962755c5330cf53aa61a583c09d03214c0d64db99b723a044018e111afd3a9633487709bb301746ec493392661f9a018c0310109) (ReplayFast.packedGroup 6 0x13ec0b98d490a36428208fc607148254bc08f845d199d54fe3c3854aaa7b1eb43d38658aa7718a470e45598c4252940dc92690a72136428887a12a5a15643fa5139a45244e42be5539892a168aa8ec2a9061e48cca8e82daaa6717141f694d88f3b1e742b8523da47a077a08fcd3907da171422680dd064e324470e857d0bca354408f8d431097173ca74411f8a3601dc2a3811f109623a2648c32701ba11344359213112222dc232884d0806324417e87132a6554d621e87f0aa6754cc69c8447088229043fc87a31026355430b87f30de24a5c3d69534aa6f204c69c55359d563542a99cd3908822904a97953190263552a97c6170ffa13d43ff54f98c160534a7c4eab82e63aaa89cc8e510d10b5e39a872f0cb10b4616882d708450e66349877d0cb10e561cc839522710e5e84e839721091c6e132871a89eb1a6427a552d8d9e1a6c32c4bc38c522f0c318552b89be1cbc288552985021ecaa93c03d1bc212149b1c6750fe91c6625493630e31549601b8061098a128c99780e7090107ae03481eb0772493a9c2c56727094b2e01c92caaa4700dc23f491982622462072c11301c95486a0488b8aa3f13640db8443123a158416641c5829207123a2c7290e890d1620e841307050b2613982bb068902fe10982c8816f02dc05f40b3817602ca5b0c3e907da31125adcb6116b554763398200a6130044984551ba42652ca443c45b110d545e06082daa99f04fc0e352f588663e828a0d14121e2440413d8f16a283450479f827122c54506a67826f1e6543ee97a90fb04de09cc12d9140a1f7545c12e90faaa3303d418954bb85860aec8ba54a9800a52a4a5d4f2584e2096c1398f24a1af435c87382651e19545e897826122c122ce27b81f68bc314cc0a485e1116554566f294b2a47716fc91d551381ba0c747ef5511824a028aa87c17321210d662198358aa1b068c811550b88565362a84cfa102920d0aa83c4410fe554160a594d690cb2194318550388a65322a80c147035553fe37d9334a78f182c9e354fd88821bf43f74ff388823fcaa7dc40f1c2153e69a491050a9553dea598173247953d60618dc0a9e7188c06181d6a9e3204455054ef8886075aa76c7b30ff9438e1a483d30f4a462a78cd0f521c6099478c54eb85164e8291dc1492475158e2908562a563186431a4fa5a2da43a41618fa48cc7198c95854e98c2e18d29e0c68700b20bbc9e0871a9ccf10e410e8e6724594a0e1a5843925051f4605487d0a9cf21744728548a9cb04a47e08005057645c29ccc3ab2731538e36786d306291936322864d0e152d860a5814716c12d6e623814916b527f615f89fc957719841398abaa9c31fcc99a861703f105be021820502dd537e0df81f8a9ab174431a527184ca0454025927129a9048e09180308e33014c38c536f802200341d78190807f00fc9b754b58ace52d24fec74313f953763178d62a7df016c9f752b1857a4ac27cec2bd1f391a76348869d0539536e22684270692119417a88b6a9b305249118fa0a9af05c495283d1247949a626c9268a9ab012c132807aa9a7067485b54d1800a46941b09046a99f09ec13a90f0a653005c99454cd8dc230da91dc1c5247618c2a65c61903ad485e30985cb242d0b8e21c821d05c54e06757938103bd532655793810af9531e26c81b92532036429a87010dde1cd495e54c58e6a1432a61c6ef2761529638087910fe9512e032944aa21718ac8854eb38c1e3aca3a6c0530e99328621594a4830b0ac465040e1805e038207dc4310309027e07d809ea98300a40024b3980b22ce247dc43311f50e463348390a6d71654a574385870a4dac1c154bf8866072213ec27d04f609bc78a54a588665292a5ec015001a035aa5dcf2d04be44c2a51c66b294552e6a568482a96f19d424254b58aca0e1aa59c44d0af952c648985129c3b037470e410b9d42043c08581131da13b1608d81191d8952be03584a2a8c700f42405009a01245c26f0c5011bc1452e13c825f22953b96a31900902363b926fec659055a37f2804d4632011443603c910ca95b19142515065882e103c1c24f83a0ca0afc7c154ab826a0582a54c25b04e23c82a4fc209293d529e31287f4a94b10dc64f4dc1887637020aac53b02a91e3e1a7878e98c306e463051359d6244d2a51c03d0905528621581c8a93f083416e546b8c0217fc6b34e2788763834713946aa93b1b6c022549b857a0aec7e25499a4ca11f494986750711525e86f876a84d33cb41349130a92b046476954938cd6120aa48c6030bfe35daa47cecf1e56046479c436f88720dbaa46c433065a23eaa45c43d282e1fd2758ceb12916099c13e8f1ca9173ac479282631e79278632489e0a9131bd437d8484a90f10ec7138387070a08247065485a5be1682a3dc20928f5520e9328388a90327744a3831b12852776199832713b90d3662f8a52817f02fc0104155869a0552488c645122151fe3cb83848f1f1e3c96b547d8f1e0e2a75fc00f001a04122b0c5611d7d0c664f28319140551ee1058298a8f347048ed84b11ea5437e338847c9bc319c46f0507d882e103c1c54bc390ca077a1b4c37106d10a061a58bc284d7437c135947904c209e483e426ba1be0a04135907ca8f33c3413690d6a1bf437ca3c825d04ea41f2a3cd14104be3cf286fd0ff21be09a478a5477883a))) (q (ReplayFast.packedGroup 6 0x262c6188a92954b17144f74a3d820e557450382b7147a2a942d5864b0cae083c10486350c2e1e641c5840f07853de640388111551397e328864b0416004c00c8209010e1afc14e4de38876532a552c10703fe07f421d839a947b281c083820f041228f40ff8db908760e2c3ca9432954316ec54e4a3d8c26209e2d58634877b0e6c0fb439d8b7627ca1cdc45f24690ade0f38a070622041caae8013003a27945508a57056e16ac2e285bb0b92293c5298a470736485c23687810f2a034c5258a5f1b8202ac371893312fd0e6e29b820b041a006400f820f04120dcca1b902f0b460ef421142b7820e5574517820d056e0e6c51e89ae873704fc1e6820d08a205c40d5884f2426076c06e8a0308ba0daa15bc107145e2a8452b89e5079a082c0098209003a2a945278e5f03e2033c4bf81b30866029c0a494d910923de47bd8de31efa0e741cd8827056d397e51781070c96006400f8657041e082494081f7031626bc21d81d702e20e2c3cc954b135e041c00c801d08ba261c5018105073e4062552ca2f13ca041c009820d0032007c00e8aa503ee062c4d781711bf6117450181052a252a96083955d1542295c328820d0cae083c22f842306ea485ca764aa18026083400c801d0c5a07fc0fe845f1bf528f622f836a940f0c441fb81e693d3204c4038aa4902f2474a19431183ce0fc440b831108b2552c52f8e111006296a188ca1d13ca041caae820b0026083400f820f04120074067897f03ee057c053814708ae3de47be8423057a0e7c18e84451f0e280c3f583111f121d943e48f84902f079c1f8881713d2281a511d0291efa0b0c820497792ee556451149e993d213dc1ca4a07902e204427b89fa872b041c32a86510c96004c00f8657003a20444098a2b154207c4067815f132e029c1ca49e9820e0834449d4811cbe0e7a40bc10703ee1164aa583c39022201c7088aa88783201c4e44395828e3df211dc45d0416083444941e7a8f6079c11d8a4701060e5211dc3ed03ce08eca3d937b04b21944325820b072a041c0418129024e1afc1e0831b261a281a1e0c20b041244bc7d18dbd1ff6024c3b2881722c90e56a3d937b0026496211dd47b26f613444f441e7a8f601bc9bd86510c96004c00c84a50d7e021c09381e713ca17249828395047626821cac39502e205cc4f187b113e50e561f68019035a213c909920d13ee201c4ff87290a264ed4a74423b83e6204c4fb41e7a8f6004c00c84a5010e049c037820b041a083c1ca816b047610a41e081f303ce0c3c51e83c307da17240d688531176333418d9168999b11944098ccc947b12948b4831b147a165c2ec43c18032082c00f820f078128f61f685c922bd08ee1ca947b00320964105801f041e08ec1e0c18d03161ec422c83c2847717240098019094a021c093820b041a08240ec81f303ce295c1878a030a6a41e411d81870bb2539428b87a1149508ee2e481270ca2082c32b82090f6628bc2cb83df22be539489f9005047644821cad47b002600642528087024e04a49bd820b04120f041e38395145e0f7c83a8171071a26ba1cac20b0ca2192c25286bf04120fb483a8a3d2aae0e540b8831b261a2692aabc3ed04160f1c328864b0d7e08249ef87f914021d9418d8dbca9df1894a77554d84160834189830f0eca103ca704a3d84160f1c10681f3147a0e5418d916908b60c3a51ec813147945a64098a12878351ec0098019094a021c09381290ca24dec32586bf00de0f04328865704121ecc1c69169145e26bc1ef817120e945a6214820907da1724409880727be286c0fa907522d205c4521897b29d254242e58a34a2d325a44e4950929d2172c4dc5075a11e41d415d8f8c943728f44e08a1302e20c6c847439f873e555c4a1833512c10e7e4a78a5b066e27921cbd54d14360f8c5174395a2d20e541cb908e872b0e7c1ca912ea2d345a41ca909c8537082c104829aaacf004c00c808aaacb3ca4516878715253ca63c2878314453c6678c8f29226e097c79a556381e20c3a7dcd10122c60aec7dc5561a1ae557e795825f225d496600c9258aabb004c00c801d036e033c051555b8e0a1104a4f4f2984e2096c7945559828e262aaabc333067e27eaaaac96101ba285aaa9c1d903ed4d1e9a38eae92ef05240a58976930f004c00e91591c66034a4b7c96f0156261aaa8c013003a033c2939344869b0d34517554f92fe4d24527554d87a20f5c50e554b836e110c91a43c18416083c22c83c0a82701dca09554993be051c4b754339026201452f53c986924f227bbc3cf28851b6637487ff081e10643f985f10db13b8e6dd92889d8b1eb43fc4ea1879e50ca085cea102163b1477181151eed508e0dd81bd00425444a115547aa8e3c0485081a32041551eaa38ef1033a411aaa3c199032e3ce2aa2c31504020c3aaa1cdb916550a6e14d90fb1399550600a800d01a154c624a87a0aa3f488c757521d82f60f4c3d2845124393ff62d78ffc9cc31f7c30488b0999f037415381db1cc20b2a648c2b12985290669c9531023f047c27d94e91ab113ee4038d38823f34e452088071ab2110ca97845d199e07d458a928b17ea24743c083ed09f6353408f8c911a9252cc6a885cf2a3d13ee69c83ed100e35649458bf5123a4cd422181f5162a18640db85cb0ba24ab42b485611aa2063c6a183f703ae) (q (ReplayFast.packedGroup 6 0x248c4b4897b1316263c49cc1711ff9248e4d594e1102224e449189a0927b209c494835b03ce0f340fc894307e20dd43ca89ab29c2204449c89a112d2248e51e892292731b6c0229235002624e4a448996927310ac4a5893d08ba24e24a5c9e313de2a944a5493d8636248a49cca0113e6282a491c42b11f6119445c885b1faa2a3c7198a72904f24a4067835b03ce27940fc8617104e07e44bf8433135e0f34328864b0416004c1068019003e195c1078209129a28743cf83f702be051c4918a03040e1154a118127024a37dc14e87eb14463e0c9ef85d104a5248e4bf8a1d028e185c219878108a6248c49c8943127925361e683f10f2a28bc527894b82e253624a1c64b0cae281c3cf493d8f46064c51a4939841608243ee86a5053a01bca8481af149e213c52192130afa294a491c4530866006449089232426216c2be8fa112a6070c5298a4f1496028405180e69253033c0dc835b03ce0e6c22f83750ffa0fdc1d9892581e607b21dec9f70636284a067c35b03ce55740678375077a0c444a78a250622253c0f380cf07e22534224835b06ea0dec4a184292aba0f34009801d0f2a18944aa81d70b8a034c6188465116e484c1cd894d0032007c0fe893d031605c462f909312b2173c4c38e5e819f0d6c0f3864b0cae033c449c79b07ee1164aa540cf86220d6c06781e6902f20444b040cf9272004c00e80cf1296250c4a7955d0c96083400f8657041e08240fb815f028e1e6c1fb845708461fac511948127be0e7a1adc31103ce0f34009820d003e007440b8973138225744b2899b06b6033c49c894b028e057c449844b2496251a449c1b312860834104889308ca3df48148e19208622dc15c892886b7266c009801f041207cc4dc89f7144e264c0af8a13028e06cc225831b054e40a470c904308ca0d6c4924965862225cc4e0895d102e079c1e683f112ca07cc4dc89f71326284c214831b199a22e442d8fd515164ab44f4496594ee201c956896494ef004c00f820f041205841c58807087a25924aec1ef03e225724e0c813102d26d631093709357113422489aa934b0c6c47d4973902e0c440f383cd12e624f44d08813100e20444e089c9138a07d430b8a3d26e24f7c4b489b5134a112c47d4a3d866a0c6c51e4a438b9618d251ec9a527be2712515c7650539281e2e593d492e7281c4b94a25900e2592503c8170622281c40b891d13d1281e0fa8807123a25924b9c81703ce0f3400c801f03f225cc1f8818b140e288630986510cae201c40892ad13fe290c554817127be18d450c85cb06361ecc54e87a52139281e009801f041e08240b0838b084a10f47bd880714862a4c4f9c171147125ce40b81e7079a0fdc4b9897713be27cc2e2887b150d27ce0f383cd102e25dc4ef899b07ee21ec4bb801f0026057c1058209144a263c54395090f0e01bc8338811053a175c35e8a9893bf16eca7b4973902e266c00f801302be07e422681e7079a485c1ce89df131e52cc4089213132e22dc9ef8465063625ca1ced549073a53dc4f949dfa42e184c5038147104e277a503ca252966201c4088867145a28ac42d937112a628824efd2170c261134105820929ee277c0d7806f053a281c42d88b908ca204418d8a9927be283a503d2170c26194432589531d5e29dc54e846d26e21afa4efc85110b6254c7578a77153a20449b88a98902f0c440f383cd0026006400f820913ca253c4ef89af102e295c0fa897f0866281c1f88a1d02be051c51e921714a606340b985bb203a406c0d582bb26d2214251ec97f149e553c3c3885d11ca443a503c433135e0f3400c801f145e0fdc0c58171140e293c51cc5c529b1281e51781710c96082c1048a07027e28d42e5853720e250dc523936d0b9238da51aca2f14a60d349798e06940f28bc3288657041e08241c59217087a1ecc529834d14be1e944338611213a420c42d82bb297d205e316881703f10bce17c82f32261277e1e6820b041e08240f981ef14ae25fc2e389df07e2115c50e80fb028e21744298825035e06ac402806f02d6297c14e83cb0d4a1e8c3ee8787101e293c52d861d01b21d943f649df83720fdc1cd843d286526e6105820d08b6558a4cdc4270852277a188c10703ce0c4450382b713360dec51a81f71372201c48e89fe9373041c51a81f702b60f341bd813f2aba083451c8449258a22dc45d921310a60dac22e891d147a26e46658a0a947b201c2e281ab02e2272251cc807123a290a51ac373020e55741cd49fb814e070a4cdc1072aba266c503843d246a111c107820907161e5415b81e706220f340098019003a27ec4f18a35109a22dc45c921310b63f544bd862503ae034c1cd81fd135652cc51c84d908ba53a4082940293f7041caae899b140e10f491a82b70026007451e862503ae028406989fb186338cc1cf49fb888e10f44098811266a38cc6dc86db13f607c4214845d138a285c0b88cce947b041caae83bc933728f415b81e7140e0c4408383cd0ca2004c32b801d186240644ff8a43066641d40ff80cf1336029c7d485cb0f662a743d28fb0a0eb079c1e682b70622406452189ff258a22dc9098a070892204c7bc8db903e24f7c4e48ccb1431406640382b69863192c32b820f04121e641c5843b1862201c4ff4c319862216c45c92c5100e290a618cc3110923dee403899a9863) (ReplayFast.packedGroup 6 0x250c4ea4a539496275c08f81f51281292e4ed8a47900e2742130d3fb04c2455412f8f6484c309e41308f26948710f43cf4a3d83ea0d6a1f0c3e1291928b6525881114fd27de4fb8a5b101e295a4fbc81313ed289e215922f1fa927de32586550ca2195ca784993932627dc47d8a7a93af204c4eb4a25815a385c4a94a2393361212510c0c31cd52876328864b098e1afa50cc4592469285e7bc8a5b1006297a0b0c1b7087e48d200ec64b0026006432b801d0f32521c0b04a0f83e20d6a505c7292499280621c8280902f205c4a749ff88b64fa24f4d43313d2295a189c20b0412435c3ea955e848f091c080831293e71dbc367877093df0ee41da842293db01b456449e581ce244a4f1c53924d1249e90889270b45277622194a68cd319a433387ec93b3184ca6a86c481170a2c045498386f2260a1dbc2d5059e0eda0c8c011001a06424e4c03524c50ea61d783a90279271689682de93834b843ed49bda092065c79d49b988aa10741a99544935752ec7d3474583721d124d4c39b1f3d24e62288938838b182c0e249a1829a4f1a4cdc61329a91c6e025871a8733083c1cc49978b9640ba48cc0391231263e31094a49317106470246f394822e421b9c6f31b6d073e1b981cf02c50b1e21782c6868310041a046d783761b5a3bcc20f0ef105a621f8168930f1c9c6fe48b5884e22d24bdc3df1d7525de1ef8e068723199c1c8497388824ef24b7c4591d7925a6a9e87fc92cb0d4c3bf4961a2221cec6488dba86231104188494d818a392a4a3ca4f14be192c10586570412134c3cc87831e31224e4a3832706522582413c43f2a2d1f56105820904b7435c12d82711e39169e328864b26f651ec04186be86eb0f3c1a4943086231bf4a4f41e9a45e07220b6c5f50a0a1682096c62902d9047e08f810703fe07f422f954a823f041c00c8617025a552c221811f22b2261c0eb81f103d211549ce837483d304b4221811f020e185c8ac81f1130e075c0f483ed27be27749ce810700320c44a05896486eb0c44a05810a823f04b4aa5845d023d0ade2e785a6823f04b40f8812d2a9611640f48811003e00640c58107273a047c4e28a1702e255541938fde85370dec1fb41e9825a110c083891d03d2261caa5861714b60a6c195845d14050a6e0f889af14b6041c00c801f05360adc72f80cd0c6a173c5258a53031a1484a87429b8ca2192c1058019041227449f3943c83d304b42218617020e004c10680190412075c16d89e5056e02144e8807507de0cbc9ec8f2a825b041c328955103d204b44498a5b12fe0dd43ea8fa705361d744608faa8fab296c44986439f4e1d5c7d64375814e02a44f2852714950a6e325820d04123ea43df87cb0faa3ec47d78fab0fd64fcc16d8826825b53ec0f4897f020e0dd40968a4b22b227944a9885f11b2183c14d86170c96195c3f987f10db61e7c32194d50c6a291c2b0851b1d110dd621e810706e90a6e4a6896e825b185c32586570df6313409687ec83d307a42078e11053507a614d9159020e554432192350622041c009801903ee021422d845703d227741f6896587f63e2a4aec0130032021c2648512872b051c7bf429b820e554444986510c96513c1cd8441087a0c4436083fd072a0a6a4acc81113b125564088996873f154c95d40d180260074449839f2ab60342449c20d04120e7c22082da8f373c7c1308f4a873b10ac30781c6872f27142be8a9886b7079c1ad8397140e05863258013003e195c10481611c150e5e1ad81e7073a21ec1cb439d8c96004c00f86570f36057c90b956511250d6e0f3887b07ee079c43d8013003e2554503816106b60e741fd49558c96195c5038798929b029c05489ec9297194432b9305275638420f3c80703cd248e00f801302c2083c104840f08b20e2c1cb83f71e52224e4bb905086b7083c104939683cf079c51683e5153a3dec550814729ee0d6a1e1c53329f1079e54e8f7b03ce10e41cd89c90786224ca8d885891272a0c307842b041a08240e480a105b50f0e0f38439041a08241e180c505b50f0e0f3843906eb0e6c0fb41e793fe079c54e8f7b08563de41f693df1432112c23288b7242652cc1adc9c908be0f0a0f3c33506362aa49ef8a18819f0e741ad81e70c96195c44980cf073a07d40f7835b03ce0fc41bd837529e6248c5178a57135e292c2e3817108a218045e185170a3a291c52d893d8d7a39ba491c0cf073a07d449189e8925318a495249238416082406781e706b60dd41ce837b0c4a075c094829d024a1e540f783f129e607d432a864b266a1c2c35e954d0bb6007c00c818b0e562b7c40983bc8e57171c6c343c1863611921cec0cf06b61e040f3864b0032007c32b839d0f361e641f88375078207640fc818b0e56279452f892310ee292c2b28c4c924724b41a6d213140e0d32395c64b0cae1e64510879a87830f041cd89ae87830f040f989e8873706e41cd439d86b6079c3258013003e195c4948827127a248c1f8879f02be0e744d08969135226f40a385bb147a159481e439d904e079c49183f1133624f4494835b0f020f341ce801f0032063422c820b041e08241e587a30ffe20444a5831b0e5652cc0b985bb10d2214c41281ad274e1f72395ca990e56283a4a5c44d08ca22dc90994b31c222a62491c93d104e24a41ad81e713560f341fb83750f2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16ac23581e311c625fc315896f11e621bca59899f135626bc4c0860b138305242a449af8c5625bc479886f08861c7c223857c9357173c2e881e311c625fc2d5862b12de23cc43794b314a1267e2e785d103c6238c4bf85ab0c5625bc479886f296629440da846b08d2398453049838c5625bc479886f036a2574204857c92ff16ac2358a8912fe2a7c3c186090a8d25fe4c186070c1629e44c8844314aa38cc4088a9a83c717442e785ab10ce23b40f185dd12de2a24304860b133e2a7a0f1c8670ba2173c4bf862b1512078c54f880714a9078e4c188e9248a29544318a111faa11344c8844303ea1c7c4ad845901ba078c51d497f91da219c2d581b512de2a244bf8a9f130623a44318a551faa267e95289911476264e221898788b21c7a4c1c5ab08d6151c2a48781029224744c8497f88d611a43ef87831df217b24b7c46b08ce05cc2c2455180ea0f9c0d7454d8a9a177c2a849698cfa50321a8c2cf06d103de07b81ec826f0aa4208835105ba04dc9194961955e3a349e4495d88d211ac45849558e6a52ba4a7c6ef019d252e0339230928f200c5cf49438c2e1fd24a0d0651d5124cea4d89aa923700dc268866b1236039c24149238e523b7a2bcc5790aea427a449d5431a25205e79b9191034a4112143c2871391200633786d1019d1f5613982188027004c4b447998026258239cc0131381156600985588e67004c7714727802654b216bc01305ad1c86009953c89eb004c27a471f802654ba059c013016502de00980b6809f004c02746598026531a32bc013130d1956009948a8ca3004c713464b80264af22d3c01328b516460098e0c89e3004ca1d446380264a621fac01328510ef600988008737004c399439780263ae21aec0130e3d0d6e009906e869b004c3934319802625ba189c01318b503e600980f881ef004c07b4311802636ea17fc013258d09be00992b88477004c390420f802616420bfc01302fd083600994188417004ca1342098026505a0a9c01302a507a6009927683cf004c954416180264caa08fc013254503460099296819f004c32c402180260082042c0431305007e09482da803303cc0ff40138032047c067825927ce028c00f80130ca2192c105820d04121b0406890fa803f004c00f8161010a079c06783ef04b2083452b85c722be39dc06841e780260584a74408580260c440b094e90109007e08f8013003e10f406782590ca2082c10483fd251a43ea00fc81302c2004c00f844b29d208ec509401f819e096440983eb002638cc0b083110caa19443258019003e195ca74823b073602146ff8993036e079c50c83f50316286a0f3c01302c2033c12c94e9062202141f5820d255a250c2e2915f05020fea0b0c11f0026033c12c820b041a08240b090fb07fa0fec21e835d0501058606782590ca2192c39c411f841608240678c2d0026096410683ef062603461fe83fb087a0a02042c0cf04760ef44098318803b098c1378f088027007406889e90026297c10580cf041243ec12c86510c961b144ec8161128e293c1f787830b8a46b2009c0cf04b2004c00c835b08c61f540fa808481a3033c12c8a1707f621ec4a5401d819e096408f8959023e03444f48a070039047e4a58a16803b004c00f801d02c9034606880cf04b21944325820b041227a408f90fb03ce05844ec956503d243d208fc0cf04b2047a0f3c0cf0416082487d81610711047e1fd83b3032503460688e6f142d0346068811f019e0964328864b0d8a134c1f78312823f033c12c86510c96083c104816113d21b144ec85cf128e0ff40f3843b07150346067820b0412047c876913304be3cbc26880d0823f047c0b087cb2085058606782590ca2192c32b816083d3033c105913704ba459a0b0c9e913b21e6208fc7cb019e0964328864b0cae27a44ec87990336426a068c0cf04b2559a067c0d11282033c17f831113ed03464a080cf02c2047c18880d103ea205a068c1610c2e18d44a080cf02c2556c104820d08820b6c9a281f30622169c068949f0db6011410793e90ca2192c1058129053a1afc30b87f1072e0fc495683cd088e02842e7834d145a2554307842b03d10e5e325865713361e7a068c941019e0bfc08f8311088227dca4f86db008a48d422e80d103ea224c4a740d19282033c17f844106220e6c104820d05b60284a4f86db0a4e28b410580d1025204942d3829d079a194432586bf008a48d422389f7143253a450e85d10b9e143c26b834d12aa183ca50885910be484c46c83970ec613c21a6c97f135e293c0a48a3485ff27a40b0ca1712ba297c0b094fb12fe2504067820d04120e6ca4f82db135e1b6c050804512660bfc91a8a190f0221641a6892282c3257411d8a031282033c1068209036e07d40f8843f0c3205844a789af293e0b6c50c8635088e03740e68a2f0b56267c0b883df00de3a040ed495d8476250406786550ca2192c106865704120d6c5078a3d036e10fc30c9451293e0b6c31a81cd133e1ca44ae499f94321944325820b041a195c107820905320a741fb876507161fe43cc85cb2a5125b635e9434877b0ef452b494390262a2a4a0c9d11286291c4ed811f128207cc4eb4943928627424acc87b07f5250e4cf844d1496294c4b6842b13ae25649ef8311139e273418d83ed08ca23ec45b89d3242638cc4da94b3087a) (q (ReplayFast.packedGroup 6 0x16ac41485cb14d2274c3a289b2905311ac5328a4f0df64a6c3f69335087a1e044c294f9143d17060f1854d073a3134531454d90ae20a426c85c10a9a078c469893f03ee06dc4a285d7248a38ac7088243081e532a4a2c1e30b96259c4d3493f89b218cc2d581e303ea24fc2e588071321234e42b854d1022271a42bc82903e21704319885703c6170431987451051215e40889450cb2286a414c54d073a26dc27b8811150117062a6839d189a26dc0f889710c6915361ce854d0b8225d49ea8a748b8320441ce854d150217044038a8510ae29e44148a3b1311215e49c8e13146515362a68857020e076462685ab131a281c0fb8ad7100e234a4c6c54d10ae041c0ec81e312c7136430a9245141638ac75f941b0905153642b8107102207644038c4d155615340f181f712b7247422182cc8a9b16ac503854c90af20444ad8963131a268c4a28857140e2a6a4d1c98d12b6136430a81d903c6201c62689a30b9626424d1c1e312ce26ea4c8c5d711a638cc37d84150ac21fb24c6c5ab1899258e0ec81f712b720440fa89630b92276c4ad8a0703c6259c52549758b560e7453a85cb12e925c61ce86130c2a25c453a8829131125d64ed8a7892e3078c309861514c6170c53a49678c2a1bec70a87ed129300f490d456988ce15a22a6c9db15350e761ce92b10a9915a67a98a0f238115362b486130a9915a6408856903c629bc4a2ca910b86285a2b4c39d0c6a18642b48a0729d213dc0fb898d0b8a28ba2b4c39d03c615a2454d29306aa532a2b4c729260a18ec31a94710d3e4fb22a6c635073b15a4454896722b21f849ef854d0b56078c2eb92ad073a25140f9894913ea276c4d149498c1e11a4056895310be236427986db08c50e76307881103c60e744f58a09143e0c6c22589ce928b25244a283ed089626922b4c8a90ad215342d5897092cf153445485690b56259c4b8c99113b613dc4b5496783c615342d5897113b6201c4e58a7103e60e744b34971900e2a7a49fc93f12d522a640885ab0a9a2a6c0f18a6f0ad226641ce896310af07cc4ed89c6873b146c1ce44bd88ce01dc25e45698a9a16ac272885711524f7c0fa81f1100e234c8ac891d266a15a43c594ef041a1ca499293050d3e4bfa469ca9f13b6272a454c54d0b56204454d89db1425215e2a681e30bad153651a89f10b9616ac0f193df10ae22a42a6839d1052146c532454d83c626144ba88070a360c9c2a68a1122b202ac4b848578b5627c42728a351476292c523887b03c6119c1f68a4f00ee146c25e88d310ae504c09f8de329960fdc207918f0b261ff2527c80714e1292e4038966948f172c0f18354947b46a43fc4a3b923a4cd43378a378dd21c849824a3593e2172c2d5881103c611ac2338a6f1522286c4b18a1700ee181c48e851b0f0212f42a388e3119927c62e585ab102227c40fa8a1693e3172c2d5898d0c0e27c4235887b27be07d44be897508920f64403854d0c2e45644b884290636119445c88e30a8e1e04506c72926061fc24f8c5ab105126364c6887b27be0fb451b8a0d0892201c54a9159134a27c24c6c1f5131928be403854c942f285c4cc4a2d88fe11f400694ac943b19d43f648a9915224ea50dc807155528667268548942f20a45484a1383e2271a4f5c1e314de29c48ac89ea942301dc2338121097a233c4234a0f806e01840434a03919e235a4edc62b12de4a74a5949cf88560f8c9178aae937f106c20a871e93772a542e1854c9307117438f454d930626720f1c54d03e6078a4c1c8291529078e2a6898303c607d44cd896b1376273c4df89d78b5e20a24e7c1e31306173ca7489a7900e272a49fc829137515360f189db0a9a24fca7489cb03e2267249fc54d13b624fca748966927f1534a74854d13b618d430a8613150a275c54a454d8b56174449f854c92af1e1ca7c493f9306078c41489bb102213dc548482988d620a2454c46b12ae20a6305814929ce3f522a6c9db03c615344e7893e8a9b17442e785ab1306078c23584670a9a25ac4df89cb07da110c4c3871f135a111c22e81750f4a269c2c4832711e620644548465080225ea2a6c1f1131a26741f6845f0c2e1c7c4b98425087a25c44bc83330f0e052c2a688e9103220a4999846493b7201c4c149cf83e224ea4aec95d11da16124c1c9cf1302276ca748a61130627de9ea8a5093d31844235814929ce22524edc9cf130211ac2d585cf0ba2295452889d98c1605242a488e910ae218c4bb88951f4228c45308425130d273e0f181f1136126ae8828fa0930718444ea492791d623823e8c4430e3d0e762348e2f0c1e1f420f1c1e30c2e26aa0f1c92703c60e744cd846b2562273c54489910c12260a4e7c7df139a263430889ce939b18ac0da846b08d216c473089cc924f078c31a8495242217bc98385f11d3a249c39787f7024e004c33584d493ab11ac4c1c14913aa22521cec1e308d6260c54f8635140e17f430a8619152a2a144ce814914c227541ce49d7829217f42358eb313ab217447285c50a91260e0f186350c5617f43098a950b6225bc4c188ec93a718aca5985bb10d223bc4b749d18f624c1a4e7c1b508d611a431585bb11622736476896e939307d44a84927892a18d4922887b0bde249a4d5c1e30c69267e235846702f61614479886f18bd25fe3d2845102f619ea0f1c5d10b9e) (ReplayFast.packedGroup 6 0x78c2338a8d02b22a5c4eb800688d718743f887ed08221c0437783110e664b5c1cd446783c61614553861d08d62834233446b83c616145538a590f2a1e443c58a2905ae151c0f18159152e13dc3fc831913861e8c40c44698a7a38020acc15903c61ff43fc8417081e117452c8a1508d2078c2c28aa70fe217bc310877f14fa1fbc00381e30b0a2a9c36d8a2513f21c0c16b446983c611a4546800702b2296443d8a3f0ff2161455387811d420e5c514446983c605643fe8a590836103c3fc8585154e14dc30e86d50b4e1c8c2a342e58ffe50e420780d10bf61b443f9415983c61ec451f87ad0b0a2a9c003846908d62a3430584e30e5e1c840ac8a29087a3ad410484f513f21fbc31084330db629f405684f305ca236a0acc0070c1610c41a4878707a6053490081588a9f0d241e993cc89c7078c2358a8d03c616145538a590f6228fc3d387ad000e20443ff8aa3081e083436c87ef0e421e043c98ea1145111ae3d387ad03c61614553861d08d608343f6849d823e11d638e86d888d7078c233c54714b110266e185370c060e320efc47908f60b5c204924c82b3001c235814d0a9d001e0f181df0b72001c2e28a8c800f078c2dc81df000e16ec54b40078b72078c29b81df0b56172453589d10b72078c23a899514b2001c4688807154e12ec0f185b9147e0f7c0ef85c914d616ac1fb849503c6119c40b812903f9001e0f185b908ea270c52c8a3f07be05c40ef85c914d626540db861f0a6e17ec2d580070c7a119c0ac815b14520fdc2718153093a168483881cd0f460174034804f1f6622d479b913b20020bb493844e3802a138c927932d08e61c8223ac5b903c6077c2e48a6b132a06dc30f85370bf611d42f648d18b72078c4ca94ef100e2a9a2f6c1df0b5616e40f185c90bda29aa437c623036e1364a9884710bf603a4077853f004105fe0bf81ec90333ddc51f45ff8b7a294223ac4e108e917b624a907088eb11d40bf45b98b8e077a276c12506b512ee2ff931f278a37020efc4ed03be078c2dc85ed154e2a5c0f18a590976151e4088aa28977078c52c844308d638cc6f7882927be12ec4fc891d10f62a3450a84290f0228fc18d854707b223a440c8ccc8bdb204c2dc8a610bda13b499a891d0cde28dc1ce4829a66a2474374811f0f331c8c76246038a1616a22ffc6250a6e1e540ad85cd0ae117b60ef881314a916e6402858583c6201c52c44ed9302078c40989948977078c25d8a8d0c0e29f225dc5ff0c0229d21cec813101e29720efc1df02e60e740ba816b03c607fc08384ba873b17b42dc839c88131614934439d8bda077c0b981e303fa041c27641df873a17b420481e303be041c0fe85b9902616e21a0c341074516e69458a61101216e20efc1df081213b640984ec8b0b14ec07c4409902626020efc46708d6189c2c288f310de06d44ed81df18be102441486010c06260452881df08a629845188a05149a110c4c787988bdb078c4ca81e30bda270c0f7895f03c61d1627b8e688bdb078c4ed8a588b07110c312952729de010409784850ce227722b7c061295a4cba2b4c061279d13b62b789b0897725ac49d897d01e6501a1cec39d0976078c4ca85ff0c4e0e744b5846b08ce14d43d1858311da23bc47189010a9218c40a589790ad2267421e928513121474276456983c6265440484ed89ee266225dc4bb09da15a40f189c3101a26c22b4c569101220342dcc4f714b915be0f789508ad3078c27b8aa310162962276c1e3154e204c53044bd8472088a25dc4bb0bfe189c2358467123a4cd494587810cde151c47088eb0b0a05d418c89ac8977078c94589c2873b078c2358469036a276c315817312de23cc477886f03be10242f685ff14b1078e25e84bb073a29540f18a490b5a11ac27689d9130113b625e84bb073a29540f18a490b5a07c44d889cd135e298225ec39d097a26c41ce81f312a2294430981e3149213b428d8523149a1d1452e44ed873a078c52484bb14aa16e40f989510372294430984ed149a15bc93444bd89760e7452a862b03c629242dc896f11e621bc2be8453248a281225dc5690b9616ac1ce81e31492294425d84bd14c2200c52e88d112a2146c4f48a4d130207c44b148d1873a15a42e58a51097a298430485ab08d61e0c2a388e910c607d444a8980897b12ec2b4839d0b9629440f18a490b5611ac25e895103ea260430581490a9223a443192f513ce45642938a5d0a32293225ec39d03c6292428d8523149a259c52e44bb873a15a42e58a5103c616ac25e8a610976256c4c044bb873a078c524846b08ce182c0a4854911ce23a4468886309764bd435389e722b2297225ec39d03c6292423586090f06151c47388e911a2218c25e8895139226022b4c39d0ad207cc4d8894503c6235c52e8a0704a21ca4982863514a228c42e2947120f205c485b48d7873a53a45308c4d149a15a40fa89810c1e25140f18a4908d611a436e84eb140e235c52888e5127d15a61ce89450ad227da4a2c39d128a31345264945873a53a453081e31492146c306895103ea260450389d514a113b61ce81e3149211a40f889810c1e02a425e8a0309d924fe2e189c08ad30e744a881e3149201dc2e1856891a717bc31a485789b6033a414c46b08ce25722e0ce970d7d153621e8986873b20440f1839d0a9a298c30a8a6f0b82))) (q (ReplayFast.packedGroup 6 0x43e801915d021e3ce2043c037010e0174030907092e339943d8897105ad268e24a921084d30a7434e92528443088414e4263934609a413d826294233d4c7e0811522e12826032805b05412816a3294690352069c77548558c8a2152501cf2f03423bea3a4d2e313fe478c3a491ea93ff1d0c3aa91e493f306ec92e429185220b7a4fbd54124ad098e1318f2093eb0734aa349f1a0b23d4c0cb90b6807f0b6c01f82e10ce60b6a4f5c54f160127a64028d6e93cf201460249dd88ea1c8406787230ff116f62de84f70995276e4028cdc93b3201468749d58692051c9f845bd8b7a204c4078b208b7b16f429389d3902627522dec62d0b7a204c4ea861d12e607f24e6c4410c3a119c3f886f1023e219639a8ec48b7b204c292946b13a627549228eb513a2203c2de8c0310ca27324ebcd0d1aea2e742a78d3893ab203c4028d8293a7274c26548658c5221924e9c8130a4a394443d928b13220fdc388898d2349274606c85350f4e0b5a4e6ccdb2a76300a2dec5bd1ae9272e01b84d493930d3424f9340938f1a7c34984d493871c843fc49c1867e0c9c19c8c408cab188432a49bb9fde0b7a4dbc2a913fd032e0659373138926ce01b93ac936314f449d49af83764922286c4d90a1a506c16b49ad89aa269e335848493473ce489e826522b9267e1f69466933b1ca4a3849998de202444ee499187da0f7c4c84995867e0c9c5f041898312060401047698e524c1476287a704de195c35c876893230fa467e498da602343c3c18d068a4b149428f8d6c93130f7c62549859582201c566498186960f2a294c5290a0525f63c1854a81ef116c07b49798a7a16924bac00f02ca53ba4b8c53d260d256e05c895a92d308e41d0440b8622102a00bc017001a059240cc7250edd205e2e39294823b04744598603023a16e699a86e908861ca498285b909e104764b4811d1032180c40b81f692df0f8c0a38e5a90eb0f9442493cd10b6101443a49699032047430181f109b2185c0dc85fb0cb214d406c94e912e61dec39a82d72576150c3d989692836004497b481789b206dc30b891d29d24cd43bb85610e021bbc06785d70a9b125ca62411da48a047440c860309c6205c4b78d9b19e6112c4b88bb5085638bc42d88b908ca0f941ec8d270a9a35424b8c3ed08864a2c4c38c1d1aa203741a0c44b068125be408811da48a04724b5c017094504762718d7b1ad2148430188190c2e205c66b896b17fe25bc5cc860f06b2047464c86db2a0d25be6bd8d690886261c290896f1a1234d41e98bff031e0fdc0b890a092df4ab42c1496b9af6335c30188191ad2185c945897317320d6464c495f89be047a4aed4fb1c650d7626c877706b90dce1b980ce858b2224213844b054e0b14a04495b818e00824a8c139206125163bd935e92771c0c37880ce91e74a2c0fe481983fa20640ff48e7902635ea40cd28b0c05205e40b8cd7067e33ca40bc327065635ea0efc9e303bd1b6636e86df1959180e922893b0c061b640fb81b7102e185440c4817902e23cc473493f826a49e249dc81711ce13dc479c8111b65239e40b8d7c8db3205c2718d7d0db20cfc1938db327be33d236cc81711e6205c36c8c1f09c635f406e844d11ce11646a983d7068305c417ec34103b61e8c43592130ff2224445b871305f9239e40888e6868311341eb817103b621ac43492131122229445b83408db3491440b84e31afa367467a844b0db22edc2158e2f10b622e4480c3ed08c923ce9228cf491cf38446d948db811e09aa46bc3110a6920860df81f6800f001c410481d800e207240bc807102d0476054811c91a31cb46269273268122d690c8936908b051c0a48d1c90870a9c18e82ca902f205c45985e6903f05249c048178bce4f7c30185e7102e1b6430c81b71033206426c85fb189a154c4b1481989b231349828a0b0bf617443bd93670a85205e2f393df09c6180c36c8bff0bce35a440b851b1abe266c6b887830e52384451e8459031e34d40b883df215624f41fd481789c62ffc66b80dd0e524c147088459031e34d40b890bd1fc618dc84582ef21211d1686f91dc8bcf200c6bd411d81ba04744218845242623542f38e1c8db307c4301c60309c61d140fe46038db2180c0fe477f889e4f22301c4f70c051b660fe8d7d09ee20546d942fd9cb20bf231ec32708960a9c5df884c8c0720244068d7a8bff37aca9445ed82e22f0a2c2c26f026d138e2c28b3d27be138c57c458590222c72271c4e315da2c742c2880710222cfc8ac8b3c89c716142718ab70c322c744038811167e2cf499a84430dd21ca498280d10b731a4c3b744e388662c74403881108960c6c59f8b3d0b7210f49818b090e461c741f288fb08ca2cc445c86fb10b6078c27145b98b0a201c59f861710222cf471987f316621b6c51242e990ce21a440f88a505d116ce220871e8b0b2cec4098b1c8a8f39cc95244e3a6922cd200cc0190cf9119e29b861d0fda1fcc3c8839d881e105400986d50ffd056633a847c800f05641ce80071c21078e30e811f0fd9001e0ac88130836103c0ac839d100a298422f8459136228c400385ff0b66187452a87f10fe649b4394878b1d8a2002003c1590c5238cc526899f14aa001c28b8a490e524c1424a8ec50db251c40684007800e056431486050c6223fc42d89531246279a0acc1e314b2) (q (ReplayFast.packedGroup 6 0xf44525ca4b155d18063008aae9057177c4154a8f82ea05cc5f74a8988ea0bcc47fc64511fd285e3d48311041a296247fc7230e6523ae22887a50cf518c654888588c03051c1f492228bff0f8c21384648a3f48541e0c42908960f02231c81308c513861f1950088c72a3c231928b1511118e40785ff15122a3c270860102fe2e746bd8c9d0c4e16d405689530866216442f885b11d6222c47f86310a3e2c8407980d90a6a4914a95838d0f464b7c66d816b263a35d423186db26b61c2c9f58de90ce64bec62b45ff901e2a2454784e102fe2e746bd86270b6a25cc30e8d750bfe2c8428f8a168bff35ec4b9861d1aea14cc06c85350d32117c5ce84410372255c6868eb50bfe0e5c20e80f306321fbc1c682d103222866955838a89cf17840e284e714312a46475931c8bc321642f0885c951f1384547880f18052a3e270908115124cd448e866f0c4a06dc0bf8a8f0e161b44367880f1af616d40b987ff0ff217ec22387a30a6219ea547c80f0c5a07f42709081151205fc6bd81730b6a4cd448e866f0c5a0304a7792870632063c69c829b07be428a546c4531517491466e4a8989c2274a543d24519892a1660188091809292e0a3922292d30364391871d0a6a1bf4a7e896903c61dd4752879e92eb20146bb44e189ee13823bec8051af90ace06c871d0d0a14d422f81b90eea1df4a7e84230566371452544e18c5a07f484085b9248a05fc8408975150a16d4313843b13ce276c0b98729260a114c3d1857d10d223bc2c584870a2651c407480ef09c12a1640285b91af925d60bf9081150e384c2dc862713b217b454289e68daf1ccc39186d70b4e083493f863f12ea0aca543cbff1a1218a47098d35150b38d42a34a8382ea05cc5f54a81900a2e7a2f0c8e50366178221fc1750f4a4f2205cc457087e06e415480b884470f5c111490986520c9c5a2431d863a2422205c47508161bd43f94a7f86522dda525cddf0719031e007800d018e292a3bfc1750efd29f60ba8173157d0c5e07a8245062d21164228b8502962eba1edc44f07b525a6a7e84750a6a036434c8208877b0fa458042dda1ba0ef2125c787284908ee34c85fe826f0d2c1f8821d0706488453640fd883a104c1c340b9817249fc37c826f047639fa05cc2a908ae10fc0db923305ba02e41258423061e03f409b43db87b625a253dc4e91da502fe19880be94a7204c5294a79885210ac5b74a7790262e7253ac813193929ce338846694e31b846c1431587be10bc1a4814b22310ac6041812a848f189422e9291062a091c3d6841d05620fec10491ae848f110c22e82472521285e0548a1694af2f543718c248b23115496a4247862a50743d387ad048e1074158898b0b22082452b4a6f9026300a534c73b14d129ae1f78b6094d303d471449ed8c5227b20bfd24502fd29963708f6e949b05c41ef923c941f051ca6b49ff92a602b489549ed8b7e54124ebc3db0979275637c8de686b7049c1ad49cb8dba1b845eb49a387d2540206fc68f01bd00fe21f803e863b0c7447ec10714991f563ad89fe86fb10c44ea436d86fa0db20efc1b903bd198633087d49053274c6da456f898a15ba091c4c5141d016e02d81228cb308144f64525879e536a28ec61d0cb113c622184f08a2f112c2268bdc82ff204c0bf44ed889611345f0448d88ea10f417982090bde1fbc37a820d0e4238020f0c42d08562eb20bfc17f13d20784276817f0a2e1232276c49502fe274c3949209260a1c8435b8e6e89c3164409281d685e710f410487f082ff05fc532817f03c221ec29282f3180635b45908d390c52171c28b92a502e20f7c6b18869092a214c0d5813f09c235d429b861d08ce17342b885a10fd61eb427a82e489c304fc0a4814b173a343448e94ef0f1a1e4c1cb84ec82ff13dc0f0845f0a4a14d41798d6d1642145c6b180f3092a07b44e889a30a1e165c33484e1139605fa179c51d14a5078640981e113ae334c5ec860110f6331c22882f283c3204c0f0946d13ae279c229887b05e617b64028d3a83c321ec534845303c2294c69885c702e220a45e141e183c229a2179c5c70bd907862e3860110f6114c3148bc30c6205c447e9213101e078469c872905e529a64eb880f14ca300a531c0c11b810bce06d851310660bcc5314a658c5a1ca423a87f90ffe3b1420784f103f120a6302946b10522e524ebc9d709ee274a530c45f01e62982531d00f22ee144c1768833229d29863948ea31cc5275e40989d694b7203c66d49d794b603cc0f784f713a214d406c838d0b3e29844eb867108c5275e33e880f13ad298621e921109e9297e2f8859f0a1d29760568ae494b74a2c7284a59887a1e4c3f74a57844a0e2a52ac1491a0d277698287a713b9294e4078d6c94a318b44e988f391e607fa18ec31d19b60cdc63c431d86560c7464e4a4f9ada0cdc64a4a4d867e243c1998c8094971644a774a1b94363fc2113c227006e0a72125c2a9049529260c387b1081128f64198a3d0b45291e34a85a0947f1f0c8fa4a3d9066521247cd26511f20b7201fcdf9019a00fa51bcfff02223cba51ac6ff26c928ce7969091032e40ea518c6b9019d28be337838a8b0b106415680128497092c2c29447084528a60d38ef08b0b0d4c1268584943f1e1c60c4a1b8c3a49b250bc6052475285620e813d23f5284e26a866b256d) (ReplayFast.packedGroup 6 0x1e62123c5d5209105f605b8362817f051c0d585f91495027e2dc8089813e02246bf409f8112326c9228089048e07bc5cd809f19b20d646b580bf02fa0d9205fc1ef087a1564630409f8112342c12382b907ee13cc0f78b9b013e02fa279c2b90112336427980891a16091c0f783f7173600642c842b98572285c2a345f99056213a2a3c247011235ac0f78ade85730224685824719b213cc0f78b9b028e06cc18f83e9085e151c69b8349089e0ae4428897702fa35e22a3c2470112342c0f78b9b028e0fa42a385919af22aac0ef8d728a8f29240b1903889e7091c0448d6b06b207bc5cd44e1a54a151ca6b88670f72164225dc7bf21ed0c5e2ff94f2848f02241238c9a85bb05c41ef8a38854b16ec40b4247854a13840448c0105ba33641238a171ad5091e04486e115be022469b83171af21cec07a8246862f05c42dd893918be23ac6b988670bd6177c6e088d5014213ca16ec08918020a9469b84e1062e0b1c16e8d78862f022469b8d6b06b22e6c16e8d790976160a16ec9391fad0a9615280891802138421e8a17058e17e466c8d791736114c2be886710b64bd416e8d72854b02246b586e1011217e45cd8abf0866254c1ac885f19b2222c18b82a518a917e6270843d0bc718943bc459191360df2270d4df011213843108b9b036e110c06194f309b214a42fd846d127d138604484e1193515be2dd8a4a89c302242708d0b0ade30046b58d370c1e0d64228817112c2382466c456f8112342c05fc1bf1ad61b8455f895306b2217c66c888b062e02fc62a44e181122e6c2709311266a2474337870b266a1b4448e866f0c4a06dc3fc8a1b0ca513860448b9b05f71894221877881130bec4088089142e367a0e1c1b3089210a41a481470a6a1e8c9e48961114622942f1885b113622bca1781c288d7112421484650b2222e20c2c18508d61bbc380878b07361cca17dc81109c2355465d8cf71532112c21480891b3e0f6417d8c2103de2ee41e088b910b6164497a8a5885f70a9c225842907b20f0445b921305f6317c06d8ab71b5d138640885f9184206e467b8cbb0112367c0f7856f17720fb427083c08bf3204465d8cf708960fb44ee83c085bb4c7c3ca898f13be0b722c8c1b30e6d0d96310845f06c905f60798ab6813f03c433e87db09b214440c1817d0f4202dc9e7809f08e21ce22b7c43d0502156631081b90bf217ec21e80f30032156428893770c7e15bc09544e19172216c7ea88bb10a6115c07981ed003205ac0ef85911a3e16ec2704737828e0d2415c44dd887a13d43f9820124f511a64d091f9161106160c2846b03c61e4439b873286cb06e426c80f303da17ec4a8937686c7140c23d84dd00410b1642d94bf0386178c16242c78c42136455b89af01de02dc9c8941b0dde11a44e142b99136216c0e381c306c60d942f182c305720b1a55bc62109b249343d089af2a56128405b941b05ae1c8429e8a89987a17ea39ac98f0c424934a95873509ea0b5c08f939313c5285e07a925493bf1bbc38083108ef31fc43f9866f063119561f689de8bff030c0db84d910de14a21e5c42306060f2a28fc7010ca913b62d894d8897b22dc2f4945486830f8c91585fe81130d044088d55089232ec214808918424c5c0f78bb912a623ec42c8a99114233dc29a80f10f460e340b593c91a524ab451c8da88683022443d8811197630846d7842907da07bc2dd8bb90c1e254c42d88b9078233dc078838d02d6292ca6c8a58811312f498b8089102234a421e84e51aaa05c465d8429248a4ab467b8da915320d042e294d901b62ee43128a88897b076422c84ed06321ff4322864709e238f2044c1d929be285c1ab84e5097a11744088bb9036e110c99a891d01121934337878b27521de46fb44bd87c60d5c4088cbb19ee147c0da86f327fe12f250bc44d142e183ca6488f095330ca418d8cba942f285c40893351771285e4088319177219bc48e49dd916e484c2be88f1902246fa37ac72913ba422437a87ee8f3311d40f1811f0dea2adc106448d8f321232198c47503261ebc50b42a582660cc405f82a5059512f667b8cbb1a522a646aa43dd8f4a0f740bd910b11e212f2584c4312699226621888990f0e4de21bac899220a26820a6c14d247222620a6c14d06e92be6020804e85f7484c17d4089a66a022448e43758f0e0dd2576c32107d6119256fcb9b19360d646e544698e5e0e5c16b872108d12b5e19d8329187d0aae15592cc959b137c9054a599b524ab469444eda48a0c644088cbb09da33dc18d8a2511f61b6c1f28a591a512afe64d80ad17352ade18890dc955714cc2d789568b2336949a48d24854b342c152843d0b2122b64d09105115925f6299897c9553172c8384aa7a78a15943f64aa5887a1c7a551c94b0a2115c6309857087ab112c19083d485ff11640c987ff05fe1ea43d7871d14621dc21eac3d508c92a861888192953f1e341064a9da1be4a3c3b84a9b815a43f44a94a9988960f3c1a4952107812a263f887f30cde1c2c367933a92bf257c2b5403b88821fd498f803a86df0dbc01d49b9820626e2517c5ad1fe90a46148841d145d1b5e54b85b913d1102e99a86f51bde189423a8443036e1164544840b0dad27a623189e8952f118c52984f721012a561eb83212696275a4f4c81313d12a4e0b98a4a856714d415987b29523)))) (q (q (ReplayFast.packedGroup 6 0x186c3994463837226da0fdc35703f504b61ab812c8557139423140b5816a0aaa3f7c42b10e90b9617287f88fd324cc00247a7a8de0afc7ce479f8dc629c23cec4d914351bd6708840f0de918c620a89e308f20b5a1e9c0ad06920f4c44c446986920f4c23443d187a218c207bc0f7297a491c06b47918ca61c3a399c1bb0a76503a384cd7d02f634ea378c6db008a0bc236cccb70db232e2369c34b10f91aee49c8b0e8c8f154c17845ff8aca17fa313c18f02a9147e32286470a3d188e77e827f214917fe4958567071117be25591cc8b7b3b9451b90088af317bc8f744dd866630d2206c78f019d0e4e35a86bb019d0abe157940085d703bc074847b00410b4ea868f02858f1ca428941fb858e04b42ff82eb10260b4c0fd86d685a718b40fc86d71cda0b4c36b88050c4639742298d771d561e8c21d81b712721f042f6945705024a2409f863f03ad0b4e38486d6858f274c16385270f310b1e09685ff05d60b4c84084dd08a610ec0df862d13d21bc414d8393102a203416386f2872727a431681fd02e616d4229857d10ce238c43681b5037e189ca79813f247a15e46c186f31aea32743ef84351d560a9c1c9840c8af3524440485791aed13762de881515090b4e175862d03f210f409682eb036e189439c891d266a1e4c3c6879108b20a0416986d329de1ccc1bd84dc8f2315cc956891d099610f40c787910f33118c5294791a9e6030c1c085730c5a17542e381730f223e3c83d82bb101e29d23c8c62d0b8e17548494739901e29ba096c12d08c61ce409688131ad11ce6096817e84df1ca498288650eda1e9c137412d90261ce409688051cba35f239cc12d0e6f1ca49828e1110ca1e9c20c820b1ca61d9c33587208e47486451047099cba16fe40989e683f718b40fd42c78c520b1c1eb81710e1248f4909813f116e37e41e08cbe8b7b2a144068c24858f16fc6d641fb8de207e2096c5ff05d604b440788e6825b04b40bf862d058e20a2096c62d03f6203c53788130c5a20a499a86250b7a29d4590812d14a61bbc43282f28e0b031416f45ff8bfe204c66046f1a9ea07f22ffc5ff1026296a318cb65066a2df22ffc6d71cba17e640989da8b4b02a40538c8685d70bac40984f7101e3432175c5a503de18b454b84f705d620a22f9c6311f41178e112947e8b4b13dc5284591900a327a2bcc5330a9115be2049340895b14d431089b509e61bec3ba879f0cd21dc222dcfef129903ae075933e8813278c23c834c87a30c6c53f43a786360ca465f434fa51607fa175c43d25090ba60da817105d2076c17682eb11190c5e896894c861f1ebc3d4820b04110a6e22c8e111051091e311831684531134a8a4209a4fa11e442b41e980f23c320cac0650a2503de008800d032903c67aa9479095a3d1a063c041090102260cb905c802f02242ac8016803304c496940178112110400b80190372031c154888701e2116c6f5951d061e055c05e81e900d203da063c089003225a40634169817a08a2063c0c71f22091c0b483fb002e4ab40448eb5003227442ea82a522bd05a600b80891d6a00640dc84410696115c44788d6818f005c0448019255a3ad410e81ef0882082422f897301b2249418c89d10fd20b5c0c8834f14310066044801700320aa40fc80c10c4a24749168168803307e4063801907f6313c04486251fe6091c0448019123a005c99a86251ee61bc49568eb507a2209c84784190026063a124c42b2a11082675a821d08821fcc3f783a70cb617cc3c6888f0ffe1ff40a8c699019d031e0448017003207e410e80c129de031c99a891d02a2209c378829b041247ec03e824924e90f460b58089003215bc5f94247848e2b5c67b832118e5091e66c8d7f064a315200cc5e303f1005e00b92a70111005e00c824719b235ac00b80891a6e2e6c3078d0b1736051c2188349089e0f4422081c70a9e216442e8d731142227430e897b06fa35e43c085370fea1bc4381872103f210240b5879d0b56292a00bc08903de300406094ef027e34dc2278d0b07a21104a2b8d79266a219437885a7002e493c2b74247848e16444088d28848f0f8c00c808907ee091c6f785a51fe5091e00c83f707c6022412385791c8a25cc2d2c61d0112058c5d881f908be25cc29a85a501e6297c49245a58baa0a948244579a04e091e0f78e4501120304a77813f03de00641fb8247266a2474378811f07c6219432a8cf11b5e0ca40c78bf31a9e33c47188524848f4cd4044801903de0304a778017249e266431283f707c61104381891d282a1e7c068891d0c4a02240f781b70ade2fcc2ea82470eee1fe485690a30a0a15e22b7c7030e4215bc2ed941f0b4a127c4d8456f892a16a42fa853d05ae3a72123cbf30baa205c85140198b2251241238cd91a1635ac22c85f9180207bc00c8925173635e40b5860f0add17e6685944908a6178c5cd814728ae21ec6bc45e3811211042f142478bf251240448441102223c422c887b0ef234a461085bb0ffa18743128bb1124a51340b182468bf30224220881111e21de469486550c3a18945d8403b8c3a00ea2c8c9230111156606287050c424e42159c331087a036424687230565151e396951889e71bec23a8e3303c6103c39187fb0d261d9a1b2c43313fd0d8ea0a840f02c21ff204fc6b310310226044809f09ee07e215cc47511fe) (q (ReplayFast.packedGroup 6 0x360c31581351ade07d49ef8b9f19ba183ca81857d1a1e219c434885b114a23bc3948e11260a254c29484190f46327c24389d70a263164092922c89cf02d47098d8288ef0fa405f40b581ce04d431581731b0211dc43488ef0a52214c433885b03ea2e7c39e81d90ae616ac05a8d65248a337422984e70b0e28bc2ef8d77155e343c3538549063216b48868c588b5b1e5c1a583f1044a178c1c48425299d152609a85ab016a359469d818f07be06b425590c121721a4c46045298b56162c273c7a30f4a064c69d4477a8ba2a2a09ac52909ce11dc6be80b51aee16b409a452981ce4f546c044e781ce11dc6be8d8103e605cc602413581ce15144138b9f1b0211dc6be81f3180a05242a481352652170c71184d909ce35ba09ac0e708ee36040f980b50a8a209c5cf81490a9230146be85e11c6e38e481184e71ade185426c85290bf604d405b45e181ce05246028d811afa4bc40c68e211c4604e427386cb1add170e99480ef204601ac2874549a16e21d482c447781ce11dc6bb8a071b0111de0738d81016a35942e188150c690ade9498041116906263d68e4e816b039c6c081f501ce36042f08a0701ce36042f085cf189a2e7c41580e71ade35dc0a4860b1b0217842e785fd1b0617145348cdd03e60d646028c9f016a062481182b702e21ec469d418981ce17846c085cf14d233740f98c0508a605ac2a4897108ee06222a4c5c51a760f7c52681ab0bca2144471854890fb039c0a48d8103e6301422994589057039c6c085e10b9e0064a9c853f25a517860738d811afa20ac602862b02e617842e88d770a6616ac0fa897f173e34ec30581490326215c3d183ff0be517860738d81102e039c6c085e127aa35da2f0c0e71b0207d42fe85e10c69139e0a4860b0b6214cc31581b509cd17860738d7d0b622e7c0b98d831b0218542f090b70eba1d5c3a590c3218a206486345e18292182c2d885450c5607640c7930903264aac3d18e231d5617841ff81c690eb4ca4978482b81ce07cc6c045fd81ce360441585f1266233743098d77104e2e7c0f98c0508a605242fe8d7d092a26722fec0e71b02184c6bb85fd10af18ac0b985b11d5644e43dd923c9057039c6c081f3180a18d44cd85cf1aee35f449c8e131a75209e07381f51b0120560738d810c2a184c5868619173e35bc252847f06aa4a3c86f803705be327c0568fc91da612dc40a48198cce445240bc1f3180920561aa8fc09027421c84782651df908e611c817b2109203e19283211641124ea308492900b20145ac80ab16bd201605380a9185d1f4e207911e8f8f3ee415e82bf1f2d1f0e93289e51fdd1e663cc8be50f062fa23ccc785143d1df63be8a3f0f8646d43e392028efb1e0447b87c323ee1f4c8db477981ce30ca2dcc0e70b711ce6795915d022e3e8a39ac1111ff51bf60738c9b25ce2c7a350ce4307811a5e087811302363b82318c0e71ac22cac1938ce4832b20cc0ca92528c5b18b46368785188d18b63c18787189116e673480e7163e16e45a1462992122bfa310c0e7100e33e2302c0e7100e308a2d6cd650b5a35da2f6c5ed0bf3201c4018c568bdb31dc4088c588b8f039c69b90e3180116fe0738db88b73039c4058b408b6b1b7c36e8c948aa30c9c2258de51b19132e0738e68895b039c7348b1e87c31e043fd43cf8e76117435043c796fa38bc675435d8e660d74175863124990d7639982eb0e690c5e22983e9027e515a155c697078d084e6138c9481f70f3c07d412d92060d7208fc85d10a61542073c12d0c5a20a408f928b01ce07fa0bfcaab166d04b627b811f81ce132a07dc427262903ae28485fa81cf204c07d80eb01ce203c109811e81f703ac07380fb10f605fc09687390c52203c2e38a77141e54da096c62d01ce20a4096862106ae03ac07d85350f5a091c23387ed01220582123c7010dde1c820bfc12d0c5a039c41480eb048e03ea096c0e70f3103ee4078d7a81cf204c07580e7025a1bd415540e781d6039c4ae817e81cf03ac3be887b0bda039c40280fb10b2484c49485b881cf0c5c075877d10f617b40db81ef0b7e27b40738974862f03ac0bf412d8bf24f7c09642478886091a155cd090427491409641fb865a0f841098407102905fe0bf82ab1ad103ae92280ea823f204c68640eb901e204c0fd8779095a0c5c6868b9d19b616d454b86052a0616446018d39037218842568317173a14d406c80eb0f5e277c55587ed0dfa047c0be853b0da91de625689d289f713ec6ac46d78c4a29522a3c72d0a8e03d4a584625828e052c5cb45f990262762256c4ad062e4392256c3170b7218b454b84ad03f116e627b85be8b2305d4548442f86c626d218bd24503f610bc18b891d088618942b9862d25161de439c8799031e26441fb85b502e653cc94390a2885f16e418bc9d3248a1b5c06181ef0bf2205c0fd8317102616fc229857d10ce238c0b9857313b21644153842f1032209c187c459061e1ff2413c9d90b7e06d40c785ed13220fdc1a49242903327644c69491284a25d240bc1ef0b7e49142b9862d03f617642e381730536063c4c883f721451bf64078d748d0b4ea43988012862f28d418b461b8dfa00ea0bec61b02f91076342882886df10741b7481588662a6a406c60912f9187630e8aa69013112c576480590262a023fdc60b1d8512b672e84ac8e67) (ReplayFast.packedGroup 6 0x2d542dd85251faa052450b8aab10ba11640c288e5154a203461241ef820e06fc0ebc17f1052075c0bf81ef0de60f440fa8b5487a3438c49c818503ea04d49568bb283df075c0bf81f516aa19542dd83ed08b204d455281ef065b06140a58bb283df184c22c8173089a26fc38f85b30ffa03fc2128413097a1e8c114867b07a20cb42988b630bf6142410341d782fe07cc0f78816826f10e409b41c382ea02fa0bfc6d3168a075c56589b125162ae422f8aa5030a14a40e1817e8a53070c59b89b10da62d1430b81d71596138c0f88b2115723f5442e889d08be25cc552887b15de061418a8b148a2b1a946f641c393621b4c5a294e91362075c56581b90b96138c0e1816b02ea2c5422b81f103da1ffc28485530a51070e4d881d715961b4c5a285cb16420fb427185ab03862c5422b81f115721ff455287a3030a02fe05f85dd1495070e4d881d7159614544d881d715961b4c5a28b2107da185c4b992ad15de070c0c2451583e22ae20ebc1d70de9059629b853f02c9075e0ec81f70886075c59083e3089a109c4d88515166e052c2e28983130e166457e8b15247a03ec1a485e905d11456221851509c626c459081d7130624744c3846715fa1e2c58a80fb0706243a28acb2103ae26c4a598869114a48744c38b148707219449d41d791aa06144d889bb1572186421d8b2107da16644038b45154a260c99a87950f1a261c20b8afd166e2c542e289390a2a138c434921310a622dc0d581ad078204fc0378aef03ae0b6449d83831d8a1a741fd4599936205c458a89870b3126ee0df955291ab2c844d881850b32223e30b95348deb2d14369c807164114565908c5f09c611444d8817103b6036c28a8599900e2d1228ac619123a21941cb82e50ff2166428a4329965a339c1938d62863f0c7c457832913a10c7e18f833510551aa60f980170e12202c47f45eb8d4e1aa462e45dfa1be26ea292c42b2a65047e0a3811f1d5d13ae5b584bd1692117c4088e1116ed12f65b584eb10222dda07dc17101f612f429244eb89d62dac2ef880716f1177ea74888e89d7223c0ec81f716d616ac3698b71140e17445b98b6d0c5605cca5983ed10ce21a446a885311de06b470982eb260a1ca45b48b6f0f461db44bf858b0db617ac2ef84ab09d51b4e5b5844d0da62dcc71a8eaa8da72dac40386f516f10b2e1f886d2839710cc0e582ca946f051c9568184945f28bc81290a703463c1a517ca2f209a065c79f4a2f833a066477b42d3945e0b4c0d481a71dd128be77e90a3034a407a510cb6f0dbe2eb24e5c9cb17a21b7c6094a1f94ae304250dcb7714ca2eaa50bc17302ea2fd2295c52b1c3d278e72087c91c7506c605194470842105402286db03611cce1f683e911e216fc50b88291436278a175c73305d6282a50dc3ed07d223c4198829a9053005c4144a198d7a0a8250bc3ed131d283e21d94f293ff005c530882893f7235c40388ae93db19ac338877093d3226440388a28fab106470847618faa1d243a7876123f923ae7f787048ed3202414d889912d20f6462f83c1124a1da446b488d900e223240fc4d1257d0f865ea8cb5127232da0c2cd0d01cf039c5f388eb103e34b44f48d1903e22e1c0c28fd50a3a34820c2c0e717ce14d440f8d2d13d234642938c8b11d60fb40f88b8703e62c2c30b885d10b6239445c92c507823404662887b13be061469387ed07c234824f4c0e717ce23ac1f681f1170e07cc585881f1a5a38bc42d88b908be16cc64583c1150d207e4038d0c8bc318ac0b9881e81cf039c2f0955281cf17845c38d0d089a076447580e70b5627a4693862b02e615f4433886910b6214c4778fd51a42174468a83ed100e06b469689ed1a02063c1fb87a5214212ac2c549ed91d6079c645895306ba34624f4c8eb0bc22e1c686842b140e27a469040e79a1a17845c380e71a423f5442c92132966349c21589e990f634040b883d71471039e47586130c6a23aa00bc0e7002d279e07393ba9127039c449471981ce1c624f2c0e717e5278e073931693bb039c6ed49db81ce37d24ecc0e71c591d36073874c93a7039c57d49d181ce31fa4dbc0e719f126c60738b409343039c6d0499981ce2eea4c7c0e7163d14be073852e8a5b039c296497d81ce2e3a4bac0e71a8125c60738d3692d3039c6ab494d81ce305249fc0e71ae524ce0738daa9253039c6bc492581ce36c2484c0e71801240e0738d6a91ff039c6b048f781ce35fa478c0e71a1523ae0738d2891cf039c69548d781ce32f2460c0e7195d22be0738c9a9147039c62a489981ce31d2447c0e716e922360738b9a910f039c5d2487d81ce31a243ac0e715b120ae0738cd8904f039c6cf481781ce2ee240ac0e718451c260738d928c83039c59545fd886627ea2f0c0e71a5234342f084431306261c6628d010bfa0bf61eb8171089a0c9c06e82fc8bfb07d458545e19a1a201c69645c38da226a22a4cb9f015235ba294c64103fd139e2e88b0c826b201c4088bbc816b2a2c0738d81026a02d46be85cb1aee16ac4138b9f0292182c0f98c0510f634ec0b883df152221f40d594d91a1e1e8c4278851080232843fe88a110b610641ed81c518b2028491640b581ce360440b854909ce34ec22885730e1202d46c1862b026a15f443488ef0a52121c39493408a93039c2738d3b08a215cc3848d81016a))) (q (ReplayFast.packedGroup 6 0xc9c76042b38bd22ea44438b9307da20445d393df22b22dec27583c1063622e444d86fd03120acc5d1848d17020c5407d8ba1169e07cc12142b38dfa062444385e917522e4c4088ba722b213ac1f693df16f60f0445b88a124261e9462f877f169e0acc5c046fd910e17a45d48b9310222e9c32dc87b0572175ca7443859fde0e12301c14f1c2117a64038b928b3f21ec28ac2fd031334bc28a89750b3e350c0c48d3d09e6259a0c4c9750b3e350c9ef8cc91a5e4564646831b031207cc5f6844d03ea2e2c95a88fa8b3f204469741899a5e062428ac8071a8906264ba8617162220446a18ff3191a10a4199818917164a2c95a8a3b17da08a469f418992ea185c4088d431fe632349ef8cc9054e2c44199921f031234f447d836527c24eca0c4cb1112ea185c4088d431fe63234053833327be487c72e851519fd055e2e28b1a81a717a41d7806902ae0624a7580d282af01a448f8a3d0272062a069c5e91f364e2c7cd85e90b3e0ebc301806903124e8406986fd02ae0794142835702d6224c32d830301b1196e0f888610c6a281c30a865b01aa042a2cfc0f10b3e444237ec1f313fd196e3208b27162e4f7ca7481f10a4a04d20abc5e901a607940dc8603075e01a40c493a1050a11740ab836b06064a7a0abc45d29c6055c33794772495055e390853481a7180c1d7806908ba4c2c927818b0272034c2af87fe81a711740ab81bb0036034c0fc8dfb06061ffa069c0d3025607d436580d681a707dc6f186cb01a5180e1d783f68bd30ebc0c79245123d15ae90d867502c215ac26d8480879f0aa41e74435a2061f4a1d1c431268d0e8643d84e286fb05ac0c384ed0c050be6529818485eb10b421a88ae85d3005c0ff41ab846e06aa162c051117e1b5a11bc01711e5088e3bc86fc835706ac40a84f70bdd076e9d1837c835717bc44182c5248a005c05a896907ae26dc0ed88b7078206ac46b842b133203046e08933127209bc49241ab802e02d44b483d7136e076c45b83c102e20ba41a388090ed222644fd8869043a10e44528e351242213c1eb8017044608dc4b687090b9206ac0d6813f00de0e2c14e87812409076e0b88449002e484c45094b303b6249406d93050e521e8c714851304461c242cf859305f2172486342e9802e26dc4b480b5074205c41eb844905d20bd445b8ccc8743005c4db896902e202d41eb84490bd24a94434921310a6229445b83a107460f0411b89d90f461efc4fd821d0ff21ff40d6865b00de28aa162c883002e02d44b485ef11ce438c49293df136e03ec18d826f13f506ce0d98427058917be265882902fd0b1605382c4895b12b447b40f181e2249c2f789b11e911f763ee8a8f1a8d294e3c287871b5929460a381491a451d068bf874123011f1e30b80168dc71f1c6de46dd8dc61b74a668c648dbb1b7c36e8c2e8dc7075c61a86e318ed02e605c81fe94934a3ca4b46d78d124d62109c98f0426029c5ca46258dae18945bf432d830a051c1964a3f88fa437c9b14a318c2649b24eecd43174e358c6c48449144d18de14e82a3076218da4e9c521131e3e024e4c6b31461236e12c88da8e57176c39591ac846708cc3b846f78dee2724105498f815202ac275487593ba263c4e9832110e92746408817e929f1c044a744ad93a212b2148c43905be0a4416d4a3787e24a0a4e8c73d105123ae06287a128be04ac26288ea93770fb4114473f977a201c5ce42798e7e09e48dc8753236509e639f82790e8e46c213cc7410e7d09b68508f39033e467212fc26d228e097c883426d84f209b486c49b1924e12a47ae498981fe093a4b7c00522965104790492781e217bc25984a71e9517be25b84b50bdd1c8e064872281e303c4a3c84b9095e470a487c1731d0215f246ac3ed1311209e1c5834b07f5209698493188943128424c85d68bc32fac5c48cc71a66114c2f08d3489cf139c932481783aa51d23eeca8f02e2303a37ac36103091b4e66a845317f91a761e88da68b8722f4a2584d48b3319d44a145299006075a25ec8031805119e408880718490f76415893f125224241ee897087c32e741f08bb4873b0fa4a2b41d783ae35b20f6c9272639075e41381d702fe07b45d5839d1b36119c675844b07da07c460894b30aa221a42008429085a22944bd8cb11b46079c6a4446783da2eac413845d0fa212f21cec39d10f635221cec1ed1756075c0bf8827100e368c2218983251633ac17e8c1083db201c6d181ed085606fc0eb882710f635241218d9705ba153c60885290309090e4df86170a6e119c53985fb03ee0e742e141ed9b361664608845f0372209c2dd83ed037e075c0bf880701b214d46d187a30c2e25cc5528cb101aa06140538333028e2aac05f8d9702d607b42848fa904863df22ccc1bf2aa6075e41386d30b561bd40eb8d970b96366c1f6859918221a74a7b46f5975607d441346d3904e075c9ea8d9683af166460881d7104e21ec0fa8d49175610ac16e41d79b36041c0eb83d10b32304432a869d900e28dc6d1459983e6209a294c45f15491456215896e897b201c6d143e1820e075a1e8c829020e075c0f7844d03b215cc2158655029216ec1f68173296608a40a3880710d206146d68853114a2094552888f035a116422e878100de353467787a5152a0c6c11187dd18d60f8411b851483df20a40f781f3182e) (q (ReplayFast.packedGroup 6 0x162c2f28588828b07f41a784f70b7103ee073808f03d1039e07388ff028a357c50380e71aba053c58b80fb05660c546b2843711fe0ca40c482dd03650ca60738328829f039c18a814f29b9051607381450653116418a8d651c2215da0a7c107029d05160c480e7062a35943d292b50b760e0c07380fb05660c546b2861102ea547c0a081450652139421b8a4503b218ac62f849310ce21a458b885b10a622944778953039206b42c58c93014a0134953881d19a220bc4eb807a8653039c6ad80e701f60acc18a8d65086e0ca46ae8399829216c47d0885d11ca2032194c0e711fe185431a832901ce491466883151aca2164909945d07072fe427b85768653136407388ff0c2a03ec15983151aca184421b81c90142140ca4e9410862b03ec15980e70652356c30788ff07064ab468183150b56172c6af83e90b222a4c525818917f205ac0f382b9071a324c6b186a901b6158a1c1c0e71aba0e0c1cc8d028707039c1948d5b11fe185c07d82b3111e1e34552843d08ba116422f87f319a206245fc89391abe12346b183590706324a1ccc0e701f60acc2a78aab031221ec6af432981ce23fc4df861701f60acca078c4d09b214c42d583291aba255c681888f154a147c1cb84190ff24d04a6183f486531364626835d0a3a224a18ac0e729d223fa0ffd23f02c506ce0f98bf8829b051c1ce410189b21cec88893410a22040438a40fb81ce03ec6b1814d029f039c301414d83ea053207dc0fb029b039c47f40fb83ea053407380fa829b039c31740fb829e1f42073c811248a03ec073814d19ce53fc376414d900e07fc1cc80e7029a2cb46ca87d108b2117c0c482fd181105360ff839901ce03eca7f8b2f03e20fb4605859f08060472073c0e709ee0e640ff80e7110e03ea073c89b056603ec1cc924503fe149c0a6811d062a112c1ec8329165a329c0d98867117236344268c0907ca117c55280e687b303ec0ff8c4d09e6175a18ac0fb248a339c72e84f319862aac670414d81f6149c1598399248a21ec0c4831515ea339c63d8e5d09e6029c661814d19c10c5607d852707320c5443d818907b2491490f82b308560e6423288b908162cb40d9c0fb0a4e329c42d81b31092039c9568d888817257407dc40b08d60acc0ff84cb03fe11ac159840b01f60fb40f88c070a2a201c6054515a48a2f6c19381ff22b24cd45e786db08520a9c05588410781102e07d81ff073211ac15983ed248a113428a840b023a201ca599213116e21343bf8403a96621ac448844d064e037417e85510312100c73880fe8a2b03ec28a81d68817491451d859f0dd903ee0ff839908d60acc1f6924515ea07c4561857d08162c0c21380fb0452062443d811c88170e640ff846b056605fc0f88ac3100e2cbc9568a3b08162c9c08e8939031115f6922839915ea07fc0bf831b15ce45642f4446b873211ac2be85e9900e2cba2bed245073211ac57a844b03fe05fc59281bf0c2e45645738779063623ec36d83e50fe610f4581446b88d606242be85e908d6062421592451c5e18c442d88b90d72190422587688c83491446b8ce68bd349142f486310c821ae64038d9509ee302a320d4e903fd17a623581890afb384c0eb446b88d60f6492281ff19ce337c717885b100e22e467492c50bd111ae215844907b20c9c23288b910b638bc0eb82fd09ee301a217c42b10290e6623586b9073207fc32094e903ea175c159887b0856062495a84651172216c4ee8475091a1c244a98883085e38ca235c1ff0d720fb43208399140e07cc0fa82b30856119445b921308d6363c2be8c0888d707fc0fa82b3255a0fb4922915909e60ae40c4870908d61bf466146b9873207fc35c81f303ea489450383ed100e302c1148d908d731ae44038d8a8d730fb40ff81f50566289c320c44b0d710e6632083991137201c6ca4399a48a0e64376c80719d11ae692281ff089a07cc5ed439986360c844038ca918c639bc32d82ff03120e64982465b8dda1c743b643998f461ae435983d903fe033c39083990eea36440f98c0b18be510c4348d1710a610e410e8e7d12ed19060ff86411136196c0c448d7857221ec2eb489b83fe07cc922870908520c6c5ed81f505660b7467092ad140e330c8718ce28e1307fc8ac81f3179e07d4159842b05ba328c9568a07190a438c6524641a48a07fc673831b29d2329c0f981f50b56079c2938c09056606240eb81710c1e14945488d89255a3452203c1711cad0d9647d840706c9132e0f88c08825b456437d8143136a185c09641ff83fe201c40881aa83ff226c32084cb03fe102c38441ff83fe226e00b8709900e1c22449c9bf0ac224740fb4887989a1ca44b19439282122168ec943f08c5220e68893491b0921863ed81030e5a52bc289481582ea0f5c27646a99ac61aa458b44939ab6124c5fc4809989a11f22d2cab1131e2e0a0bbc5a502ed1efe58d83c316011de61598b1715ce2c945128af485d34cd444282e88a2b201c40884cb1b2a1de415987d108ba116428a8ce68ef34914318ce2f10b622e4215844d020e1de40c483d908ca213440388110c620ca4193877f98f645646744779820e1de43bf92371c260ca23bfce2f10b622e4215844d08ca201c40883e519d2339c1988cc28ef338bc42d88b9085611343b4c32712011bf664289a51a2117a68ac8c7a862b) (ReplayFast.packedGroup 6 0x256c0af409b808608140b782450276026c9df859b12a1026e02182050cf2013c3519525025615e404d413b8cf2010c32c82050f8605bc0a9804f048a03cc18483030d465494036813b264205fa09dc189025649440c5842300360b540e840f389821dac07a82550bdd025601080b70316026424292f905a5013e027867900860814185809506020dcc58693b10d4603cc06740f58ec21d240d0874081e70c4c07a854101371b2c0a24095809e0c1c1b98b0d0086081433c86a32a4a378427e810327121c5c18985410276074c6fb890b087607da027c373012a378433c80430cb208140b787c3050a2c34027816709821a8c0369389013603a4079802103a6242c32881e38c6a07e204dc043040a19e432c816f0f860a141b98b0d009e059c26086350289025633c80430cb208140b787c3050a0dcc586804f02ce1304351952500da026c9c49391012a0494010936703a607c497b416789821a8ca92861509fa026e285876b0bde09e43b08498809f20cc1b98b0d008608143e184c102de0a1433c86a32a4a19640f1804f013604e428586410d9613f43b585ef0ec2281204dc043040a0dcc41981e3076a4b7c58687c3098205bc142806d0cb2008404d89ef02ce242c1bf877c874b166c1784167812a0b449cd861501d20512027c0430cf204c4027809b13de0db40b3823486e7010c1028373062a010c10287c3098205bc14286790d4654941698043040a0dcc320820500da0084533809d24d90dce0b782850cf2010c10286a32a4a1f0c260856d0c26187c1b982d385a613ca1b9c1e503f1095696e863483c70c1c1dc883283a71504285837283431d243a38753230d043e34b810f0e6a3caa0a9c107008608143e184c102de0a1433c86a32a4a01b432c81d302a6068412a869703c628120d0c15303a6028402182050f8613040b782850cf21a8ca92826d0342169479541a18236457c0cf908e82a7074c02182050f8613040b782850cf21a8ca9286590342054c1a281070b7a069c0d481e31de106860e98107008608143e184c102de0a1433c86a32a4a19640a985bd034e06840d4862303c612640898edc83c707349a9891908da0e9406a415383a6041c0a941d3808608143e184c102de0a1433c86a32a4a042c0f181eb03a615b418ac55b271107ae0f5873883c728140f181eb862a523a0e9c043040a1f0c33c86a32a4a041c260816f050a07ac0e981e383c6046c08a944483c715440d381e28aa33bc408c8ec683a7010c10286790d4654940b782850f86130408381eb027e074c1a2811b02323b4c0d0862e83d7281424c81d383ca07ac97690eb06d9054e02182050f8613040b782850cf21a8ca92806d0c5a0254010848525b6074c0a9863085a71544169462d80da010c04a8021040a1f0c260816f050a19e4351952509fe18b4318c5510c820b4a2d2c107008608143e184c102de0a1433c86a32a4a01b434b8ecf012a0084318846d09fe190427985a52595190609c93888c63121496d853b03a64e22317c107008608143e184c10cf21a8ca92816f00da19643178ec71d92079424a92f08c5f18b4774825583ca4ba49c582548c5b025433c93af259611b42d2c21d106d078ea4a8a1082ef05dc2d2410d8d22185c33485d10d7e1d943f681e30aaa1b52084c109021a40b47ba46239dd63bc40898eda877b0fb41de46038ec614722bec3390af918060028f3904e245722f4c583123a4cd42b0878b10021a4c2f2c6910ff116e67ec819b1fc115f619e832319b515de03191fa8ab31d8c3a591648aaf16ec1f681ac89e70b4c4de819b033e3bb224cca0303520674849434589e606a4a69421f93e2087c0cd81a51e010b6e7a090a9032e413a00bc1f3002d087e82c9021033e3bc201ac0170882126405e8035043e15da01ac035079a126405e84410086010416d834514d500d62208499002e02f42ab80350aed155e22087c70fe2005c31a85590aae159451f45578b7212643e384410fe61c0c00b86350b561fc40f981f522b2266c2e793090bca167c1f0857d211e155c3118c568bcb4adc72a87f88b73005c0f383fa8b670cb4312833b16b5146628c80e68b3f167c3af875d22b9167e8cf876322c116662a080208b17075c1f081850c1e18022c4c0170f8e18d22bec01722b215f40b8817303ce35422bec01722b230740f38a168aef0b6c20c85b28ac7300c0b98d7a8aaf1184a6c869c89cb0fbc2724551833206840ce8ef28a3f1a746ba451d87d2061228acc6f07a2315a288cc031af60ffca2b44e587da315a24cc0170ab2110427284990e06288a279cf5303423c0224cc441002e15642728943296e1e5424c80830252271224cc017088215642728943296e12642e8879501e213cc0779511024a257c16f86b5225912663c58675092e033c4af84990aad13ce07885131fca1a444af44e5a75a166424044d5801a00440f9818c89971f1c30b814483ff4cd40ff4287850e0e22249c73d091b20a40a2446b8ce24b0220ec5bb1345102e0a381491911100e3888b5b0c5a41421ecd42b04150e0e79b909f032e41121a7cfa5069e3e6415e8fbc869f0aec15f910886532abc0a38342862b046c08a8fb485670fbc46a410d8222043476741fd822604647ba407980f2039a078c4d501e2039a0f4c2f1275906ce4f68482831307cc00b841c829f))))) (q (q (q (ReplayFast.packedGroup 6 0x4564609822f1022075c8ac880703ea07849ef8ced089609bc70887291c264c146ce8de9082e103c3b78d4b1272438c315817b0d26366468d8c650caa195c10e813f28f908be403881103ae456460988071022075c9ef8ced16660bf47098d4a802f005c574881103ae4f7c63e84f717a20bf47098c8e802f23040fa881103ae29e4275880719664f7c00b8bd10a2e0dd41178cab0caa0b74656887b191d0dd64608a07255a32b40a68c8686cb3d9c8f3830723a50d8e145828d01e10c763c18e9285af173c24a883c83f73a6c28984c90c7502ae5fe80ab06e903de14083f11c0502ae4a680f70c321ca431a80ab0bae28ec16b40aba4be02aa07bc31d03ed02ae1b18729063a2b1c5e3807501560d8c9ef81db01fe2f7c5f883fb1d0502ae055872906c502ae1b180ff17e21fe43d193df17be2ff40558c19085a2f1c18e808f1d3603dc0ba8e29023902ae1b1831d129a02ac0968c0c81572f1c5fe836307d625348ac8bd30c2e0c74563833901562d441b281fb0db648fc5f240ab929a0d8c8ac8bd3063a2b1c0558bc717fa0fac99a86db0d424f7c5ef43759022305a18ec31d06c7305c4088bfc863b2ff418e8bd3129a456416b431d929a07d49ef8b5117be112c18d82d708ea0fb447d8c0d136a39741b18e3285af201c60c42538aca03c20bdc17b1c4a0f52123c9e9100e0f7211fc42904510836188840c831340cc1b7416d847e2204464836e82a31dd40a841618d3205820abc14502ae04740b68b1903124a144c386bb158106260ab811d0b5e10d42a28443087a1efc559416d82ae04740b68443087a11045598b01115a2b920b6c14502ae047429985af0e3e261c22f8b0f12fe2b020abc375028a185c2a2887b161e08345598a3b25164cd43e8899f02fe2b04337845d02ae05c41238b1910ca05b43ba87f712760b9418e858f0b3a424a0b6c86510f626fc30b87f905ae06243bb83f702da173c12982790a32467a123c145266a19bc4df8617048e1fe40c4879c841b051443d8b0f06ea185c2a2820d07a61dd412380990f2627aa1e9c20d0a4e2b94219887b161e14d416e8ac0841b2c641068535104108360a2887b161e0dd430b85450eea083404c87f30f26110458083d315c908363ba87ad028a1fac49d820d13062b940bf835915e50dd60a286170fda057c48e87f116022acc20784410ffa2b941ba811d10f6091c58783d316310dd60a286170fe21104572840f0ffa2474559815f16021fb41ba8469015a2c3c4ef8b18886b1e043c387831602057c0c044238bd60abc63743cb84f205fa1e4c4190cda1f4a1ddcb4d01522fea11dc23b0ffd0ee621c82e086570abc13c8bc883a70ee41958ad503a62bca195c57d065630ea1dccc570afa05fa1dbc419081e10d203dc4a500f50ed625286ae872f1294297437f894a14b21b9c4a509210dbe252891686db129424540e7897e039a1a9c6ab01cd0d1628d80e68683172407343238a46039a039c07301cd0c7e25a80e6862716dc073430d8962039a184c4af01cd0c1e25580e6860712a40734301894e039a179c48901cd0b6625c80e685ab12dc07342d18966039a157c6ad01cd09e635380e684db1cf42f642558a920602096d4ff0259088e0838222846b0d542ef4205a9ea1c8a0f1c0831431076e9d4898883a70c8c40741d188220dba028c0510dad06863b288188317132c1794189872e057a0c0c0b5164505be2ce894482cf19ac40f415f911e08da0aacaa5046d054e02084810906156c934413b88aa0f2a097c427068103de2278a9481eb0ccc3f740c78cd6031a079c34504d902ce8ae91630ea6458204dc14708a205c404d85dd09c1026e1f481db14961ee44b040998fe6290c3f64095856a242c371407780ee039a027c9cb143d006e02186790d4608140b787c32a4a0a14260804f012a20cc079812b013603d4242801b059e0b544f782d309be4be200dc095121619e402180f50136013c10287c301e605bc1428659090a08143519525025620cc036801b0a6e19f407b8021016602640fc92dd0bf503de0c081548037121410286a32a4a130426f92f900da04ac1698a0513e603dc0c6801b01ae07d418f85ee81ef07cc41440f5808608143e1804f0cf21a8ca9280f30256130403680c3016e13fc9df81391f26078a04dc043040a1f0c02786790d465494079812b012a20cc260816f00da033c04d80f5016e13fc2a085fa81eb0a140218679090a03d4485878f07924b7c1dd813b05a503d633c8043090a14e416783b705aa25944f7812f05a5026e3518679019e010c10287c3009e5494079812b012a20cc260806d0cb217d42f884f901320084282809b0ed603d431a85ee813719e40218485061a026c96f815481370d4c33c8043090a25943c7812f046a50841dc82d0812b19e402182050f86013c04d8153090a05bc12282850d46549403680f3031204ac18682d9092a025431380b2812b08143519525025606242428245098201b407b8155012903ce079814482a708140368501055e008417885410e4e493204dc09b01e6124a09dc0430cf20db40e6823502be0b544fc40f38cf2010c96e82050f86130431a409b8cf2010c10287c3009e13043519525013604ac12a81448137026c33c80430cb208143e1816f050a03cc184830309821a8ca92806d05a60db411a82d513f2) (q (ReplayFast.packedGroup 6 0x52740a1410f8eea4f8a066c6150326277c50e8318819718540dc84d90bf6036429a858f0d321dec3d9831908de077c2eb40b98b1e37a202ec0450eb21d5c73a403f89ee123201dc5cf189900ce343874f022100c610b80b9067200ec02e81f1006639e40184033817201d419e8339007600cc02e81b9005e043c0659227007e360c30b84630882033201fd1591a1e0f9c218803e8197017473c810f01720cf419c805d005e032c6c1410f80ba0aa40dc802f1402017473c8033086e1f8405c833d00ba00bc083818507ce0df43ed40b98076017401780b9042e043c62c93df0bf1043e30b84630882032c066c1d10fe9032e0fe84628173085c02e81b9005e0aa4500803b00ba07c419f80331cf22d8c0c283e30bf2221463b403b820e088c02e802f0076228c19f80ca8077041c19c803a806701740178107019a0ce40198223007702e4256403380ba043c0198e79026100ce02e810f055200ec066802f133605e40198187155100ce017805d0306041c08e83131cf20cf419c8033023e06120c1c1b9244d05e622b925b0fb650b40c184a2821f0334197833900ba00bc0f08c97285a266c989824d10c100ee066832f0672041c01d8c97193e4ab403a81f1190629ac1fe899b09d6051c0478eed126207aa01dc0cd067a0ce402e803b1cf2360a01dc05d05520334017803b0505033602e802f019a043c0bc8c5318b207c45ae81d3055200ee231803b03fb1c0c4dc41d398564ab4535836b1336051c03b8341068617f20bcc05d27be0cfc08780cd005e07840f38c76821f033402e822310fa228c44c82a9067e186c2f7410382c6100a066c7e10bda4f7c02e40cb817217ba02ec02f1c26074a01fc5c52a1100ce0f8803196ba0cf45ce402f820e032c10b8031021e0f3c0e9872909ee0fec15993cb224e07ac01789f51fd100c610b83cf007e041c0e9872909ee07ea017c10f020e040c01f899b005e0acc0f5402f805e00cc0188c4d005d00c6017803f006613346f087710062074a019c1071b8e088a018c10f007e041c2e788d103c20334154852703ee17b49d4830b1c7e44447488eb0805f0acc01f802f0b5600c408781eb047a0b4c0f2818f2616269c9c5403182260464083803103fa446c0198f7f03363e340f289148063016c018805d05fa16e2017c113023200fc01784cf200a016c7db402f823600fc08781eb1e7608f477684cd09822c346f08f3d1e6e3c3479f802f04e62aec9338662820721d40818e7a8197088c08380cb10e900fe0bc803f00ee0acc1fd81eb1e720c8c1a281d707ab27b4a3140cb8552375c73d403f819607840e982a9056605e401f8dd7289d00fe01f80cd03d5032e06582168723314c3c18c5881970acc0bc839107e607ac37f80cb021e0f7403b8f3907aa3cda1eec50b273e1daa1eacdc906020c0c79d8f3d076b4ee4a494391a70e4f2c34886c507f60e42087c3fb0566043a1cbca9f02bd0dd6550871d01fd0db62e388f086d7311419f8333030a45646144283865e0ce40989159192d085e08381e127be2b420e9c1071382074a0f0c1e106720cf41978c9c83c3078419b833f1855078626e8c56826304c419f833918d504c66ba833d18a503b650388d305e2437a005c00b21da12ec0768f0b001643b40d490e7033e41cc0d29029026243d41bd944c8263002c3e590ec812f40cc1b94039826200e448c8021012e0dac0f093da822304441b740ed81da002c26890f881db002c87680ed21d20c0400240ed800a002c8768e4705a203b487741678d261dd407f87b282cb234c2d14111a5920dfa005c00b21de00143ae83d51e16059c002800b21de05947f381110e320faa0b2c16707d6002c87783d502ca3dc412c80af06da37c48c68f0b02ce0014026836f06ea231a0b2c16707d6085c7ca839721aa0f54785836d02ce05942e88005001643bc340804d1bc243c432e83b50506241c1ee90f2842f0e5c86a83d51e160db40028167001643bc08b8025098243a4340804d042e01ec879882d07bb02bc185855f256618dc1d7837328a643da1cbc3d51e1600140b3800b21de1a0c02583dd1f2a045c012807b10624c6c26088df121a43a41cb83b5042e13a432f8b3921e643c487a90f702c31b3c0b043dd82ce0f741f5c4c121d10f761ea800b1e16012c877868302ce05942e88de121e219741da92ef120d0f56267816686db439c00587d721dd08be959836c82cb059439990e682cb059c2678f0b098243a4026800b21de1a0411785730b9a0dcc46593a5106a0f541ee83eb053a0c2c2af8637075e0fc48398197205201040b285a887d73c2c0268167001602bc86a8f7110fa445c1c783f9046e22643c190f506f640a401385bf00f50f7678580051fce04440a2871902561d4c6f090f087ab059c2678f0b098243a4026800b21de1a042b98373118e237c2e68005205617bc3b5837f1bc2045c7ca422f801643bc2ea85650f9243d20b3c00b21de059c78582d50009059e00590ef000a0c0c87493271e2243d43db90f6801708bc78584d307aa059c01b85cb27de002a1eac22f1e16134c2ec8e47123508be117800487a71a2c1b7437591be01d41bf422f845e43a4266830685fb0734994422fa67a41cc1178e4701d908be785819726ba40a20f0c3ad06d505ee403817b046e26820bdc81103ae13dc403881103ae) (ReplayFast.packedGroup 6 0x3d8a152c01309b218541528eb723d21b2c18f881723ed0a9600984d90c2a0b6416a8ea723c2205c365429b8026136430a8ddd1ec650449c6425d84ba47548e582d504b63d4212ec25d04b608da12ed1e9060e3da412dc03727dd08de181830d1eb507ce0f9801283eb07d400941f98c6a004a0d5c80717ed05e6388818f160e29f48554169883a0a9404d41458cd61afa009c0130919038e332882281871174342401d803a002c0619560803b096c13d801c8187097413a8f1a81830e2449a8940807f440483f83af007d004e3948012807f3c5c13290e0802706ac0bc8971028a030c3b686db008a1dbc333803f046e05a400986bd068203040fc861f053624a40c785d90f4a0db486494f50f2103060a2876f00261af40bc81ab02d21ccc061876d0cce00fc32d89c3031e038c18783f6802705e41fd8733028a030c3b686db008a1dbc33381ab007e07e430f8013018224a414dd26d0ff21b4439040c192e200fc484836d0f4a462c1a38b28802705140618179035600fc0608a6311ea196c1db836d002624a2071c0e30bb2428a0d5c73d046e201c14d81aa861f298c0fc4169807e05a44b842ffa462003497e42f58f2e0542119d0d30465048603b832302410b86848875d21290ae64018d76855b11048dd87f312761dd44bc42ab8c520c9c19f8cfa854b146420e817e845f3cc48b9831f22f505ee36294050555053633586c881372c6404d8ab5054a274204dc09b160a051421d82ad158a05ec5898987045d026e58c82ad158a051404d8ab502f62c4c22c87d1045d026e1568ac501362c4c218814d07410ab658c84f713a105ee0bd822f900e2cca0bdc1450fa2117457b822f07ae52cc90988b7078205ec57442a589ee2082128c61509a618d2123c24716320fa42dd814527be2bcc1528ab303e2094456081b502e6114c871945d073a2c3c434814b05fe214c58d8ad5035a266c03c42a58c1a2a4c27b8ac0848f091c9ef8af3116605140f88df9062e2b02123c1450f0a0d5c2dd93df15e60a9458d87bf0c12092c55988e103e2484c12342a5828a4f7c1f4878506ae16ec3f0899b04de06e422f81f101b22acc22286110b22051c58783a3061e0d1c361426f910e0512128c785028a21dc496921327be07c45798247a8ba2b020dacae5036a2b940c484e3048e13ac1218aeb0a4a21ec57181710a9e2af40e18ae08487090c0a2424795ca0624117c4e3147627420c4c18915c9074633585c0831306240dac80715e106260c481b515c1070e22f8154836b10f40a2861710224ab40bf8aeb08ea0cc44d48ae312722af20c4c80715e205140c481b50386264c57141c3889210fa0dac189028a229c43694b3036906262dd83e509d6062457187a5038506d60f88abc831313ac4038aab15e22bac15c89d0830f2b3c0568aac81a311d40684183857e3b2a0a7d29d029d05a60b88908828701640c440c98b9e18d2061d3051c2203243f081430e52030c27b845908ba194c6f48e6f011a1c3c926934112961af41234143818613dc0bc89e50baa0a940c7873321460fdc1fd8169028603043ea922c82d313dca6f40c98e7a05e40d540c38e7a030c12881aa8187201c9ef822f0306050c0a2843b09ee242449f882b0c121e0c06180c113aa03242ed826f030e1b6c17087d3055a1c8473140c9845e05140618183028603044ea893f27be20ac2e287830c1213dc4848733019209bc0c386db02d20b7c2428a0f1b7e0e048d6418790d22294433892f0fce100443d858512e248b40b883db1145032622d8234818724fc117818302864f7c41584f71212114c0da81450fbe0bd445782a70896030c064892d11560d1c0c381d0819324fc3c18877120603240d940c3915e0bd42e287830c1205141378867125e1f9c43b86db12061dc406480c30d7a3fe43d3444b85ea4f7c49f87830c1213dc48485db04de219c49787e70db6101e266877084df20ac229872910f638a42038970830713dc21b81790896115413789db27be060a137c2dd12e1060e44a885b11721ccc21b87e108ca09bc0c144558fc21814484444b900e24fa117c4f70fc2279c3888e7b0e6609441fb872b234a15cc39e8729092a0dfc8de919911ba1a1c117412f869204ba21ac5d10ace1594a41442d8aba2b6a025c26500960f1438d4429805209c403d441d86460d140eb440da6124aba205ccbf100e327217bc05905ed0226044820485870b0c766440582fe20440c0440387e636b21fcc01719290fce4038d7487d72ffc0b88d3487cf020c9a143e3900e36ca1eec80303010dae16a836a87a3011c03d43cf85aa4a3c8f8437d9ace182c5ca436ba0c6065c8614353904e0ff21a1d05b0f92417a19ecef506063bba19cc07906a63d520a6c1730c5616ec0a6814707d2107423b840510a21ed49fe432f80f206b211fc3ed047d0c4e7af8307239d0c2e3c0815e85fb31c46ce948d19710b3632786450c9a0262141c3d118dd09368d38f45060e466a11eca1b09d61b84510423b816a16d464e86df0f3e075a111c23b0ff9085e215842909d5083620584ea840b47748e2936b217507f67e491f109d2476a0f0cf5314f63d7a0e9c34b0bc608320e8c43b059a4a4ca39418790de08120c1c621063627ea0bcc4591c2212320a1c4930bde050c709897c82870e3c4468493035504c60dd93e4823f))) (q (ReplayFast.packedGroup 6 0x29400180891e9a0c041898009015a00f41da40ad87ae029600180891e9a3d5c180831326ba3bdc93292fd251e3c5c011803d0aca0e8c76b811d1eda0bcc3328361014a046479940a582d2026c00380e129f60f92003c203028202b4052800710f2086a070c169156241f47084089800602247a68f5706063d92044c08905aa0c1c8e84089a3c60c348e2405183464652001c00900060f6c26c8347282207540a840038112000c004805101c2123494791e3063e0f3c1c081d481c3002451682ff0712478c2fd831f0aa647c2028d2650112000c283850502a6244c51682ff23c6098418f91f10aca4fd4891901323fa45548ff906900a2241407041538be20224001849f03f24dac1d193f5251e41a40cb90ca8113000c7b2866b011211f42408389001a48c41d181f8811319ac00483d7091600f4241855307b5000e00180891ebe0b447ab408981120e8c2c9800102a605643db8f6c82a702242c6800909150226352800902a6244c793800924ca4fd45168f1704c23bdc1c485650aa64e247b685fb1dce03842828871058a3daa001c2d500f20664044891303c249949fa8a2d071215942a9905d032e0b5416c84870012453400291ed040a4e24070869b201a21c48f588bf00050786004815281130b5416c848700120e8c2c6848b27ea11f4322808883330b5416c91dc82a750440a8c3d7091600f424186490c8a25ac2a14113899e548a039c33d1de1017e267807280a7014c11b8f5105aa472a029d1d500a63da418391e880a7014c75b834123ee00dc14d89b280a700dc0298feb202a47a40008757230a1dc4089817e80a747541a091f700a641ac12e93f480a746140838151219e47a401b8199236e049c094805f202a3f4c8ab809300a505461a091f723d200dc00092af230a1d6c1c081290ee23f4c274939103ad03b6200928e81170c341818ef080bf017c045406b80d62e32074c3fd13020fea033c0e900ce00dc9f780ed249a15a43d040ed80ce00dc200847e80e700dc03940e980ce00dc22a8073aa4604a423a406780ce04ac07281f880cf0d041fa80731e5e374c7a98125020e142c0338f610e9e03b4489894b1e4603a4177815124ca3fbc937853b091503b609280731e5e3d4c2858f610e9e0ab41ed8dd303ae03b40f0407380e607f409283f500ce028c0f9822f02a60fd40fe850b08aa0f6c524422f80ce028c15680670a1652bc4a59309031a19143b58483090214ec17841fd87ea019c0f9807305aa0adc0fe94af261206343228483076e14ec27041fd824a019c051859b0a0e07f4245848d251d07f6283812500ce028c285822f23e61d3c9c4848b091a49ac0fe81d6856f01cc09283f500ce028c0a98455056e0dac1ed928e82a7019c4a584a306d619140a9407380f201cc09283f500ce028c285810722e23f048ef8445229227f48ee8671074a087c0208483076e0c521d2d1dd024a019c05181f3074a03b41c4806703e6138429d818c874b47743a29219074a4c22222c9130a0e123415b821f20b2034c0d1919c8843006422292f087eb03c417bc66b08021242176c74f258503961c4834706a9014e02982ed16ce03940ba930f118e0bda133c7c505da099c43f88970c710b26348814482a33b4c78982c91eb9035e23384bd016901ae0ba817116a501864f6848080bb36cc61294f70169005626e806100d611541c485052a5600541fa831102a2278c02e81f30ac6285c1f140158256003400a81f5071211e406b93b70842105447588f889bb115426e44e180ce54449c444d1871207e401a84550712138427982530aa61fc43f684150ce21342279c38900ce141ca8884a30ac20cc43f644e790221892270c61d0255137625193cf0d3e1fe20ffc4cb03fd135629d85d6827b28549ca813c89a320ec38542478302091c58043cb80ee0f2a264c3fb1cce0fda25fc08f03e6209225dc127094912e63489340896f32740538b9c896b157c9d4429f844a19ac14f44b389261682258c4bd180912be0a2814d148d0ab622a83db1539046e150801b05450456156811b1f8e04547ac411b8236046476c42ad9f5e45e408b8f3480270ab4009425184a2004a256d241002503260648012886b10d400940ed81da004a0b2c165002512ae425801283f707ec00942d785ae004a01dc03b0025033606680128197032c009410d821a004a096c12d002512a62b88012894f46ec00944a5907a004a24cc4d50025124e469801289232024009448d9462004a245c6cb00251226273801288ef1f4400942b7856e004a23ac8b5002511a64df801288c7261c009445b9306004a22bc8a90025115650380128897266c0094445932e004a220c71f002510fea74801288034f5400943e5a996004a1edcc4d00250f5e49b801283cf079c00943b7a5ba004a1d1c5cb00250e862e88012873b173c00943898c26004a0f8c1f100250e06319801286db186400943478c2a004a198c64d006a2152193c0ff0d9e2a8218bc6530ff10c3e15983fb0b3d0a9634a81448537191c90c425d8026185412e924d0f421a6c0918061041e5494094941a84bb0974033825b0026136430a82a505360c5c75b91e9063e0c3c8fb43178026136430a82d905aa3a9c8f0830f83aa5044a5c429b9eb63da4168829a854b004c26c8615002211ec1528f5b1ed2377416886cb102e) (q (ReplayFast.packedGroup 6 0xc0c79e404f811e248ca77804f11b601e407d891300e63d0c767836102ed013e0278ad3155a026c0c38394809f01dc4028ece80570e84335804e800f001c01583fb08f211ec03583a1012a1b6c022829a812b49f426d8aa080d7001c06285650ace24ac0158353082a4ee202bc1250f41013ea0285e50d89001e027800713da0dd41fd404f87420e8c0f9804f0b56015c03586c700ba02244d98094815b326440180350169025636384d1067209b2035c6c70ac6315c03c82af1eaa12fc85c40579022139436381f503e601ac8cf83fd07f64ab406b819327ae015c85c406b89ca108c19581732966162c43492ad10a60cbc2f6404f809e20441d083a300d6013c2f6809503ea07cc1f081d70856035c226948d100e32fc6d992a704520c8467d404f80d617b403580b50742013c28c8528809f0e8403c809500d607cc1d185ab1af6300c2b181ad055e213c0279213254e517466d409589ca14641f683ef18a101ae95683fd000d013e1d083a30b5617b403c800703ea07cc1e683fd255a1c342f6806b047608f4027844d121e1b6417e86df291a075a035c6c703e6000c05284bf01ae432c2b1805782e60f8a003c1f5074249942b38565074616aca418a6b000e1b1c2cf83e103ae0614307814729a20ca416a904a800f0e842b38565290629ac0f983a300c2003498480372a8e001c17f80ac8057159c2b2802b00ae29ac2ff80fd018a1bfc1dc402b80560e8423d855305364efc0358a6b00ad00ae2b385650742107c20a8045296a1b6c8968a6b0056392470d86f51d15015e2b283a303ea015c05e859f07c202ec04a87c91d1502561d08057017a167c23d85530aca0a6c9df82e900d644b404a8705081501ae2b3856500d502ee23d85670aa615941d0904b1d0e0a6c9df8147030a01ae2ff80fd0771015e23c83a10d8a4e7c25c40078ace15941d183a124ca07cc0fa83d513da01840119309006e0e0c18183071e7a3bf47768f431e1a3b3c0bd80bb00ae1604332836100d6001c3ee40bd8ee21dbc36d8045081102ee335939f280a0932059c4cb0cd102b69e7876e814b1d8c8bf4089a2ea1d7c8f1405d8eb21d448b9402b8e7a1b1c01540518002175a015c3fd14d602cc3aa875b233d0006000839d074216ac083840703e607d40158185065a0f8428f851d0c1610c45258aaf2a1201242b1885d10b6227445c803326a21e1c1b38271005100ce0f78c1c80571d641d081f502c61d5c273903a805300a43318873085100260b9879880030e84267802b00123ccc019805120821dc408384c7000100ce388918905f207d44c68163026a202c528904080130e84019800880a30e84019c1f502c50026267839d03e6002404480a48013133c028838103e604ac004839d0066063c533813901d603fa019c4cf03ea0e840158711006501461d0802b0e22133c02e80a503ea02b4019ca2f079a00cc028832d032e1d8c85d40ad83e60e740c78459073a01740f9818f070207d405284cf00120e8405680ff0ffa1ea40b783bf0daa02ec53585b3209902ee1c982a0815b51343fe40a58056133c1d081f526ca08cc1fe8a6b2282040a02ec4cf073a01740f98089a61228bc9b283fc80bb02f405d83a100561c440448051a0ba41b43b182f88057014401a84cb073a0e842d581f503fe1fcc174936508261e0401583f712160174820862510220cb202ec1f500ba0226312832d066a083202ec1f520ba40d43b181850a3e0f841e18cb71af60aec18d8f8719e60494103402b80a24d9417483a103fe07cc01a84cf073a041c517930927ee0a8c263802b209a4174301904080a300d426584cf07420ff453581f503fe0d7c826914116b500fe8f6918923ae47fc3a690168067000c1ce8f571e661d8c1d0851f03ea0f840f985ab0292542477b843703fe0172015c003099a00040158f5f1e663d5c00187630336069c7838f3f1f363c9c347805902210006015804d004e000c00481a3032e01441ce800100f609640f980892176429c84b803307f60ff4214826521a20d2c01f908d06e220e49be9399027604ac167863e811300240c793090112458c8a082650512450a044c25927ae064a000c051032e068c41888df0006029400090bb0112425a052d1a122c602263b1837e8003000c0f9882d256601349ee83d3000101460d28197034601340138003235643148be81f31f36454c347826500f620b445f92b3222e0dcc1c793f880573d3401581a5239d00ae26680038112000c9479493007a0f5a001c003071200ac183830923ba0e8c044935d20ba154c00480ad0bf6065c85d866b07ae137c97e8aa10321000e0528003011200ac8e2831f06264d7482b866b001202b48b691c51f7a045c3b1817f0eda1a4436281190526014208cc2df069e06d2052c02b0006022417b935d0746029482b81f3034646540cb90b301c3063c9ee8192814b022417b83a30aa615949ae83890056002418391ed22ea07cc056812b1f8a029400293910911029682e8271032e4f0c85d81a310e2299c0c791a1117e0e3c1d49117229900ae0528f33000602247a68f5706020c4c9ae8ef7001202b476b81f303ea00ac070926525fa4a3c78b82df0aca0e8c15d8f6d26120fe4275866506c23c1c02b800681c3002400180891e9a3d5c1808313015a0e049c840ad807a0ed497e40a59eae) (ReplayFast.packedGroup 6 0x159c0398007060e0c3474f813305460a740cb802b03e63fda099c06724ca010c14d877081f3422c0cb903681df03440338007011a0e242a986b30eca0b940688067000e02341c485530cd61acc36d80450bf61b4437880e9003a151c93287650ace15943878e6701fe06541fb82988017000c3f4830700160af4161400b8306002a074c729090e4f4204fc00901a20bac0748729011a002404a809f01a21fe407f87ff0ca61ecc20784190b4e23e44f040e98012019a05bc59905e102be7ad8f530aea3d1a044c51f07c2542ca6c81490a21016e401840480af10dc6c14055812a019c047402195060faa00dc4d9068e09641ed8007003606e40de81b7037604cc36d9391007a0084250805503ed006e12c83db000e006c26c8089268202bc2eb805720ee11ac7f7896f028204ec1818f151e4a03ba02bc3db04b2001c05785d701121e8400d84d9068e4e4401e812500b6528c7f7894900ae09ac1fe848b135e163c07c80e927a641f2057c08907b60964057846f06320fea057d3410f420964003801b015e41dc2359134815f006c1a382592722016c266913481130f6c12c8007094213641a3808907b6122c26081028113130404440a38376028c05b81b080370964057801b117a01b49919110816302c41ed401b84b202bc3518347003619ac99b81f88037096400d80af00da4e3c0ff401b803602ba0ffc1ff04fa002c13a82771e6107fe0ff8f0d001609fc87f40af8f4202bc9a041ff83fe3cf41398f2a83ff09c49aa41fba6721d8c3af8f5483d707ac00481ff03f60bdc04686db0342199c02287f90407270c2c786d1070217ea0ffc1eb03f60024394866b0ffe03fc3fc876d081e106432988f90e1d07f675f92fc83f739bc0f541ef85c21d8c3af90b883d7075c40885291add0786337877506321eca0edc411082e11020e6c52101523fb475941a7829a0b243fc41798c1e0ca20bbce330df610543b6810d0ee1059e0fa811c82a752ac24541118a7a14e42eb41038a7e1352043c3a3010d03be7b892d91fdd03462eb806680a31a4401a935b01a20ba424e80ef006a4d6c26580d10d22054c02881f881df132c0648455251d034601a935b0d22051421f84ad00010156077850e805f132c0bb87f2803b37841d093c48013059c0048e1307ed002649e87290ffe103c07f87f902ce29ac00e84f708961dbc35881a701a204740c7871102f200bc847800922cd00760b3808d089607d473786b10d7a1d941fe8a6b0ff21ffc0ed840f01a2015437f892b04a2007408140558896059c0fa8e6f0d6e1af41fe86b1011a1d943fc87ff081e03440b184f700aa17c41c08e9d081e0dd40c781b505a604a41e440559cde1af4046876503b6059c53583fd0d6e0dd422581f502c6041c27b873d019207e40c784d3098e0b6caa3838300aa1a1c08840d1899603420b3c4f702cd06d61ba89e112224bac3d987f883570bc42424167a60a07841ce8e130f463844223844b02ce0fb40b8c3df1a662fac7558d3482cf07841ce8e13031e4c140bd8e11081e105c394808d27be07340838e6f0356497c358883f02ce134c1fd839704620ad40b881b521410736394925f0e524f7c0fd8e1307f607841ce811d260a3844223840f082e112c0fb81cd025a160a0e6ce0f027e0734a2b81eb130906ae7088447081e105c709872903c20e740468e6f24be1ac40b383fb072e0e1c09f81aa83c3023422593df07b610fc0fc85f106da13dc3948e11260a384c4ce81f71d3a4dd420b840f088e05ec44f8833020e063c329812724be1c3c15983fb056a0e1c079813f036a05c40d541b5a10e42a477e908f10260bb20d5c1ab28ae34d44038d52835706ac5f5417182ea05c41f58807183d06b67c287c91f11069e94080c883371124894419994ba2aca0a0c25f02810646a49818786ca061c18683031eb1061e7a782d5239105ee7098de882cf4c14394816682ef103c3fe406b80d61f5c3e6836482a70e5c25641518a721dd425441418f363c3a09dc30704bd022640b848a805700ac04441199fd61e8208bc4d915464d02084ca171aa205c460e40fda6b60ba207dc1f30239029626f80ce8117433418190be8113022c77f402b805642c416a90ae80bb01743ae87570149017602e808881d73ce45148f5281cb0d047ae87d71e7502ee19886c080d701ac05d918f05aa464a05dc30d060e467a045cf0506063c02039c07301164154183905a811701cc04582d520a5015e02b887b0129015e00380bb00ae064407d40578176015c2cb80070a6a1ff40fb83fb082e103c1f28385270902ee003803d0906192495d835509f2039404a85971511015e00380bb01d603f402b835481fb07cc98580fb88ea11fa075c007017603ac2cb819281d7126423f805708e902ee2ca94af12aa28b4322924d090600445334095800e175a03cc7c91ea900ae183830d2171001e0158007036e5042003c02b000e077c0fb402b800e159c2a9856507420e24932802b07fa0d4c83e841508760fec3fe80ff27ae17ec0fb85090719013e04a8ad4805700ac1d08007011e10d4535804f02d2467c1e58f38809f0e84003843500560e8c2b385530aca0e2402787290ecd013e0478a6b24ca04749e28671009e01e413580bb00ee0424373938900d502ee1238095900e2b7203cd3df06ea093a035cf391e6e)))) (q (q (ReplayFast.packedGroup 6 0x4ce03e81271415046e737807d81f601f412c8007027501f608c807d05920a949e8407d823601f409d81f3026504f62d5873f0806015ca84413b80be03ea02bc42b00ad04ce08c80fb08aa137401f411b82320154363811b10f60c3a08dc0fb000e07d42d5806f18d62d8c00585ed18ae00d410b95088233133c07d410d8012042e28f83e1011209242b140fb80ce131425d40e1848205d41b940df87be0fb469c40c18aca056205bc1110699024e60d81dc806f00dc6ec408b8106019c0bb92ad12460e243c5855526ae272402886e91599020e04186bd0116078c1f393650ce61dbc10086db008a12242388501146a0ac41828a09259a02da045c11b01e1002e1e6800b10f6022c049845513220fb41ef8d39100602d426581db087a03241c2405b80b605fa049c3df07da022c005887b0fae34e44c8899f100634ec2658155038611745f58cc701ba03240d3832300ee402c74a8f548117002c43d83cd001211544c894990e6e002a035c2a7014e072a005c3ed00d626440058155088e4ab40e187c102e1002e00583ed07be34ec4018d3880d74914035809308b2002c3e680e103ce118c23b842503ee0fb41f4851d1a122dfc6418cc101da0d64683835d1a0901ae049800b08b20554068834b01fe064c3d787a90fb21f343e083cd07de0fb42f6806b0116030440180b503ed030606087a90f5e022c22c81551b0635ec2b18b9d19b6184406f841501f503063d487310736091417a822501820a7a07dc38908a6517433d88670a62216c36a85ad0621037e3d780de81170d2c0db843b02b6370414085e3146e262c31f406b81a2022c40183f31af6158c29986090c56161c03588ed173a238c21d9229027e19da045cd7d1aee2a34045409383261ea400587d90f9a1f5c1e6810b03860d2c0f883ef07da17b404980fb037203944018b9f1aee1fec07688e9084a3284431867714da0714216848b04a903966c18b9d1d2635d2049c389021a07cc0bf80930372064c3d787a9028a01dc0728565086a4ee40ae829b041104360e181b90326200c0c0810d089601dc19180e50aca479a072c1930f5e47d407280370ad504361c480930299042e1f4800b01c207cc08e8463084a116423b81e7037203fc3e687d7030a20446418b7f1602029c21f80ed1a0e0e84191810d0c3a3f0a076c9ab0ff5038600583ed07d214744018d0e81bf1cbc0e9400b8fb21f04709800900164f7c1f683df09ee34d46638a8317d6053ca2e4093874207e2045ceab180901ae0f687fa807f175c2b2855300d600fc04980450116478c3e491ec81170e242fd867105e21b444d9808a8127175c1c485650aa604740fb81b7123a17ec0688173012619c417893608127000c20690ba807f01ac2eb8565007e04740fb8169036e247423d829b01a2000c0b9840d21960c0c859403f80d6175c1c48553008a17ec01f80030ce21bc4368808b89a21c1a01fc06b008a07d4083809504b2175c2b385650aa600dc093812903d200fc02e83e10f92404c7e7906922fe47440498147030a037c076915480d7175c1c485670aca154c04a86db05d2034403587c90ea2061c01b808b06063a642fd80e100fa04a48b7810b1f7d038608e840d02e642d2045c5d70aca1b6c174806b0f92061c01b93ef0ea203442b38095068640448e480e1023a10340b9808a81c3041c0fa812922f20f847e3814704ce0614076915080d7175c2b286db05d2034407091e70fc6046402e80b500d636cca59806f02e64bcc2ab411981a20474202817300ee42e42068f5481c3175c2b286db05d203442b38553012a1d5c035803702320382035c5d70aca1b6c17481870fc636cc0b9806b0f6a00ac9ee805282331d5c0fa83e10db60ba40688389006e01f40938129041e17ec08c9183207e3eac3f181c1016a26ec6d941198eae1b6c174810b1fa23e143f18147016a0614289873b05c60e9c67d410b8db60ba427482bf03ae11e40be84db1542063c09e840a81db0a2c14340e1823205a2068c4670961031e06381d702fe263c05481e70e7d031e063809b00f220440cc40c780c201e6408880312e60952030c8110425008e0eb8179030900460f980e08017002c03c8487002207c49ef8e95058d004603c88b2801701e4243806100160d1c9a084d90eca140ca5186e70811002e0308079251e4bf400680110362154c005401181da0182005c061251e0e2403c811d0bf6135c030928f071219aca3180950d6615942d592fd004600442a29265018e1a9426f89c90ee6002c08a810b0a12299c3b680d100ee0ad449181eb068a039c0028f011de237346e888cd06c21e242bf857b0fca22c2005c061012a4a3c33594630d66499497e8079001604cc47a88b282671d941c480d185ca481a005c00b05be0622030c48701e202542eb85530aca0e240688303060e375424585fb09be499414e82a30ede27b403092d10e5a003413483b121b9034624380f10bae159c0398553012a03447aa8e9f091649940cb82a3053a00ac9b7806081a3121c07885d70aca1f240c3407981d203bc09d807901a20c0c6e78133000903466ea81331e2901e609d848701de03a4068806704a6061c003821105460a7403c830302820ec43da8f688283019c3b787710abe00740954079890e03bc07480d104a6061c03c813b890e03bc07480d100ce) (q (ReplayFast.packedGroup 6 0x4601580150022007c780800b00823ce400183a1073a16ac0f981f500860fc400e8ef1007200bc02294a8803b3ce40f981f500860fc47968003003a011c0a48b9910220432023c00318ce35c419d810c803b3ce41f881730b0202ac7ad814907622d1c5a694a9100e00745ab40439e5a058c77888450c4a05cc23080ab029654245a540419e02000c1d0839d0b5607cc0fa8009021620440104011800600540088119004b002c79c401180060e740084019875a034c3358259295244b4021881b010a24ac00c85f7027201241b4857702550066254801b0909005600c801500de00ac02380f1092619ac0f98041004a0ecc2d0804da6120132012c38f00de041c84890b7043e206c00294c104e219fc01290c10762422a020c06f008e03c4335804b043e0104026c3b703f1012e0f98003031e4c2c22a803b1359011e00184cd008d00960268003020e0092024c3511be5011e00c83cd002a009c0f9800307420e742d581f5011207bc02e818f007b19c419340278012000a00cc01500de006412c8263004e436c03481f303ea108401e8e8522ba180413f80430512467a01ec27b034640ea013d09104f6428200cc00b002a009c00c80298896000a00cd0a103ea07cc001802900324674266859f01060222013c00300124574037802b0006009c1d0846d08e603c450980bb0dca468c8d0913d0d9a1d0c9e04027802a4284001802700324674266859e8033069482381f5003100a6001839d03ea467400c81a5208d009e001851518d60e742e2919c802b01bc001816b002a067407995471d0a45741ce83a103ea009c2668041233e167ca55827f0a2a27b40d58770804f05ac037801501e6009c00184cd09120a8a013c00302d601bc00a80f30742551c0ce81f51d0a11c40a94015802a05ac03780030f9e28cc1d081f502c60dec8bc87c9099a45ca012c3c5222d00560128271000a010c001802707420094138800504ca09fc12c816b032e07d41fd803900de14ac03f905b159208b47fc8065002a0eac1a84027804a09c4002816b00de011a012c16b00de00a4a608025004e00f4023c0f11036087a01ec003074207d401c8f811bc213340008379068500e61bb81628053000c015804d020e01ec41692b3009201bc0cf803d00524784078914907620a341fd4029800600ac026810700f620b401e819725660124417926100de0e84014812b03ea011c01c8162808f40dc0239060809316043458372808f01949be825707620a3425a8636807b4acc45f868f01c100a60cb802b009a000c083807b105a22fc01e81251fb62f1481b8029000a0a141fd8045a6fa064a014c003074200ac02681070052378482e403d80060e84026810700f620bc93085d30073000c1ab837b06ee001433082190cca13348f3402b8006041c8b5801f1e8e00ac0929007008e00f48298039215e06740cf918f23820e842e9835706f60ddc8e48005298209c40718428807300f4829801f1e8e00ac0929007008e07d48b58e8f0006041c48c9353074211b407891c10352463c069803906ee4514a5e8005298252a402580350052471c0d091c4807b00ac092900703e6007c7a3916b0006041c0d281a3032e009c8e0918f215e0e749ee818f075e472c8a2868d04ca230c96783d08057007c095802b0016463c00183a11e8e3eec01281f522d6041c26691c304fe00f4024819700f6414c417816324c20d5c1bb8661000900f68b5802b000613348e1875f00160e841ce85ab03ea07cc74790af0112299c98489ed0ee204e40d5402f82c6073c1bd83f1094e00242f6402b83ea07cc00f8f47238206a40cf81a5231e42bc8298063249e0ecc210401d86f2057a00ac01f0255000e0228e6f002a49940228067003a001c04a80032a4625640ff401d802a49940338045003a0e8c03e829d122607cc01f401d80ce005402285d708fa0d5423f95230c8a04ac006822710f6157c9d492528007019c00a80c1000e437c11a952300060ba436e4015802a011403381f303ea007c017803f07463fbc00e86f100ba0f5c01e93bf1292064420f841505820ba41c582f8803b019c1d18fef008a007c0058111073e040c2c7802b25a6014c039819703f604f41968035095a1ef400e8ed51e623c5415d8cb5029213aa017c067008a1dbc4f68771016e1bc200ac067005e154c378856500e20d1c02284e1003e0ba409580c5277e015420d80150ff900be038804500ce175c7f785930b1a1bc402f801b005e0a7403680818146122a017c02f0bd901c6022806700e2175c2c686f10ee101c605e8045834e01c43358067074603bc2b2855307124d7404086db0eca0074378804503e60bfc97e85fb2612137c04580e9141a1c3a074c0ff0991022e00f800b0705020604681a680e3528c94783d700ce069c2eb876500e101fe07c8f2080e311543b68667251e1bac4e14055824a019c3fc801f025607d49268513297a01fa00fc1190236007c265866900e20154362864f0d220d6a038c07d023202040d9811b051e0a5c00f803500fa03ec22a808b02ee03f408d807d023203ec005809500e203a40938259052e0a3c8cb90012276456c09486891fba3eca00fc11b00fa046409d86670eca04cc3ff87f9081e1064a0282950282007c0da4141823604ec33380fb00fa1d943fc86db008a080a09dc08d00f9) (ReplayFast.packedGroup 6 0x6dc2b7802f001e00349ef8105058d00be982817b090100b60a49458805700041098199013500a600088b28047000406a80291022008c0168d6700c20e84015402d804600a42a288110e1a1b6c1be8061172a0fe4527802f029201ac6694023800200a436d80d5131e1484016802309d60cdc7d3402f8002035422e845b275205543f5935b02c618940d6402d8052204401683a1172e325c1ac924519a900b6000898f01aa00aa014c00101aa075c4c78029005701dc000816913663b42014c1d7131e002c38686db073a0e840148bb309d600ac5ce86a1248a0f1a015c1d70c0e2ed4386864d10ba2394125818502be062c0f086cf0ff100a61d0898f005232d4219895310be222c421924519dd00a6000860f073a16ac0a481c510ba239401385330239009ea9f854b06160612011c1c510be2364277401f9f921f247e6401b801a163c1ce847529464d3c02987b5032100668d387bd233d001e9ef84f70002006c003834709b21bfc9c8848f0ee21c9405840078e52002400d80070ede1b1437c876c800f1c94003801f0edd001e00087250c8a006475686b1092e3afc242800701e1007e000869503fa144a00dc01f00361c94327876f0eda1ac448886f7022d006e00f80230036009c5e588071781009e000801f2706001c011801b004e047c014801b09b20d1c00f8019072200ac28181150eee082a015c001241d00a6011801b003e009c26c88070002047c1a38ad1188630dc06e83ed047e18f408e871307b21db2013c001009d008e0009383003e39bc04689e10cce033c99b937e803f0004096843f0e5200040fb876f003b00442f4401980020024047401580024e0a008c0010dcd001600081f68007000429b83a300ee0d0413c8087095e3d72000c0030012000c0028011100602d426580c9000100464088005800a07d40018b9d07c20e7421f8134800b006400e8015002200146b4924519ae0d6405640158052002c00c801503e605cc011801f09da4914369401f8046001400a8173003a0044014801f003207d40f981071872219c42d8fa11ace183c4a994c9038e072464b8d07027e028401a82910e2e0604115821d19aa0c64629824f031e17841928238804700740088019086e000405a401d802200a40058019002a07cc6ba81490ac635ec31584ed0b620ffc91e4011803e000c1ce84950022059200cc8110031000600281f30006132c01a843f07420b34000818f003a12b40c586cf062d007600f800503ea058c1fb89912a8e167c02885588003000c21f845902aa00f40004019802a1134215800503e6075c307800b003a00640c28147139e5324557885d113a00a46d3802b0a4a17143c38957099600d4234810900460d9c2988cb701fe118c13885fb063614242098283040e33ca00ec42b002a000c22a80c9099621ec20182dd09f500660fa81f3005200ac21f843d0b56118c00c4015804e00540f980d0802b007400a81f30052000c01684ab006500b600184ab013d007600a81f3000600246014015800a07cc4088bfb0e7a005406b8035179a0d649228bd8802b07d40f98b4d004e20445aa400583e6007400a800500522ff2002c01d005e07cc00a8bff005a041c002831d03010056013802f003a041c00281810bce009c01c802f005a0074083800503020054401851e8073000c012c3a107b50016001803b0009005631581730b760524305885707fe03b4a6c87bb0be500162c480150dde1c0400e81f3004a2a840c780210006002c0f784c7000a1d2c3b1908f21320fdc348818a805b007400a81f503e62d3401687010dde0d745cb802f173224e45508b88805f00ec001402d800600240fa801d020e06044018b9c803b009c00e881103ea000c01d83e0803b204400e8025802a1bec1ae870103ea07cc001843f0b560e741938018803b0d1c00180c9102200241ed83a10055005600a83db00060e741d08001095a00740128811005710ac0f980330a3e3e8442c921329660f8a012c01d07b6000c00084ad07420e7400a8107030210dc0128d75073235ea012c3db00060004256810707b90076001801507b60004256839d03ea041c1f083dd002a0f6c0fa8003000212b409a40158ee2000c26180150f41006606f8109011100561a3812527210046078866b03e6013425980f10cd607cc00a84a5002200641db87b12615006600a84a50022167403180f10cd6000c4e381f32a2217ec04e8af9003226b498587ab014900663358003138e054497280ce8023018c078866b0006271c0f9930925e226b40a880cf09be004200ac7a1000611b40b7806301010046984818d076e04c2002c011003e00540028ed1024a1292002c011003e00bc00a801d004a001440d821f003e00bc008801900950096016801f014204ac00880151e5a00bc0fa81f30056084415d803905ce010401282590422000c79082990d1e01640a1836f071e23141fb926106ae0852020c2e7002a007c008802b0006170c79094a90d1e050c1c783fb003900e600f812b0022005401580030082010c2e18f21295200e2021c011003e00bc0fa81f3002a00ac001825900723c84012c36300ca4474079802501d5010600f871680731a3c02c816c805f000c008811901e100961df8420803b007c01240198056005400880d31e4201643478003071e0ecc00c80af012d))) (q (ReplayFast.packedGroup 6 0x5422008c527000f0004408800f004a008c6028007073a00ba003c00f004630140008027005a001c1368031019601ac008402d801e008c04680271aee30140df87fb11d2218c0e280cb04a9009e2258024800f003c3c08023180a14d43d1800b011a16ec22f81b9000e35dc4c68439043a088c07b82a91a7633740ba844f005900960078023180a0004056827900ee117c05780371ea9008e4018000800f008c00380011006327c03f8045004e00940568279068201dc05b8847119e039a013c0070002200c64f807f037e01c403680c103d5008e00780071942000401380230016200c068805303d628e41ac816b0fb63372013c0070002200c64f4023837e004e0658004800f2044000c03f0002004c013802300a60fb42928fd5000e05ac42d88b9100e013404a80830782014403382cb0079009e0098001007e06fc032803902921e0c00580d500f602341ce80dc8047004c000803f037e0fb401180510e22058c051809d100e01ec03185c51556419c1ce808c8047004c000803f0046014c003c5c50292022440380068047003c1f6800100ae00fc029860b0a4a3f542e2950902d6217442d806f11ca22e4403805d071a036401180670abe10bc0cd808d013200cc061402390f6008a009c00100ae00fc428885b1f42014a000c00f00260004006805480270004265803f07da013c02880850c1614947ea85c515561e1c194816b10ba023403b885311ca0e740138012810b003c00680aa809f003c000803f0a4e057c25680410f021e3430780851276217442988e5004e070c055402787da14942e281490a961fec0b5807b0a6202341ce849b0b450006265803f037e002c0008065018a013c30585c502920714219950910ba01dc47280270a66032404640018016132c01f81bf248a025c0458163013a40e400283f7019600040388f7c811706fc043c1c3000901ee1a080e8807f112c1c481f9037e01ec01f800480f706fc0028037015100fe0dc9410807700ec0b340158162026c4a3400f81c6076403d8015001e06dc00581d90b560e8c0b380770126036c2a980df007e022c24580a880f7003c03d81b703b2006c08980a880f7076400a4053818e204415c401b80360f6a007c36d0192059c31581f90b56112c0058087027e19540079457088e014c401847701d634ea029c36d0192059c043813f0caa112c03d8052810f112c077805329de378499a407b8886019449c8463010d014e1b680c902ce05cc0fc85ab0896491406385331272021c0c987a3254219ec03d844d00a503be1b680c902ce05cc0fc85ab0896204440180ef01e235dc07589391a7503c61b681f9036e110c99a84a701c200740f740ef86da07e42d580c902ce112c0ec818f05f603ae4018811248a35dc0c98cdd0a661e8c03d92a081d301dc0d740e5837e0012060c073222502a603b8341016a3d4c0608f590f6a1f247ad80a91ea900f640888070079038e0ec8004817313641a3848b0172192a070c4cb09b21ddc2a6894e8197032c1ed40cd819a02fc9a040df819a02fc28940dd892a059416b81e50029035e7e587511f9100be249802f05ad034e045825b0f41008e09b808c802300e46bb8d6f0292034a004c00900460042013c009004d000e00880090005031e00484028003002400080c681ab002407240578012015a069c1cd0021034600480d0807f002401f40cf8012069a01bc001006d033600482a480c3018400840c5801212dc00840bf80120b2205ec3bb002102ee00089f6816f048400840b58012107400840b180121cfa057c00903a100c60188010815b0c8c008407780ee0042054c0090299029e4e98010814b263c00840a380120be204fc84300210276004832c8137002409a4099800200241554097801223f4008409581ea0042047c009132a0042046c0010239022e000812281134494008408780122902042ce2f0021020e962801081032134008407f814e004203ec333002101ee06e801080eb02a400840738a420042038c00101a901b6004870c80d701d4008406980121bca033c0091ab101960048d7480c700246d6405f80122eca02ec0091849016e0048bf480b300245f040558012300a029c00919b501460048184809f002464e404d801232fa025c00917a901260048b9c808f00245aa4045866e0042021c33f0021010600481d6807b002467d40398012360a008c001008600f40ab8b1b08964ab49228af306820ef400884e30012000401e815716364ab45808039013605fc0208ab30c1e2a4c1ac8ac1001a2b92020c001007a055c58d92ad16024a2c23b8ac108b2438c5874011808207c4432801080870024000805a8023000429b8389002207dc2fd8443266a1b442d340418002090a01ec0010012274201cc0090002274401c401b8002175c26c834709160754a01853d0202143474a801b25d100e600480010072033402d40398012000401c84e3161e00f4560893921c62c6c58092ad00b500f6004800108be2c3c01c84e302ea0f7c2dd87a500b605549458b01017e2aca01cc00900020f6c1d18b1b02ae016a017c1e5005d00d62658098806719ac110402f873a54e2014c4cb09e900362658972800f001c63b4009800213dc0048029001a3844207826f08ad003e2288a4c801b11540f8800d000209ba006c00d05fe39ba006c00103e2) (q (ReplayFast.packedGroup 4 0x2c00480ab02961e1c008c00f08860004408847708c6116c0348447011e04ba005c00f088600240038bfb00aa2f8c03983e9123a118ca0a809107ee13c421f801d003100260f880070002058c006853500e20024408805f013a01440208787014a043c7c4400980e2058c00080490c4a029c5ca4007800e06dc99a891d03e2038400d4007801e001c00080cb1699001e009800f07da149c2218477266a4a2c231845b088e1b6c408804b00b2016c04086a11176028442994ef027e01ec4bb803a800306fc00281bf000e002c0118025002602342dd8001001a036429a8071002e00a4212800905d21e0407680110742035a008c00d002e06fc03880110c8500260df80710a6a03640b08009003d00960118007037e11a4059843f0742001400680d90a6a1a6401283270d9e02e49ad402585d21dd401a4023800202b413c80770056000400380d3099606fc05d80cf001e09e405688111f86009405e400b800e132c00081bf0016008c056827901ca00b405d8027004a3f0a016c001004601dc13c80ad0057033c7aa40278046039405f80d8804b01e403040238956001a00bc1bf00ea01fc00b802a8017001c255800a8023010c0228c96801700040018011019a01dc1a0800104f202b48b9800f000220440058007008a2f3464b9285084a) (ReplayFast.packedGroup 3 0x607c4002844b0006117c0008077015e00dc003804904f202b47aa4007800a000c01b807700020054006800709d601f4796400783be02d2001c0050896003c003800900022d3400292ad17c60fa402a82790006110c23180cf07ee00840c790a48013003c06840079022003c1f680050002011c06892ad266a2474221847708c6116c02886db0f02111c034808f00b2109c0088465069204fc45b88b929de228444480a112f6027c0b389cd00950016007800501a2001400081f1002900160038583010e0024002800b002620440284013801e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41526 : (runProg 6 (evenMask 217) (s41526,get4 s41526 0) p41526).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [12] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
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
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h60 h64 h76 h80 h88 h96 h98 h103 h104 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s41526 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 (R (R Z3263 u111 111) u125 125) 127),Z7119,(R u1 Z3 1)⟩,⟨Z830,Z4374,Z7835,Z830⟩,⟨(R u29 Z1469 29),(R Z5263 u96 96),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2331 45),Z6118,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z179,Z3505,Z7316,Z179⟩,⟨Z1009,Z4607,Z1009,Z1009⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5427,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u49 Z2578 49),(R Z6486 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3760,Z7517,(R u103 Z345 103)⟩,⟨Z1186,(R Z4827 u96 96),Z1186,Z1186⟩,⟨(R u98 Z1969 98),Z5594,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2777,(R Z6771 u104 104),Z2777,Z2777⟩⟩,⟨⟨Z554,(R Z4147 u96 96),(R Z7674 u88 88),Z554⟩,⟨Z1353,Z5117,Z1353,Z1353⟩,⟨Z2209,(R Z5745 u96 96),Z2209,Z2209⟩,⟨Z2946,(R Z6909 u104 104),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3325,(R Z7180 u104 104),(R (R u65 Z34 65) u97 97)⟩,⟨Z922,Z4434,Z922,Z922⟩,⟨(R u93 Z1496 93),Z5303,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2363 109),Z6206,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z247,Z3572,(R Z7345 u104 104),Z247⟩,⟨(R Z1040 u88 88),Z4694,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u103 Z1809 103),Z5464,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2616 113),(R Z6610 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3858,Z7550,(R Z379 u16 16)⟩,⟨Z1206,(R Z4855 u96 96),Z1206,Z1206⟩,⟨Z2046,Z5634,Z2046,Z2046⟩,⟨Z2817,(R Z6810 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R u12 Z575 12),Z4194,(R Z7707 u104 104),(R u12 Z575 12)⟩,⟨Z1381,Z5150,Z1381,Z1381⟩,⟨(R Z2236 u111 111),Z5809,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z2998 u124 124),Z6957,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3388,(R Z7233 u88 88),(R u98 (R u65 Z70 65) 98)⟩,⟨Z960,Z4498,Z960,Z960⟩,⟨(R u93 Z1535 93),Z5336,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2501 49),Z6282,(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨Z287,Z3620,(R Z7375 u104 104),Z287⟩,⟨Z1112,(R Z4773 u96 96),Z1112,Z1112⟩,⟨(R u98 Z1846 98),(R Z5510 u96 96),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R Z2676 u124 124),Z6694,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u12 Z460 12),Z3986,Z7582,(R u12 Z460 12)⟩,⟨Z1224,Z4894,Z1224,Z1224⟩,⟨(R u109 Z2128 109),Z5667,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2843,Z6835,Z2843,Z2843⟩⟩,⟨⟨Z688,Z4234,(R Z7769 u104 104),Z688⟩,⟨Z1407,(R Z5197 u96 96),Z1407,Z1407⟩,⟨(R u60 Z2256 60),Z5966,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u64 (R u60 Z3059 60) 64),(R Z7009 u104 104),(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3456,(R Z7270 u104 104),(R u65 Z118 65)⟩,⟨Z993,(R Z4547 u96 96),Z993,Z993⟩,⟨(R u64 Z1621 64),Z5378,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u49 Z2526 49),Z6406,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z321,Z3707,Z7496,Z321⟩,⟨(R Z1145 u88 88),Z4800,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5544,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2750,Z6737,Z2750,Z2750⟩⟩,⟨⟨(R Z507 u76 76),Z4034,(R Z7637 u88 88),(R Z507 u76 76)⟩,⟨Z1327,Z5081,Z1327,Z1327⟩,⟨Z2174,(R Z5712 u96 96),Z2174,Z2174⟩,⟨Z2859,Z6865,Z2859,Z2859⟩⟩,⟨⟨(R Z748 u16 16),Z4319,(R Z7801 u104 104),(R Z748 u16 16)⟩,⟨Z1424,Z5231,Z1424,Z1424⟩,⟨(R u45 Z2299 45),Z6034,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3158,Z7057,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u64 Z3278 64),(R Z7145 u104 104),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4383,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1476 29),Z5273,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2335 45),Z6142,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z190,Z3528,Z7323,Z190⟩,⟨Z1019,Z4651,Z1019,Z1019⟩,⟨Z1774,Z5436,Z1774,Z1774⟩,⟨(R u49 Z2588 49),Z6514,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z354,Z3794,Z7534,Z354⟩,⟨Z1192,Z4832,Z1192,Z1192⟩,⟨(R u103 Z2019 103),(R Z5602 u96 96),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2782,Z6793,Z2782,Z2782⟩⟩,⟨⟨Z558,Z4155,(R Z7679 u88 88),Z558⟩,⟨Z1357,(R Z5127 u96 96),Z1357,Z1357⟩,⟨Z2213,Z5770,Z2213,Z2213⟩,⟨Z2971,Z6914,Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3339,(R Z7203 u88 88),(R u1 Z38 1)⟩,⟨Z926,Z4451,Z926,Z926⟩,⟨(R u29 Z1502 29),Z5314,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2386 45),Z6218,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z262,Z3579,Z7349,Z262⟩,⟨(R u93 Z1070 93),Z4714,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1824,Z5471,Z1824,Z1824⟩,⟨(R u60 Z2646 60),Z6630,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u80 Z390 80),Z3866,Z7555,(R u80 Z390 80)⟩,⟨Z1210,Z4862,Z1210,Z1210⟩,⟨(R Z2053 u39 39),Z5643,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u127 (R u103 Z2821 103) 127),Z6815,(R u127 (R u103 Z2821 103) 127),(R u127 (R u103 Z2821 103) 127)⟩⟩,⟨⟨(R u12 Z585 12),Z4202,Z7712,(R u12 Z585 12)⟩,⟨Z1388,Z5155,Z1388,Z1388⟩,⟨(R Z2241 u111 111),Z5843,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3038 127),(R Z6975 u88 88),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3395,Z7241,(R u1 Z90 1)⟩,⟨Z972,(R Z4515 u96 96),Z972,Z972⟩,⟨(R u29 Z1554 29),Z5350,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2508 113),Z6358,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z291,Z3649,Z7381,Z291⟩,⟨Z1118,Z4778,Z1118,Z1118⟩,⟨Z1853,Z5522,Z1853,Z1853⟩,⟨(R Z2680 u124 124),Z6715,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u12 Z472 12),Z3995,(R Z7605 u104 104),(R u12 Z472 12)⟩,⟨(R u29 Z1255 29),Z5058,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2158 u34 34),Z5676,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2847,Z6849,Z2847,Z2847⟩⟩,⟨⟨(R Z695 u16 16),Z4246,(R Z7773 u104 104),(R Z695 u16 16)⟩,⟨Z1411,Z5204,Z1411,Z1411⟩,⟨(R u60 (R u12 Z2262 12) 60),Z5986,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R u64 (R u60 Z3063 60) 64),Z7016,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3463,Z7278,(R u65 Z128 65)⟩,⟨Z997,Z4567,Z997,Z997⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5398,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2550 113),Z6426,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3715,(R Z7503 u88 88),(R u103 Z330 103)⟩,⟨Z1149,Z4804,Z1149,Z1149⟩,⟨Z1940,Z5549,Z1940,Z1940⟩,⟨Z2762,Z6748,Z2762,Z2762⟩⟩,⟨⟨(R Z511 u76 76),Z4122,(R Z7641 u88 88),(R Z511 u76 76)⟩,⟨Z1335,Z5090,Z1335,Z1335⟩,⟨Z2178,(R Z5719 u96 96),Z2178,Z2178⟩,⟨(R (R Z2888 u88 88) u128 128),Z6872,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u80 Z758 80),Z4330,(R Z7806 u104 104),(R u80 Z758 80)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5245,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u45 Z2304 45),Z6050,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3201,Z7084,Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 (R u60 Z3282 60) 64),(R Z7149 u104 104),(R u65 Z21 65)⟩,⟨Z883,Z4399,Z883,Z883⟩,⟨(R u93 Z1485 93),Z5281,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2339 45),Z6162,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z194,Z3540,(R (R Z7335 u88 88) u104 104),Z194⟩,⟨Z1029,Z4659,Z1029,Z1029⟩,⟨Z1789,Z5450,Z1789,Z1789⟩,⟨(R u113 Z2602 113),Z6574,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z360,Z3813,(R Z7540 u104 104),Z360⟩,⟨(R Z1196 u88 88),Z4839,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),Z5608,(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,⟨Z2786,(R Z6798 u104 104),Z2786,Z2786⟩⟩,⟨⟨(R Z562 u76 76),Z4167,Z7698,(R Z562 u76 76)⟩,⟨Z1362,Z5134,Z1362,Z1362⟩,⟨Z2219,Z5777,Z2219,Z2219⟩,⟨Z2989,Z6929,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3353,Z7208,(R u65 Z62 65)⟩,⟨Z932,(R Z4471 u96 96),Z932,Z932⟩,⟨(R u29 Z1506 29),Z5321,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2457 u16 16),Z6251,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z270,Z3594,Z7364,Z270⟩,⟨(R u93 Z1083 93),Z4755,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1828,Z5477,Z1828,Z1828⟩,⟨Z2660,Z6654,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z434 65),Z3875,(R (R Z7570 u88 88) u104 104),(R u65 Z434 65)⟩,⟨Z1214,Z4870,Z1214,Z1214⟩,⟨Z2083,(R Z5654 u96 96),Z2083,Z2083⟩,⟨(R u127 Z2828 127),(R Z6823 u88 88),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z618,(R Z4211 u96 96),Z7718,Z618⟩,⟨Z1395,Z5173,Z1395,Z1395⟩,⟨(R u12 Z2246 12),Z5855,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u127 Z3044 127),(R Z6980 u88 88),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3433,Z7245,(R u1 Z100 1)⟩,⟨Z984,(R Z4527 u96 96),Z984,Z984⟩,⟨(R u29 Z1565 29),(R Z5364 u96 96),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2514 113),Z6377,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z295,Z3656,Z7388,Z295⟩,⟨Z1128,Z4785,Z1128,Z1128⟩,⟨(R u98 Z1860 98),(R Z5532 u96 96),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u113 Z2713 113),(R Z6723 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z491,(R Z4007 u96 96),(R Z7609 u104 104),Z491⟩,⟨(R u93 Z1292 93),Z5066,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2162 u34 34),Z5694,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u64 Z2851 64),Z6854,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u80 Z711 80),(R Z4270 u96 96),Z7782,(R u80 Z711 80)⟩,⟨(R u12 Z1416 12),Z5213,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2279,(R Z5999 u104 104),Z2279,Z2279⟩,⟨(R u60 Z3067 60),Z7024,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3488,Z7307,(R u12 Z146 12)⟩,⟨Z1001,Z4583,Z1001,Z1001⟩,⟨(R u98 Z1751 98),Z5406,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u113 (R u98 Z2554 98) 113),(R Z6450 u88 88),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨Z334,Z3722,(R Z7507 u88 88),Z334⟩,⟨Z1156,Z4811,Z1156,Z1156⟩,⟨Z1948,Z5572,Z1948,Z1948⟩,⟨Z2769,(R Z6756 u104 104),Z2769,Z2769⟩⟩,⟨⟨(R u12 Z518 12),Z4131,(R (R Z7660 u88 88) u104 104),(R u12 Z518 12)⟩,⟨Z1344,Z5095,Z1344,Z1344⟩,⟨Z2185,(R Z5732 u96 96),Z2185,Z2185⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),Z6887,(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u80 Z807 80),Z4343,Z7818,(R u80 Z807 80)⟩,⟨Z1441,Z5251,Z1441,Z1441⟩,⟨(R u109 Z2315 109),(R Z6070 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3207 u125 125) u128 128),Z7089,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3318,Z7165,(R u65 Z26 65)⟩,⟨Z907,Z4414,Z907,Z907⟩,⟨(R u93 Z1490 93),Z5296,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2359 109),(R Z6187 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3550,(R Z7339 u88 88),(R u65 Z227 65)⟩,⟨(R Z1036 u88 88),Z4678,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u103 Z1798 103),(R Z5458 u96 96),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2612 113),Z6590,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z369,Z3825,(R Z7544 u104 104),Z369⟩,⟨Z1202,(R Z4850 u96 96),Z1202,Z1202⟩,⟨Z2042,Z5621,Z2042,Z2042⟩,⟨(R (R Z2811 u39 39) u63 63),Z6803,(R (R Z2811 u39 39) u63 63),(R (R Z2811 u39 39) u63 63)⟩⟩,⟨⟨(R u12 Z568 12),Z4175,Z7702,(R u12 Z568 12)⟩,⟨Z1370,(R Z5142 u96 96),Z1370,Z1370⟩,⟨Z2229,Z5800,Z2229,Z2229⟩,⟨(R Z2993 u124 124),Z6950,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3375,(R Z7227 u88 88),(R u65 Z66 65)⟩,⟨Z941,Z4490,Z941,Z941⟩,⟨(R u93 Z1531 93),Z5328,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2491 49),Z6267,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z281,Z3615,(R Z7371 u104 104),Z281⟩,⟨Z1101,Z4764,Z1101,Z1101⟩,⟨Z1838,Z5497,Z1838,Z1838⟩,⟨Z2667,Z6678,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z447 65),Z3978,(R Z7576 u88 88),(R u65 Z447 65)⟩,⟨Z1218,Z4887,Z1218,Z1218⟩,⟨(R u109 Z2115 109),(R Z5659 u96 96),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u103 Z2832 103),(R Z6831 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4226,Z7723,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1403,Z5183,Z1403,Z1403⟩,⟨(R u12 Z2251 12),Z5935,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u60 Z3055 60),Z6987,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3451,(R Z7265 u104 104),(R u1 Z104 1)⟩,⟨Z989,(R Z4535 u96 96),Z989,Z989⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5371 u96 96),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6386,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨Z299,Z3675,Z7492,Z299⟩,⟨Z1140,Z4794,Z1140,Z1140⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5537 u96 96),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2731 u125 125),Z6728,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z503,Z4026,Z7625,Z503⟩,⟨Z1315,Z5073,Z1315,Z1315⟩,⟨(R u98 Z2170 98),Z5703,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R u64 Z2855 64),(R Z6860 u104 104),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z724,Z4298,Z7789,Z724⟩,⟨(R u60 Z1420 60),(R Z5224 u96 96),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6014,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u64 (R u60 Z3071 60) 64),Z7042,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3495,(R Z7312 u104 104),(R u12 Z161 12)⟩,⟨Z1005,Z4599,Z1005,Z1005⟩,⟨(R u98 Z1755 98),(R Z5420 u96 96),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u113 (R u98 Z2558 98) 113),(R Z6470 u88 88),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3737,Z7513,(R u103 Z341 103)⟩,⟨Z1167,Z4820,Z1167,Z1167⟩,⟨(R u98 Z1957 98),Z5579,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2773,Z6766,Z2773,Z2773⟩⟩,⟨⟨Z528,Z4139,(R (R Z7664 u88 88) u104 104),Z528⟩,⟨Z1348,Z5100,Z1348,Z1348⟩,⟨Z2199,(R Z5738 u96 96),Z2199,Z2199⟩,⟨(R u113 Z2928 113),Z6903,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),Z4351,Z7825,(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z5258 u96 96),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u109 Z2326 109),Z6086,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),Z7093,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 (R u60 Z3275 60) 64),(R Z7120 u104 104),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4378 u96 96),Z7840,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1470 29),(R Z5264 u96 96),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2332 45),(R Z6122 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z186,Z3506,Z7318,Z186⟩,⟨Z1013,Z4614,Z1013,Z1013⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z5432 u96 96),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u49 Z2579 49),Z6498,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3763,(R Z7531 u104 104),(R u103 Z346 103)⟩,⟨Z1187,Z4828,Z1187,Z1187⟩,⟨(R Z1974 u104 104),(R Z5598 u96 96),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2778,Z6772,Z2778,Z2778⟩⟩,⟨⟨Z555,Z4149,(R Z7675 u88 88),Z555⟩,⟨Z1354,Z5118,Z1354,Z1354⟩,⟨Z2210,(R Z5748 u96 96),Z2210,Z2210⟩,⟨(R u60 Z2958 60),Z6910,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨Z35,Z3327,Z7181,Z35⟩,⟨Z923,Z4442,Z923,Z923⟩,⟨(R (R u93 Z1499 93) u125 125),Z5305,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2364 109),Z6207,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z255,Z3574,Z7346,Z255⟩,⟨(R Z1041 u88 88),Z4695,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1815 u97 97),Z5466,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2617 113),(R Z6614 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z380,Z3859,Z7552,Z380⟩,⟨Z1207,(R Z4857 u96 96),Z1207,Z1207⟩,⟨Z2049,Z5636,Z2049,Z2049⟩,⟨(R u127 Z2818 127),Z6811,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R u12 Z579 12),Z4195,(R Z7708 u104 104),(R u12 Z579 12)⟩,⟨Z1383,Z5151,Z1383,Z1383⟩,⟨(R Z2237 u111 111),Z5812,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z2999,(R Z6971 u88 88),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3392,(R Z7235 u88 88),(R u98 (R u65 Z71 65) 98)⟩,⟨Z962,Z4506,Z962,Z962⟩,⟨(R u93 Z1536 93),Z5338,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2505 49),Z6286,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z288,Z3642,Z7377,Z288⟩,⟨Z1114,Z4774,Z1114,Z1114⟩,⟨(R u98 Z1847 98),Z5511,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2677,Z6702,Z2677,Z2677⟩⟩,⟨⟨Z465,Z3990,Z7583,Z465⟩,⟨Z1226,Z4896,Z1226,Z1226⟩,⟨(R Z2133 u97 97),Z5668,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2844,Z6836,Z2844,Z2844⟩⟩,⟨⟨(R Z692 u16 16),Z4235,(R Z7770 u104 104),(R Z692 u16 16)⟩,⟨Z1408,Z5198,Z1408,Z1408⟩,⟨(R u12 Z2257 12),Z5974,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u60 Z3060 60),(R Z7010 u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3458,Z7272,(R u65 Z125 65)⟩,⟨Z994,Z4555,Z994,Z994⟩,⟨(R u64 Z1624 64),Z5380,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2529 49),Z6414,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3708,Z7498,(R Z322 u39 39)⟩,⟨Z1146,Z4801,Z1146,Z1146⟩,⟨(R u109 Z1917 109),Z5545,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2754,(R Z6740 u104 104),Z2754,Z2754⟩⟩,⟨⟨(R Z508 u76 76),Z4035,(R Z7638 u88 88),(R Z508 u76 76)⟩,⟨Z1328,Z5084,Z1328,Z1328⟩,⟨Z2175,(R Z5713 u96 96),Z2175,Z2175⟩,⟨(R u64 Z2860 64),Z6867,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z750,Z4322,(R Z7803 u104 104),Z750⟩,⟨(R u12 Z1425 12),(R Z5236 u96 96),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2300 45),Z6035,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 Z3169 64),(R Z7060 u104 104),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 Z3279 64),(R Z7146 u104 104),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4394,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1477 29),Z5275,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2336 45),Z6146,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z191 u76 76),Z3531,(R Z7324 u104 104),(R Z191 u76 76)⟩,⟨Z1023,Z4654,Z1023,Z1023⟩,⟨(R Z1786 u39 39),Z5439,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2589 49),Z6522,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z356,Z3795,Z7536,Z356⟩,⟨Z1193,Z4834,Z1193,Z1193⟩,⟨(R u103 Z2022 103),(R Z5603 u96 96),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2783,(R Z6794 u88 88),Z2783,Z2783⟩⟩,⟨⟨(R Z559 u76 76),Z4162,(R Z7680 u88 88),(R Z559 u76 76)⟩,⟨Z1358,Z5128,Z1358,Z1358⟩,⟨Z2214,Z5772,Z2214,Z2214⟩,⟨Z2978,Z6918,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3341,Z7204,(R u1 Z40 1)⟩,⟨Z927,Z4454,Z927,Z927⟩,⟨(R u29 Z1503 29),(R Z5316 u96 96),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2395 45),Z6238,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z263,Z3589,Z7350,Z263⟩,⟨(R u93 Z1076 93),Z4715,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1825,Z5474,Z1825,Z1825⟩,⟨Z2647,Z6634,Z2647,Z2647⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3868,Z7559,(R (R Z402 u88 88) u104 104)⟩,⟨Z1211,Z4863,Z1211,Z1211⟩,⟨(R Z2054 u39 39),Z5645,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u127 Z2822 127),(R Z6818 u88 88),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4206,Z7713,(R (R u12 Z588 12) u16 16)⟩,⟨Z1391,Z5161,Z1391,Z1391⟩,⟨Z2242,Z5845,Z2242,Z2242⟩,⟨Z3041,(R Z6976 u88 88),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3399,Z7242,(R u1 Z91 1)⟩,⟨Z979,(R Z4518 u96 96),Z979,Z979⟩,⟨(R u29 Z1555 29),(R Z5352 u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2510 113),Z6366,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z292,Z3651,Z7383,Z292⟩,⟨Z1119,Z4780,Z1119,Z1119⟩,⟨Z1854,Z5526,Z1854,Z1854⟩,⟨Z2681,Z6717,Z2681,Z2681⟩⟩,⟨⟨(R u12 Z475 12),Z3998,(R Z7606 u104 104),(R u12 Z475 12)⟩,⟨(R u93 Z1281 93),Z5060,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2159,Z5678,Z2159,Z2159⟩,⟨(R u64 Z2848 64),Z6850,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z696,Z4247,(R Z7774 u104 104),Z696⟩,⟨Z1412,Z5206,Z1412,Z1412⟩,⟨Z2269,Z5994,Z2269,Z2269⟩,⟨(R u64 (R u60 Z3064 60) 64),Z7017,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3464,Z7281,(R u65 Z129 65)⟩,⟨Z998,Z4571,Z998,Z998⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5399,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6430,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨Z331,Z3716,(R (R Z7504 u88 88) u104 104),Z331⟩,⟨Z1151,Z4806,Z1151,Z1151⟩,⟨(R Z1945 u34 34),Z5555,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2763,(R Z6752 u88 88),Z2763,Z2763⟩⟩,⟨⟨Z512,Z4123,(R (R Z7652 u88 88) u104 104),Z512⟩,⟨Z1336,(R Z5091 u96 96),Z1336,Z1336⟩,⟨(R u98 Z2179 98),(R Z5720 u96 96),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R (R Z2889 u88 88) u104 104),Z6874,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z767,Z4331,(R Z7808 u104 104),Z767⟩,⟨(R u60 Z1431 60),(R Z5247 u96 96),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2306 45),(R Z6054 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3202,Z7086,Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 (R u60 Z3283 60) 64),Z7158,(R u65 Z22 65)⟩,⟨Z894,Z4402,Z894,Z894⟩,⟨(R u93 Z1486 93),Z5283,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2356 109),Z6178,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3545,(R Z7336 u88 88),(R u1 Z195 1)⟩,⟨Z1030,Z4666,Z1030,Z1030⟩,⟨(R Z1791 u39 39),(R Z5454 u96 96),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2603 113),Z6578,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z363,Z3818,(R Z7541 u104 104),Z363⟩,⟨(R Z1197 u88 88),Z4840,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),Z5612,(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,⟨Z2787,Z6799,Z2787,Z2787⟩⟩,⟨⟨(R Z563 u76 76),Z4170,Z7699,(R Z563 u76 76)⟩,⟨Z1364,(R Z5138 u96 96),Z1364,Z1364⟩,⟨Z2223,Z5781,Z2223,Z2223⟩,⟨Z2990,Z6946,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3357,Z7209,(R u65 Z63 65)⟩,⟨Z933,Z4479,Z933,Z933⟩,⟨(R u29 Z1508 29),Z5322,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u80 Z2474 80),Z6258,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨Z275,Z3595,Z7365,Z275⟩,⟨Z1091,(R Z4757 u96 96),Z1091,Z1091⟩,⟨Z1835,Z5479,Z1835,Z1835⟩,⟨Z2661,Z6658,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z440 65),Z3879,(R Z7571 u88 88),(R u65 Z440 65)⟩,⟨Z1215,Z4874,Z1215,Z1215⟩,⟨(R u45 Z2084 45),(R Z5656 u96 96),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2829 103),(R Z6824 u88 88),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4215,Z7719,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1396,Z5174,Z1396,Z1396⟩,⟨(R u60 Z2248 60),Z5858,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3049 u124 124),Z6983,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3434,(R Z7257 u104 104),(R u1 Z101 1)⟩,⟨Z985,(R Z4530 u96 96),Z985,Z985⟩,⟨(R u29 Z1567 29),(R Z5366 u96 96),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2515 113),Z6378,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z296,Z3660,Z7390,Z296⟩,⟨Z1131,Z4786,Z1131,Z1131⟩,⟨Z1864,(R Z5533 u96 96),Z1864,Z1864⟩,⟨(R u113 Z2714 113),Z6724,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z492,Z4010,Z7613,Z492⟩,⟨(R u93 Z1293 93),Z5067,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u98 Z2164 98),Z5696,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z2852,(R Z6856 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u80 Z712 80),Z4278,Z7784,(R u80 Z712 80)⟩,⟨(R u60 Z1417 60),Z5215,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2290 u76 76),Z6002,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u60 Z3068 60),Z7025,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3489,(R Z7308 u88 88),(R u12 Z150 12)⟩,⟨Z1002,Z4594,Z1002,Z1002⟩,⟨(R u98 Z1752 98),Z5408,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u113 Z2555 113),(R Z6458 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3724,(R Z7508 u88 88),(R u103 Z335 103)⟩,⟨Z1158,(R Z4815 u96 96),Z1158,Z1158⟩,⟨(R Z1949 u34 34),Z5573,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2770,Z6757,Z2770,Z2770⟩⟩,⟨⟨(R u12 Z519 12),Z4134,(R (R Z7661 u88 88) u104 104),(R u12 Z519 12)⟩,⟨Z1345,Z5096,Z1345,Z1345⟩,⟨Z2189,(R Z5733 u96 96),Z2189,Z2189⟩,⟨Z2893,(R Z6889 u88 88),Z2893,Z2893⟩⟩,⟨⟨(R u80 Z812 80),Z4346,Z7819,(R u80 Z812 80)⟩,⟨(R (R Z1460 u76 76) u96 96),Z5253,(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u109 Z2317 109),Z6074,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3208 u125 125) u128 128),Z7090,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3319,Z7174,(R u65 Z28 65)⟩,⟨Z908,Z4422,Z908,Z908⟩,⟨(R u93 Z1491 93),Z5298,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2360 109),Z6190,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3564,(R Z7340 u88 88),(R u65 Z232 65)⟩,⟨(R Z1037 u88 88),Z4679,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1799,(R Z5459 u96 96),Z1799,Z1799⟩,⟨(R u113 Z2613 113),Z6594,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z372,Z3830,Z7546,Z372⟩,⟨Z1203,(R Z4852 u96 96),Z1203,Z1203⟩,⟨Z2043,Z5623,Z2043,Z2043⟩,⟨(R (R Z2812 u39 39) u63 63),(R Z6806 u88 88),(R (R Z2812 u39 39) u63 63),(R (R Z2812 u39 39) u63 63)⟩⟩,⟨⟨(R u12 Z569 12),Z4182,Z7703,(R u12 Z569 12)⟩,⟨Z1374,(R Z5143 u96 96),Z1374,Z1374⟩,⟨Z2230,Z5803,Z2230,Z2230⟩,⟨(R Z2994 u124 124),(R Z6951 u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3382,(R (R Z7230 u88 88) u104 104),(R u65 Z67 65)⟩,⟨Z954,Z4491,Z954,Z954⟩,⟨(R u93 Z1532 93),(R Z5329 u96 96),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2495 49),Z6270,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z284,Z3616,(R Z7372 u104 104),Z284⟩,⟨Z1107,Z4768,Z1107,Z1107⟩,⟨(R Z1839 u34 34),Z5499,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2670,Z6681,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z452 65),Z3979,Z7579,(R u65 Z452 65)⟩,⟨Z1219,Z4889,Z1219,Z1219⟩,⟨(R u109 Z2116 109),(R Z5661 u96 96),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u127 (R u103 Z2833 103) 127),Z6832,(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4227,Z7725,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1404,Z5185,Z1404,Z1404⟩,⟨(R u60 (R u12 Z2252 12) 60),Z5954,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R u60 Z3056 60),(R Z7001 u104 104),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3452,(R Z7266 u104 104),(R u65 Z115 65)⟩,⟨Z990,(R Z4538 u96 96),Z990,Z990⟩,⟨(R u93 Z1593 93),Z5375,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2522,Z6390,Z2522,Z2522⟩⟩,⟨⟨Z300,Z3679,(R Z7493 u104 104),Z300⟩,⟨(R Z1142 u88 88),Z4795,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z1905 109),(R Z5538 u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2734,Z6731,Z2734,Z2734⟩⟩,⟨⟨Z504,Z4027,(R Z7634 u88 88),Z504⟩,⟨Z1316,Z5075,Z1316,Z1316⟩,⟨(R u98 Z2171 98),(R Z5708 u96 96),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z2856,(R Z6861 u104 104),Z2856,Z2856⟩⟩,⟨⟨(R Z745 u16 16),Z4306,(R Z7797 u104 104),(R Z745 u16 16)⟩,⟨(R u12 Z1421 12),Z5225,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6018,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u60 Z3072 60),(R Z7045 u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨Z164,Z3498,Z7313,Z164⟩,⟨Z1006,Z4602,Z1006,Z1006⟩,⟨(R u98 Z1756 98),Z5421,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2575,(R Z6474 u88 88),Z2575,Z2575⟩⟩,⟨⟨(R u103 Z342 103),Z3756,(R Z7514 u104 104),(R u103 Z342 103)⟩,⟨Z1169,Z4821,Z1169,Z1169⟩,⟨Z1960,Z5582,Z1960,Z1960⟩,⟨Z2774,(R Z6767 u88 88),Z2774,Z2774⟩⟩,⟨⟨Z531,Z4142,(R Z7667 u88 88),Z531⟩,⟨Z1349,Z5105,Z1349,Z1349⟩,⟨Z2204,(R Z5739 u96 96),Z2204,Z2204⟩,⟨(R u113 Z2933 113),Z6904,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R u80 Z827 80) u96 96),Z4354,Z7830,(R (R u80 Z827 80) u96 96)⟩,⟨(R (R (R Z1464 u76 76) u96 96) u124 124),(R Z5259 u96 96),(R (R (R Z1464 u76 76) u96 96) u124 124),(R (R (R Z1464 u76 76) u96 96) u124 124)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z6094,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7107 u88 88),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u64 (R u60 Z3276 60) 64),Z7121,(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4379 u96 96),Z7844,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1473 29),(R Z5266 u96 96),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2333 45),Z6134,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z188 u76 76),Z3514,(R Z7320 u88 88),(R Z188 u76 76)⟩,⟨Z1017,Z4615,Z1017,Z1017⟩,⟨(R u98 (R Z1763 u97 97) 98),Z5433,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u49 Z2586 49),(R Z6502 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z347,Z3765,Z7532,Z347⟩,⟨Z1190,Z4829,Z1190,Z1190⟩,⟨(R u103 Z2015 103),(R Z5599 u96 96),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2780,Z6773,Z2780,Z2780⟩⟩,⟨⟨Z556,Z4151,(R Z7676 u88 88),Z556⟩,⟨Z1355,Z5121,Z1355,Z1355⟩,⟨Z2211,Z5754,Z2211,Z2211⟩,⟨(R u60 Z2959 60),Z6911,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3333,Z7183,(R u1 Z36 1)⟩,⟨Z924,Z4446,Z924,Z924⟩,⟨Z1500,Z5308,Z1500,Z1500⟩,⟨(R u109 Z2365 109),Z6210,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z256,Z3575,Z7347,Z256⟩,⟨Z1042,Z4702,Z1042,Z1042⟩,⟨Z1818,Z5467,Z1818,Z1818⟩,⟨Z2628,(R Z6618 u104 104),Z2628,Z2628⟩⟩,⟨⟨(R u80 Z381 80),Z3860,Z7553,(R u80 Z381 80)⟩,⟨Z1208,Z4859,Z1208,Z1208⟩,⟨Z2050,Z5638,Z2050,Z2050⟩,⟨(R u103 Z2819 103),Z6812,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u12 Z580 12),Z4198,(R Z7709 u104 104),(R u12 Z580 12)⟩,⟨Z1384,Z5152,Z1384,Z1384⟩,⟨(R Z2238 u111 111),Z5838,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u60 Z3009 60),(R Z6973 u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨Z88,Z3393,Z7239,Z88⟩,⟨Z967,(R Z4513 u96 96),Z967,Z967⟩,⟨(R Z1552 u96 96),(R Z5341 u96 96),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u113 Z2506 113),Z6350,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z289,Z3644,Z7378,Z289⟩,⟨Z1116,Z4775,Z1116,Z1116⟩,⟨(R u98 Z1848 98),Z5517,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R Z2678 u124 124),Z6713,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u12 Z470 12),Z3991,(R Z7597 u104 104),(R u12 Z470 12)⟩,⟨Z1227,Z4899,Z1227,Z1227⟩,⟨Z2136,Z5670,Z2136,Z2136⟩,⟨(R u64 Z2845 64),Z6837,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R Z693 u16 16),Z4238,(R Z7771 u104 104),(R Z693 u16 16)⟩,⟨Z1409,Z5199,Z1409,Z1409⟩,⟨(R u60 (R u12 Z2258 12) 60),Z5978,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R u60 Z3061 60),(R Z7011 u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3460,Z7273,(R u65 Z126 65)⟩,⟨Z995,Z4563,Z995,Z995⟩,⟨(R Z1627 u16 16),Z5388,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2531 49),(R Z6418 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3710,Z7499,(R Z323 u39 39)⟩,⟨(R Z1147 u88 88),(R Z4802 u96 96),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1924,Z5546,Z1924,Z1924⟩,⟨Z2757,Z6741,Z2757,Z2757⟩⟩,⟨⟨(R Z509 u76 76),Z4042,(R Z7639 u88 88),(R Z509 u76 76)⟩,⟨Z1330,Z5088,Z1330,Z1330⟩,⟨(R u98 Z2176 98),(R Z5715 u96 96),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z2867,Z6869,Z2867,Z2867⟩⟩,⟨⟨(R u80 Z755 80),(R Z4326 u96 96),(R Z7804 u104 104),(R u80 Z755 80)⟩,⟨(R u60 Z1426 60),Z5240,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2302 45),Z6038,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u64 Z3170 64),Z7082,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 Z3280 64),(R Z7147 u104 104),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4395,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1483 29),Z5278,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2337 45),Z6150,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R Z192 u76 76),Z3533,Z7327,(R Z192 u76 76)⟩,⟨Z1024,Z4655,Z1024,Z1024⟩,⟨(R Z1787 u39 39),Z5444,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2590 49),Z6526,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z357,Z3799,Z7537,Z357⟩,⟨Z1194,Z4836,Z1194,Z1194⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),(R Z5604 u96 96),(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,⟨Z2784,Z6795,Z2784,Z2784⟩⟩,⟨⟨(R Z560 u76 76),Z4163,(R Z7683 u88 88),(R Z560 u76 76)⟩,⟨Z1359,Z5132,Z1359,Z1359⟩,⟨Z2217,Z5774,Z2217,Z2217⟩,⟨Z2979,Z6921,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3351,Z7206,(R u1 Z41 1)⟩,⟨Z930,Z4462,Z930,Z930⟩,⟨(R u29 Z1504 29),Z5317,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2435,Z6242,Z2435,Z2435⟩⟩,⟨⟨Z267,Z3591,Z7351,Z267⟩,⟨(R u93 Z1077 93),Z4752,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1826,Z5475,Z1826,Z1826⟩,⟨(R u60 Z2648 60),Z6638,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z406,Z3873,Z7562,Z406⟩,⟨Z1212,Z4864,Z1212,Z1212⟩,⟨(R Z2055 u39 39),Z5648,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u103 Z2823 103),(R (R Z6821 u88 88) u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4207,Z7715,(R (R u12 Z590 12) u16 16)⟩,⟨Z1392,Z5163,Z1392,Z1392⟩,⟨Z2244,Z5848,Z2244,Z2244⟩,⟨(R u127 Z3042 127),(R Z6977 u88 88),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3412,Z7243,(R u1 Z92 1)⟩,⟨Z980,(R Z4519 u96 96),Z980,Z980⟩,⟨(R u29 Z1556 29),Z5353,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2511 113),(R Z6370 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z293,Z3653,Z7385,Z293⟩,⟨Z1121,Z4782,Z1121,Z1121⟩,⟨(R u98 Z1858 98),Z5527,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u49 Z2682 49),(R Z6719 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z478,Z4002,(R Z7607 u104 104),Z478⟩,⟨(R u93 Z1286 93),(R Z5062 u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2160 u34 34),Z5689,(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R u64 Z2849 64),Z6851,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u80 Z708 80),Z4254,Z7776,(R u80 Z708 80)⟩,⟨Z1413,(R Z5211 u96 96),Z1413,Z1413⟩,⟨Z2270,(R Z5997 u104 104),Z2270,Z2270⟩,⟨(R u64 (R u60 Z3065 60) 64),Z7019,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3465,Z7284,(R u65 Z130 65)⟩,⟨Z999,Z4574,Z999,Z999⟩,⟨(R u98 Z1749 98),Z5401,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2552 113),Z6434,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z332,Z3718,(R Z7505 u88 88),Z332⟩,⟨Z1154,Z4807,Z1154,Z1154⟩,⟨(R Z1946 u34 34),Z5557,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2764,Z6753,Z2764,Z2764⟩⟩,⟨⟨(R u12 Z513 12),Z4126,(R Z7655 u88 88),(R u12 Z513 12)⟩,⟨Z1341,Z5092,Z1341,Z1341⟩,⟨(R u98 Z2180 98),(R Z5721 u96 96),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),Z6875,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R Z776 u111 111),Z4334,(R Z7809 u104 104),(R Z776 u111 111)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5248,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u45 Z2312 45),Z6058,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z3205 u125 125) u128 128),(R Z7087 u104 104),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 Z3284 64),Z7161,(R u65 Z24 65)⟩,⟨Z904,Z4403,Z904,Z904⟩,⟨(R u93 Z1487 93),Z5293,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2357 109),Z6182,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3546,(R Z7337 u88 88),(R u65 Z221 65)⟩,⟨Z1031,Z4667,Z1031,Z1031⟩,⟨(R u103 Z1796 103),(R Z5455 u96 96),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2604 113),Z6582,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z365,Z3821,(R Z7542 u104 104),Z365⟩,⟨(R Z1198 u88 88),Z4845,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R u103 Z2029 103) u111 111),Z5613,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R (R Z2808 u39 39) u63 63),Z6800,(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨Z564,Z4171,Z7700,Z564⟩,⟨Z1368,(R Z5139 u96 96),Z1368,Z1368⟩,⟨Z2224,Z5784,Z2224,Z2224⟩,⟨Z2991,(R Z6947 u88 88),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3359,Z7210,(R u65 Z64 65)⟩,⟨Z934,Z4486,Z934,Z934⟩,⟨(R u29 Z1509 29),Z5323,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R (R Z2482 u104 104) u111 111) u128 128),(R Z6262 u104 104),(R (R (R Z2482 u104 104) u111 111) u128 128),(R (R (R Z2482 u104 104) u111 111) u128 128)⟩⟩,⟨⟨Z276,Z3613,Z7367,Z276⟩,⟨Z1095,Z4759,Z1095,Z1095⟩,⟨Z1836,Z5490,Z1836,Z1836⟩,⟨Z2664,Z6662,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z441 65),Z3881,(R Z7572 u88 88),(R u65 Z441 65)⟩,⟨Z1216,Z4883,Z1216,Z1216⟩,⟨(R u45 Z2096 45),(R Z5657 u96 96),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u127 (R u103 Z2830 103) 127),(R Z6826 u88 88),(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4218,Z7720,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1400,Z5179,Z1400,Z1400⟩,⟨(R u12 Z2249 12),Z5864,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z6984 u104 104),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3437,Z7259,(R u1 Z102 1)⟩,⟨Z986,(R Z4531 u96 96),Z986,Z986⟩,⟨(R u93 Z1590 93),(R Z5368 u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2517 113),Z6379,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z297,Z3672,(R Z7489 u88 88),Z297⟩,⟨Z1138,(R Z4788 u96 96),Z1138,Z1138⟩,⟨(R Z1869 u104 104),(R Z5535 u96 96),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2719 113),Z6725,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z495,Z4022,Z7618,Z495⟩,⟨Z1304,Z5069,Z1304,Z1304⟩,⟨Z2165,Z5698,Z2165,Z2165⟩,⟨Z2853,(R Z6857 u104 104),Z2853,Z2853⟩⟩,⟨⟨Z715,Z4290,Z7785,Z715⟩,⟨Z1418,Z5218,Z1418,Z1418⟩,⟨(R (R Z2291 u76 76) u124 124),Z6006,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u64 (R u60 Z3069 60) 64),Z7029,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3491,Z7309,(R u12 Z158 12)⟩,⟨Z1003,Z4595,Z1003,Z1003⟩,⟨(R u98 Z1753 98),Z5410,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R (R Z6462 u88 88) u104 104),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3733,(R Z7509 u88 88),(R u103 Z336 103)⟩,⟨Z1160,Z4816,Z1160,Z1160⟩,⟨(R Z1950 u34 34),Z5575,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2771,Z6758,Z2771,Z2771⟩⟩,⟨⟨(R u12 Z522 12),Z4135,(R (R Z7662 u88 88) u104 104),(R u12 Z522 12)⟩,⟨Z1346,Z5097,Z1346,Z1346⟩,⟨Z2197,(R Z5734 u96 96),Z2197,Z2197⟩,⟨(R u113 Z2921 113),Z6890,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z818 80),Z4347,Z7820,(R u80 Z818 80)⟩,⟨(R (R Z1461 u96 96) u124 124),Z5254,(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R u109 Z2322 109),Z6078,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3209 u125 125),Z7091,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3320,(R Z7176 u88 88),(R u65 Z29 65)⟩,⟨Z920,(R Z4426 u96 96),Z920,Z920⟩,⟨(R u93 Z1493 93),Z5299,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2361 109),Z6198,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3566,(R Z7341 u88 88),(R u65 Z233 65)⟩,⟨(R Z1038 u88 88),Z4686,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1800,(R Z5460 u96 96),Z1800,Z1800⟩,⟨(R u113 Z2614 113),(R Z6602 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3847,Z7548,(R Z377 u16 16)⟩,⟨Z1204,(R Z4853 u96 96),Z1204,Z1204⟩,⟨Z2044,Z5632,Z2044,Z2044⟩,⟨(R u127 Z2815 127),Z6807,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u12 Z573 12),Z4183,(R Z7705 u104 104),(R u12 Z573 12)⟩,⟨Z1377,(R Z5144 u96 96),Z1377,Z1377⟩,⟨Z2231,Z5805,Z2231,Z2231⟩,⟨(R Z2995 u124 124),Z6952,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3384,(R Z7231 u88 88),(R u98 (R u65 Z68 65) 98)⟩,⟨Z957,Z4494,Z957,Z957⟩,⟨(R u93 Z1533 93),Z5330,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2497 49),Z6274,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z285,Z3617,(R Z7373 u104 104),Z285⟩,⟨Z1108,Z4769,Z1108,Z1108⟩,⟨(R Z1840 u34 34),Z5501,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨Z2673,Z6682,Z2673,Z2673⟩⟩,⟨⟨Z455,Z3982,(R Z7580 u104 104),Z455⟩,⟨Z1220,Z4890,Z1220,Z1220⟩,⟨(R u109 Z2121 109),Z5663,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2840,Z6833,Z2840,Z2840⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4230,Z7727,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1405,Z5188,Z1405,Z1405⟩,⟨(R u60 Z2254 60),Z5958,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u64 (R u60 Z3057 60) 64),Z7004,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3454,(R Z7267 u104 104),(R u65 Z116 65)⟩,⟨Z991,(R Z4539 u96 96),Z991,Z991⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5376,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2523 49),Z6394,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z308,Z3689,Z7494,Z308⟩,⟨(R Z1143 u88 88),Z4797,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z1906 109),(R Z5540 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2748,Z6732,Z2748,Z2748⟩⟩,⟨⟨Z505,Z4030,(R (R Z7635 u88 88) u104 104),Z505⟩,⟨Z1321,(R Z5077 u96 96),Z1321,Z1321⟩,⟨Z2172,(R Z5710 u96 96),Z2172,Z2172⟩,⟨(R u64 Z2857 64),Z6863,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4314,(R Z7798 u104 104),(R Z746 u16 16)⟩,⟨(R u60 Z1422 60),Z5226,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2297 45),Z6022,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3076 60),Z7054,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩⟩,⟨⟨⟨Z173,Z3500,Z7314,Z173⟩,⟨Z1007,Z4603,Z1007,Z1007⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5422,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u49 Z2576 49),(R Z6478 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z343,Z3758,Z7515,Z343⟩,⟨Z1172,Z4822,Z1172,Z1172⟩,⟨(R u98 Z1967 98),(R Z5587 u96 96),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2775,Z6768,Z2775,Z2775⟩⟩,⟨⟨Z550,Z4143,(R Z7668 u88 88),Z550⟩,⟨Z1350,Z5111,Z1350,Z1350⟩,⟨Z2206,(R Z5741 u96 96),Z2206,Z2206⟩,⟨(R u113 Z2934 113),(R Z6905 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R u80 (R Z828 u76 76) 80) u96 96),Z4355,Z7833,(R (R u80 (R Z828 u76 76) 80) u96 96)⟩,⟨(R (R (R Z1465 u76 76) u96 96) u124 124),(R Z5261 u96 96),(R (R (R Z1465 u76 76) u96 96) u124 124),(R (R (R Z1465 u76 76) u96 96) u124 124)⟩,⟨Z2329,Z6106,Z2329,Z2329⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R Z7110 u88 88) u104 104),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u64 (R u60 Z3277 60) 64),(R Z7137 u104 104),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4382,Z7846,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1474 29),Z5268,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2334 45),(R Z6138 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z189 u76 76),Z3527,Z7321,(R Z189 u76 76)⟩,⟨Z1018,Z4650,Z1018,Z1018⟩,⟨Z1765,Z5434,Z1765,Z1765⟩,⟨(R u49 Z2587 49),Z6510,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z353,Z3793,Z7533,Z353⟩,⟨Z1191,Z4831,Z1191,Z1191⟩,⟨(R u103 Z2016 103),(R Z5601 u96 96),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2781,Z6774,Z2781,Z2781⟩⟩,⟨⟨Z557,Z4154,(R Z7678 u88 88),Z557⟩,⟨Z1356,Z5123,Z1356,Z1356⟩,⟨Z2212,Z5769,Z2212,Z2212⟩,⟨(R u60 Z2962 60),Z6912,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3337,Z7202,(R u1 Z37 1)⟩,⟨Z925,Z4450,Z925,Z925⟩,⟨(R u29 Z1501 29),Z5313,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2383 45),Z6214,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z261,Z3578,Z7348,Z261⟩,⟨(R u29 Z1044 29),Z4703,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1823,Z5469,Z1823,Z1823⟩,⟨(R u60 Z2645 60),(R Z6622 u104 104),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u80 Z384 80),Z3861,Z7554,(R u80 Z384 80)⟩,⟨Z1209,Z4861,Z1209,Z1209⟩,⟨(R Z2052 u39 39),Z5639,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2820,Z6813,Z2820,Z2820⟩⟩,⟨⟨(R u12 Z581 12),Z4199,(R Z7710 u104 104),(R u12 Z581 12)⟩,⟨Z1385,Z5153,Z1385,Z1385⟩,⟨(R Z2240 u111 111),Z5839,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u127 Z3037 127),(R (R Z6974 u88 88) u104 104),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3394,(R Z7240 u104 104),(R u1 Z89 1)⟩,⟨Z968,(R Z4514 u96 96),Z968,Z968⟩,⟨Z1553,Z5345,Z1553,Z1553⟩,⟨(R u113 Z2507 113),(R Z6354 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z290,Z3645,Z7379,Z290⟩,⟨Z1117,Z4777,Z1117,Z1117⟩,⟨Z1852,(R Z5521 u96 96),Z1852,Z1852⟩,⟨(R Z2679 u124 124),Z6714,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u12 Z471 12),Z3994,Z7599,(R u12 Z471 12)⟩,⟨Z1254,Z5057,Z1254,Z1254⟩,⟨(R Z2157 u34 34),Z5674,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z2846,(R Z6848 u104 104),Z2846,Z2846⟩⟩,⟨⟨(R Z694 u16 16),Z4239,(R Z7772 u104 104),(R Z694 u16 16)⟩,⟨Z1410,Z5201,Z1410,Z1410⟩,⟨(R u60 (R u12 Z2261 12) 60),(R Z5982 u88 88),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u60 Z3062 60),(R Z7013 u104 104),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3462,Z7275,(R u65 Z127 65)⟩,⟨Z996,Z4565,Z996,Z996⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5397,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2549 113),Z6422,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3712,(R Z7501 u88 88),(R Z325 u39 39)⟩,⟨Z1148,Z4803,Z1148,Z1148⟩,⟨Z1928,Z5547,Z1928,Z1928⟩,⟨Z2760,Z6743,Z2760,Z2760⟩⟩,⟨⟨Z510,Z4043,(R Z7640 u88 88),Z510⟩,⟨Z1333,Z5089,Z1333,Z1333⟩,⟨(R u98 Z2177 98),(R Z5718 u96 96),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R (R Z2887 u104 104) u128 128),Z6871,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R u80 Z756 80),(R Z4327 u96 96),(R Z7805 u104 104),(R u80 Z756 80)⟩,⟨(R u12 Z1427 12),Z5243,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2303 45),Z6046,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3183,(R Z7083 u88 88),Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 (R u60 Z3281 60) 64),(R Z7148 u104 104),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4398,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1484 93),Z5279,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2338 45),Z6154,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z193 u76 76),Z3536,(R Z7332 u88 88),(R Z193 u76 76)⟩,⟨Z1025,Z4658,Z1025,Z1025⟩,⟨(R Z1788 u39 39),Z5445,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2591 49),(R Z6570 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z359,Z3800,(R Z7539 u104 104),Z359⟩,⟨(R Z1195 u88 88),(R Z4838 u96 96),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),(R Z5606 u96 96),(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,⟨Z2785,Z6797,Z2785,Z2785⟩⟩,⟨⟨(R Z561 u76 76),Z4166,(R Z7697 u104 104),(R Z561 u76 76)⟩,⟨Z1360,Z5133,Z1360,Z1360⟩,⟨Z2218,Z5775,Z2218,Z2218⟩,⟨Z2982,Z6925,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3352,(R Z7207 u104 104),(R u1 Z43 1)⟩,⟨Z931,(R Z4470 u96 96),Z931,Z931⟩,⟨(R u29 Z1505 29),Z5318,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u64 Z2452 64),(R Z6246 u88 88),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z269,Z3593,(R Z7362 u104 104),Z269⟩,⟨(R u93 Z1082 93),Z4753,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1827,Z5476,Z1827,Z1827⟩,⟨Z2651,Z6646,Z2651,Z2651⟩⟩,⟨⟨(R u1 Z408 1),Z3874,(R Z7567 u88 88),(R u1 Z408 1)⟩,⟨Z1213,Z4866,Z1213,Z1213⟩,⟨Z2056,(R Z5653 u96 96),Z2056,Z2056⟩,⟨(R u127 (R u103 Z2827 103) 127),(R Z6822 u88 88),(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4210 u96 96),Z7716,(R (R u12 Z591 12) u16 16)⟩,⟨Z1394,Z5172,Z1394,Z1394⟩,⟨(R u60 Z2245 60),Z5853,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u127 Z3043 127),(R Z6979 u88 88),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3432,Z7244,(R u1 Z99 1)⟩,⟨Z983,(R Z4526 u96 96),Z983,Z983⟩,⟨(R u29 Z1564 29),Z5358,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2512 113),Z6374,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z294,Z3654,Z7386,Z294⟩,⟨Z1127,Z4784,Z1127,Z1127⟩,⟨(R u98 Z1859 98),Z5528,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 Z2708 113),Z6720,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z484,(R Z4006 u96 96),(R Z7608 u104 104),Z484⟩,⟨(R u93 Z1287 93),Z5063,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2161 u34 34),Z5693,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z2850,Z6853,Z2850,Z2850⟩⟩,⟨⟨(R u80 Z709 80),Z4258,Z7777,(R u80 Z709 80)⟩,⟨Z1414,Z5212,Z1414,Z1414⟩,⟨Z2273,(R Z5998 u104 104),Z2273,Z2273⟩,⟨(R u60 Z3066 60),Z7022,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨Z141,Z3467,Z7285,Z141⟩,⟨Z1000,Z4575,Z1000,Z1000⟩,⟨(R u98 Z1750 98),Z5404,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u113 Z2553 113),Z6442,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3719,(R Z7506 u88 88),(R u103 Z333 103)⟩,⟨Z1155,Z4809,Z1155,Z1155⟩,⟨(R Z1947 u34 34),Z5568,(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨Z2768,Z6755,Z2768,Z2768⟩⟩,⟨⟨(R u12 Z516 12),Z4130,(R Z7657 u88 88),(R u12 Z516 12)⟩,⟨Z1342,Z5093,Z1342,Z1342⟩,⟨(R u98 Z2182 98),(R Z5723 u96 96),(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),Z6876,(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u80 Z805 80),Z4342,(R Z7810 u104 104),(R u80 Z805 80)⟩,⟨(R u60 (R u12 Z1433 12) 60),Z5249,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u109 Z2314 109),Z6066,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3206 u125 125) u128 128),Z7088,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3317,Z7164,(R u65 Z25 65)⟩,⟨Z906,Z4406,Z906,Z906⟩,⟨(R u93 Z1489 93),Z5294,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2358 109),(R Z6186 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3547,(R Z7338 u88 88),(R u65 Z226 65)⟩,⟨Z1035,Z4675,Z1035,Z1035⟩,⟨(R u103 Z1797 103),(R Z5457 u96 96),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2605 113),Z6586,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z366,Z3823,(R Z7543 u104 104),Z366⟩,⟨(R Z1199 u88 88),(R Z4849 u96 96),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2041,Z5615,Z2041,Z2041⟩,⟨(R Z2810 u39 39),Z6801,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u12 Z567 12),Z4174,Z7701,(R u12 Z567 12)⟩,⟨Z1369,(R Z5141 u96 96),Z1369,Z1369⟩,⟨Z2225,Z5798,Z2225,Z2225⟩,⟨Z2992,Z6948,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3373,(R Z7219 u104 104),(R u98 (R u65 Z65 65) 98)⟩,⟨Z936,Z4487,Z936,Z936⟩,⟨(R u29 Z1510 29),Z5325,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2490 49),Z6266,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z277,Z3614,(R Z7370 u104 104),Z277⟩,⟨Z1096,Z4762,Z1096,Z1096⟩,⟨Z1837,Z5495,Z1837,Z1837⟩,⟨Z2666,Z6666,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z446 65),Z3923,(R Z7575 u88 88),(R u65 Z446 65)⟩,⟨Z1217,Z4885,Z1217,Z1217⟩,⟨(R u109 Z2110 109),(R Z5658 u96 96),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u127 Z2831 127),Z6830,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4219,Z7721,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1401,Z5181,Z1401,Z1401⟩,⟨(R u60 Z2250 60),(R Z5907 u88 88),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3054 60),Z6985,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3439,Z7260,(R u1 Z103 1)⟩,⟨Z988,(R Z4534 u96 96),Z988,Z988⟩,⟨(R u93 Z1591 93),(R Z5369 u96 96),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2519 113),Z6382,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z298,Z3674,Z7490,Z298⟩,⟨Z1139,Z4793,Z1139,Z1139⟩,⟨Z1871,(R Z5536 u96 96),Z1871,Z1871⟩,⟨(R u113 Z2720 113),Z6726,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z502,Z4023,Z7621,Z502⟩,⟨Z1307,Z5071,Z1307,Z1307⟩,⟨Z2166,Z5700,Z2166,Z2166⟩,⟨(R u64 Z2854 64),(R Z6858 u104 104),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z722,Z4294,Z7788,Z722⟩,⟨(R u12 Z1419 12),Z5220,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6010,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R u64 (R u60 Z3070 60) 64),Z7039,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3493,Z7311,(R u12 Z159 12)⟩,⟨Z1004,Z4598,Z1004,Z1004⟩,⟨(R u98 Z1754 98),Z5413,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u113 Z2557 113),(R Z6466 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z340,Z3735,(R Z7510 u88 88),Z340⟩,⟨Z1165,Z4817,Z1165,Z1165⟩,⟨(R u98 Z1956 98),Z5577,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2772,Z6759,Z2772,Z2772⟩⟩,⟨⟨Z524,Z4138,(R (R Z7663 u88 88) u104 104),Z524⟩,⟨Z1347,Z5098,Z1347,Z1347⟩,⟨Z2198,(R Z5736 u96 96),Z2198,Z2198⟩,⟨(R u113 Z2927 113),(R Z6893 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R u80 (R Z824 u76 76) 80) u96 96),Z4350,Z7821,(R (R u80 (R Z824 u76 76) 80) u96 96)⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),Z5256,(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,⟨(R u109 Z2324 109),Z6082,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u127 Z3255 127),Z7092,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3321,Z7177,(R u65 Z31 65)⟩,⟨Z921,Z4431,Z921,Z921⟩,⟨(R u93 Z1494 93),Z5301,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2362 109),(R Z6202 u104 104),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z244,Z3570,Z7344,Z244⟩,⟨Z1039,Z4687,Z1039,Z1039⟩,⟨(R u103 Z1808 103),(R Z5462 u96 96),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2615 113),(R Z6606 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3854,Z7549,(R Z378 u16 16)⟩,⟨Z1205,(R Z4854 u96 96),Z1205,Z1205⟩,⟨Z2045,Z5633,Z2045,Z2045⟩,⟨(R u103 Z2816 103),Z6809,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u12 Z574 12),Z4190,(R Z7706 u104 104),(R u12 Z574 12)⟩,⟨Z1380,(R Z5146 u96 96),Z1380,Z1380⟩,⟨Z2235,Z5807,Z2235,Z2235⟩,⟨(R Z2996 u124 124),Z6953,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3385,(R Z7232 u88 88),(R u65 Z69 65)⟩,⟨Z959,Z4495,Z959,Z959⟩,⟨(R u93 Z1534 93),Z5335,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2498 49),Z6278,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z286,Z3619,(R Z7374 u104 104),Z286⟩,⟨Z1111,Z4772,Z1111,Z1111⟩,⟨(R Z1844 u34 34),Z5504,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R Z2675 u124 124),Z6683,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z459,Z3983,Z7581,Z459⟩,⟨Z1221,Z4892,Z1221,Z1221⟩,⟨(R u109 Z2122 109),Z5666,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2841,Z6834,Z2841,Z2841⟩⟩,⟨⟨Z671,Z4231,Z7730,Z671⟩,⟨Z1406,Z5193,Z1406,Z1406⟩,⟨(R u12 Z2255 12),Z5962,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u64 (R u60 Z3058 60) 64),Z7006,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3455,(R Z7269 u104 104),(R u65 Z117 65)⟩,⟨Z992,(R Z4546 u96 96),Z992,Z992⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5377,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u49 Z2524 49),(R Z6402 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z314,Z3691,Z7495,Z314⟩,⟨(R Z1144 u88 88),Z4799,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5542,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2749,(R Z6736 u88 88),Z2749,Z2749⟩⟩,⟨⟨(R Z506 u76 76),Z4031,(R Z7636 u88 88),(R Z506 u76 76)⟩,⟨Z1322,Z5079,Z1322,Z1322⟩,⟨(R u98 Z2173 98),(R Z5711 u96 96),(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨(R u64 Z2858 64),Z6864,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4318,(R Z7799 u104 104),(R Z747 u16 16)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5228,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u45 Z2298 45),Z6030,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7056 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨Z177,Z3501,Z7315,Z177⟩,⟨Z1008,Z4606,Z1008,Z1008⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5426,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u49 Z2577 49),(R Z6482 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3759,Z7516,(R u103 Z344 103)⟩,⟨Z1173,Z4824,Z1173,Z1173⟩,⟨(R u98 Z1968 98),Z5588,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2776,Z6770,Z2776,Z2776⟩⟩,⟨⟨Z551,(R Z4146 u96 96),(R Z7673 u88 88),Z551⟩,⟨Z1351,(R Z5116 u96 96),Z1351,Z1351⟩,⟨Z2207,(R Z5743 u96 96),Z2207,Z2207⟩,⟨(R Z2942 u125 125),Z6906,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R (R u80 (R Z829 u76 76) 80) u96 96),Z4362,Z7834,(R (R u80 (R Z829 u76 76) 80) u96 96)⟩,⟨(R u29 Z1468 29),(R Z5262 u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2330 45),Z6114,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R Z7111 u88 88),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41526 ok41526)
