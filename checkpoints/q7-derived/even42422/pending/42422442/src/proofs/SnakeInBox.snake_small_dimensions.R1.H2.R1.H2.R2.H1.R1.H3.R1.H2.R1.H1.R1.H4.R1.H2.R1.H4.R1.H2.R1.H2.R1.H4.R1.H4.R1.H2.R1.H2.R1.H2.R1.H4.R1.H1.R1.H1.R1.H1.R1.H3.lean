import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s36681 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1810621) (lf 129753513033766) (lf 57349)) (node (lf 6715326495144419672198) (lf 819749701120606252) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 134702322573461) (lf 819740900531290140) (lf 134702322573461) (lf 134702322573461)) (node (lf 118211661586583) (lf 107762542403652) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 11208351879) (lf 3309863) (lf 7969876236634862157862) (lf 11208351879)) (node (lf 855771350710796430) (lf 10939662412) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1548467) (lf 10603823134) (lf 1548467) (lf 1548467)) (node (lf 6510338079) (lf 1071941933398343700) (lf 6510338079) (lf 6510338079))) (node (node (lf 86321394720901) (lf 3490145) (lf 86321394720901) (lf 86321394720901)) (node (lf 128104984289445) (lf 774698308261478416) (lf 128104984289445) (lf 128104984289445)) (node (lf 12027736550504451858498) (lf 7379517379178834346028) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 6912794663) (lf 882806692436803640) (lf 6912794663) (lf 6912794663))) (node (node (lf 1220629) (lf 774708756306296856) (lf 1220629) (lf 1220629)) (node (lf 97318524510375) (lf 95667712540696) (lf 97318524510375) (lf 97318524510375)) (node (lf 16040730827) (lf 7379517383576880857140) (lf 16040730827) (lf 16040730827)) (node (lf 16577880275) (lf 129751768203276) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1138823) (lf 3178761) (lf 127555697705016) (lf 1138823)) (node (lf 48932092846089) (lf 107214061174830) (lf 48932092846089) (lf 48932092846089)) (node (lf 65424767508519) (lf 963856088607408156) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287332425) (lf 1071941932593037320) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 84122371432583) (lf 3424567) (lf 972891881875374148) (lf 84122371432583)) (node (lf 10773348927598900822020) (lf 786467) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4094009373) (lf 11544100908) (lf 4094009373) (lf 4094009373)) (node (lf 843811) (lf 11812167728) (lf 843811) (lf 843811))) (node (node (lf 96216999387275) (lf 3244399) (lf 96216999387275) (lf 96216999387275)) (node (lf 3020251147) (lf 79172353916944) (lf 3020251147) (lf 3020251147)) (node (lf 57729259987013) (lf 963864884029259820) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621353597059760200) (lf 1062958374113345606) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 83418980840616371656237060) (lf 783715955829489692) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 35737416622125) (lf 109961363914776) (lf 35737416622125) (lf 35737416622125)) (node (lf 1071978771065127054) (lf 12080382004) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16443662549) (lf 129751902421006) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 2483134469) (lf 3391763) (lf 130855172161606) (lf 2483134469)) (node (lf 972861642219094152) (lf 11677491246) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9076653869361651925158) (lf 774706003769131038) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761931) (lf 1044920335097200652) (lf 761931) (lf 761931))) (node (node (lf 7379382255801213173892) (lf 3178821) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8412526040113556504708) (lf 684626315713904656) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819226783) (lf 100066833203254) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 16509788278) (lf 1876069) (lf 1876069))) (node (node (lf 1187857) (lf 3309943) (lf 1187857) (lf 1187857)) (node (lf 90673421238059478307651620) (lf 7379400274593406222360) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912455614601) (lf 810743597954924590) (lf 114912455614601) (lf 114912455614601)) (node (lf 1071986469458493610) (lf 1108013062084804712) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 6641530511650192507012) (lf 819744752982736926) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 797232803100295312) (lf 6641539521041959993372) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 64327135043605) (lf 13422362688) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880279) (lf 127553281785876) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1105927) (lf 3522845) (lf 135255500439656) (lf 1105927)) (node (lf 10478164998020038606868) (lf 109964249595968) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12416639129) (lf 7822239229252087496734) (lf 12416639129) (lf 12416639129)) (node (lf 1728715) (lf 1044920335231418382) (lf 1728715) (lf 1728715))) (node (node (lf 42333143932939) (lf 3490125) (lf 42333143932939) (lf 42333143932939)) (node (lf 8486322024707362447522) (lf 711647913478176784) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1728707) (lf 6641611587432091074604) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 882796796832153638) (lf 15906676933) (lf 15906676933))) (node (node (lf 114910844559501) (lf 810737552788455440) (lf 114910844559501) (lf 114910844559501)) (node (lf 130303739076749) (lf 954855490180513816) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262142083443769480) (lf 900815590502498350) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943791) (lf 936856483759947784) (lf 16040943791) (lf 16040943791))) (node (node (lf 87421443301523) (lf 11275624524) (lf 87421443301523) (lf 87421443301523)) (node (lf 8929043885775664726162) (lf 7822194192156302082076) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002018649834406036) (lf 13422690376) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007273) (lf 972891878788366358) (lf 2007273) (lf 2007273))))) (node (node (node (node (lf 90119) (lf 3195139) (lf 108863462883376) (lf 90119)) (node (lf 7896026205551489900678) (lf 94568939356204) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 134702591025301) (lf 85768349941788) (lf 134702591025301) (lf 134702591025301)) (node (lf 8191327264458147414166) (lf 698140414741495816) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 13356032135) (lf 3391789) (lf 9076770953051996094502) (lf 13356032135)) (node (lf 8191210140077751713934) (lf 1597516) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564843) (lf 963857189192777758) (lf 1564843) (lf 1564843)) (node (lf 1826975) (lf 882790749182656534) (lf 1826975) (lf 1826975))) (node (node (lf 6346382602072256233604) (lf 3342691) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101716705222793) (lf 7379481334988652527632) (lf 101716705222793) (lf 101716705222793)) (node (lf 14430052551) (lf 819749697698054188) (lf 14430052551) (lf 14430052551)) (node (lf 15638257831) (lf 1071957876786708536) (lf 15638257831) (lf 15638257831))) (node (node (lf 46731190509587) (lf 819744752580083736) (lf 46731190509587) (lf 46731190509587)) (node (lf 131403519221927) (lf 810731502253277208) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027382927) (lf 98962489475124) (lf 14027382927) (lf 14027382927)) (node (lf 2007157) (lf 936849886958518284) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1204363) (lf 3293449) (lf 135252279214136) (lf 1204363)) (node (lf 10330573028832560988168) (lf 900827139535339566) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 93694038668630720082395158) (lf 10469900316) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12691760790363645214744) (lf 698139315498287116) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 110511187370119) (lf 3359035) (lf 1044949476047650886) (lf 110511187370119)) (node (lf 125905692598437) (lf 1335408) (lf 125905692598437) (lf 125905692598437)) (node (lf 12684992669) (lf 954858789789138990) (lf 12684992669) (lf 12684992669)) (node (lf 1925349) (lf 13154345028) (lf 1925349) (lf 1925349))) (node (node (lf 9731956871) (lf 3457393) (lf 9731956871) (lf 9731956871)) (node (lf 15772000427) (lf 7896107262643771342864) (lf 15772000427) (lf 15772000427)) (node (lf 57729259986953) (lf 954857685445673004) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257833) (lf 118761215713368) (lf 15638257833) (lf 15638257833))) (node (node (lf 99516339626131) (lf 89620667170844) (lf 99516339626131) (lf 99516339626131)) (node (lf 62126769446959) (lf 83570400526360) (lf 62126769446959) (lf 62126769446959)) (node (lf 1728595) (lf 12214337590) (lf 1728595) (lf 1728595)) (node (lf 16443547829) (lf 936849887092736014) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 4630814725) (lf 3162391) (lf 15570960488) (lf 4630814725)) (node (lf 972878684850651272) (lf 954862087988478004) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 9076653868811560468630) (lf 783713201681711134) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007711) (lf 1107970729880502284) (lf 1007711) (lf 1007711))) (node (node (lf 7379454317793767399556) (lf 3293509) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 10847144907794593103878) (lf 6420169578360718196752) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1441187619047702584) (lf 1376320) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258149) (lf 882795697320525860) (lf 7047258149) (lf 7047258149))) (node (node (lf 26939175837705) (lf 3219847) (lf 26939175837705) (lf 26939175837705)) (node (lf 90673421238059478307602444) (lf 85772107743256) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128107132035269) (lf 7822239238048180518958) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129722662957) (lf 76974940848136) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 7822230220957683957892) (lf 10603749406) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 97318457376912) (lf 7895918118056491204636) (lf 97318457376912) (lf 97318457376912)) (node (lf 102762974726248130400518164) (lf 14227767360) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577650871) (lf 135249863294996) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 4764803079) (lf 3473695) (lf 7969741127546529169444) (lf 4764803079)) (node (lf 121506572181645) (lf 10939662400) (lf 121506572181645) (lf 121506572181645)) (node (lf 12416524441) (lf 86866519392286) (lf 12416524441) (lf 12416524441)) (node (lf 1810525) (lf 698140415546802196) (lf 1810525) (lf 1810525))) (node (node (lf 42333143965709) (lf 3359063) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318121824421) (lf 92368640933904) (lf 97318121824421) (lf 97318121824421)) (node (lf 97926681079912863791333380) (lf 783720898263105580) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 1044926383417786406) (lf 15369543845) (lf 15369543845))) (node (node (lf 7674638247921714299016) (lf 107212048007184) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 8707709976289488486540) (lf 6641602569237720039448) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5167996939) (lf 95665028431918) (lf 5167996939) (lf 5167996939)) (node (lf 62129856946225) (lf 78074720927756) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 100615985504407) (lf 11275624560) (lf 100615985504407) (lf 100615985504407)) (node (lf 64324987412517) (lf 6715398554930970476572) (lf 64324987412517) (lf 64324987412517)) (node (lf 1761367) (lf 117654187327564) (lf 1761367) (lf 1761367)) (node (lf 16443580601) (lf 108862657576996) (lf 16443580601) (lf 16443580601))))) (node (node (node (node (lf 155659) (lf 3285391) (lf 129754184122416) (lf 155659)) (node (lf 31337759301653) (lf 94568939651116) (lf 31337759301653) (lf 31337759301653)) (node (lf 6936804533563976614036) (lf 109961632350236) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798001593970114710) (lf 792718755695558664) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 40133315338247) (lf 3178801) (lf 9002983982254581809200) (lf 40133315338247)) (node (lf 1368227) (lf 14227767363) (lf 1368227) (lf 1368227)) (node (lf 1400987) (lf 783720904437121068) (lf 1400987) (lf 1400987)) (node (lf 193520556818524) (lf 1044920335768289302) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 774704907278172292) (lf 3260777) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 6789194545579406164104) (lf 95667175669776) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 118210990497927) (lf 954857684640202796) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781959) (lf 972885282054144068) (lf 16577781959) (lf 16577781959))) (node (node (lf 46732801155093) (lf 89620399128600) (lf 46732801155093) (lf 46732801155093)) (node (lf 131404458745999) (lf 100065759117336) (lf 131404458745999) (lf 131404458745999)) (node (lf 13624729743) (lf 954862082686812212) (lf 13624729743) (lf 13624729743)) (node (lf 1675403390463279156) (lf 91268994875406) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 1597587) (lf 3244301) (lf 127556503011396) (lf 1597587)) (node (lf 119307280507029) (lf 107214061273134) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015777091751) (lf 92369580851230) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564384969) (lf 747682759690207244) (lf 14564384969) (lf 14564384969))) (node (node (lf 92919001325701) (lf 3350935) (lf 92919001325701) (lf 92919001325701)) (node (lf 99517413499013) (lf 5829855753602429288464) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592311) (lf 11678318638) (lf 4362592311) (lf 4362592311)) (node (lf 1925351) (lf 14496784472) (lf 1925351) (lf 1925351))) (node (node (lf 96217938911371) (lf 3195253) (lf 96217938911371) (lf 96217938911371)) (node (lf 1417261) (lf 9664299024) (lf 1417261) (lf 1417261)) (node (lf 57730333745161) (lf 117659287601196) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638012073) (lf 134154378502260) (lf 15638012073) (lf 15638012073))) (node (node (lf 117108525703317) (lf 954870333855924252) (lf 117108525703317) (lf 117108525703317)) (node (lf 62125695672337) (lf 116558433779736) (lf 62125695672337) (lf 62125695672337)) (node (lf 14295916691) (lf 12214435894) (lf 14295916691) (lf 14295916691)) (node (lf 65428660084791) (lf 90169885884436) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 13221568645) (lf 3424537) (lf 16510484598) (lf 13221568645)) (node (lf 221203) (lf 12080144436) (lf 221203) (lf 221203)) (node (lf 35737953558553) (lf 95668115193886) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825608356753915930) (lf 738675560569667598) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 11476770955) (lf 3227975) (lf 11476770955) (lf 11476770955)) (node (lf 96218610196615) (lf 85771570872336) (lf 96218610196615) (lf 96218610196615)) (node (lf 1597507) (lf 116559507521612) (lf 1597507) (lf 1597507)) (node (lf 7852564549) (lf 1044925283906158628) (lf 7852564549) (lf 7852564549))) (node (node (lf 79724190736521) (lf 734170311808974864) (lf 79724190736521) (lf 79724190736521)) (node (lf 130303739125925) (lf 7822131139562495524888) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595131529) (lf 100067235512366) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726061) (lf 101164197019656) (lf 15906726061) (lf 15906726061))) (node (node (lf 47830433718291) (lf 95668787241006) (lf 47830433718291) (lf 47830433718291)) (node (lf 7717953587) (lf 92369446502428) (lf 7717953587) (lf 7717953587)) (node (lf 121510599237829) (lf 7516979264) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577896681) (lf 13959872534) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 2617434119) (lf 3227941) (lf 8707836070477622345764) (lf 2617434119)) (node (lf 990895282651873420) (lf 1597504) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 499755) (lf 86868935311390) (lf 499755) (lf 499755)) (node (lf 6241820749) (lf 792718756500865044) (lf 6241820749) (lf 6241820749))) (node (node (lf 42334217674757) (lf 3293529) (lf 42334217674757) (lf 42334217674757)) (node (lf 101716705222823) (lf 11275468816) (lf 101716705222823) (lf 101716705222823)) (node (lf 117111478853765) (lf 95669054717996) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986815079) (lf 1107976778201088038) (lf 7986815079) (lf 7986815079))) (node (node (lf 1543675923) (lf 89619862257680) (lf 1543675923) (lf 1543675923)) (node (lf 26941189316623) (lf 7822194189957278826520) (lf 26941189316623) (lf 26941189316623)) (node (lf 42336231399437) (lf 954858786031042606) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657386792527921200) (lf 91268860657676) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 118209782161559) (lf 1376323) (lf 118209782161559) (lf 118209782161559)) (node (lf 64325255864341) (lf 783712104586002460) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426780905495) (lf 917580) (lf 65426780905495) (lf 65426780905495)) (node (lf 1777849) (lf 134151425392676) (lf 1777849) (lf 1777849))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 107764488110136) (lf 1138821)) (node (lf 48932092846103) (lf 13087637548) (lf 48932092846103) (lf 48932092846103)) (node (lf 9002857884217955877012) (lf 85769423781916) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106603545) (lf 114359612276744) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 9740205138888510980100) (lf 3391797) (lf 8707836081472738623544) (lf 9740205138888510980100)) (node (lf 55528894341157) (lf 14362632278) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362575917) (lf 94569274900524) (lf 4362575917) (lf 4362575917)) (node (lf 942181) (lf 11006861348) (lf 942181) (lf 942181))) (node (node (lf 81604190059559036492267526) (lf 3195245) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8560118009301034123400) (lf 819734301314039824) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 127008023044231) (lf 900814488574951468) (lf 127008023044231) (lf 127008023044231)) (node (lf 1908841) (lf 1098986071620747332) (lf 1908841) (lf 1908841))) (node (node (lf 83417800140907063963435012) (lf 734173611149213724) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8781505959783715651726) (lf 83570400428056) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071978771065159878) (lf 116560312827956) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1675403389523623988) (lf 108861181181966) (lf 1675403389523623988) (lf 1675403389523623988)))) (node (node (node (lf 1409359877) (lf 3244303) (lf 13960265798) (lf 1409359877)) (node (lf 119307280490633) (lf 95665028358190) (lf 119307280490633) (lf 119307280490633)) (node (lf 135801968418967) (lf 774706001621647390) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311307448473) (lf 882790748511567884) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 110511187435657) (lf 3473729) (lf 110511187435657) (lf 110511187435657)) (node (lf 6641602578041397330052) (lf 684626312492679184) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228309023) (lf 98967321575476) (lf 4228309023) (lf 4228309023)) (node (lf 1990891) (lf 15973179502) (lf 1990891) (lf 1990891))) (node (node (lf 10671480967) (lf 3162487) (lf 10671480967) (lf 10671480967)) (node (lf 59926672416805) (lf 9664593936) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595147973) (lf 810743594733699118) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 1108004265991782488) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516339626117) (lf 13087506460) (lf 99516339626117) (lf 99516339626117)) (node (lf 97318524526761) (lf 10201333784) (lf 97318524526761) (lf 97318524526761)) (node (lf 1744981) (lf 12214599734) (lf 1744981) (lf 1744981)) (node (lf 1684411689229533238) (lf 107762072190996) (lf 1684411689229533238) (lf 1684411689229533238)))) (node (node (node (lf 11074183301) (lf 3391773) (lf 134154915053656) (lf 11074183301)) (node (lf 1269899) (lf 107214598307894) (lf 1269899) (lf 1269899)) (node (lf 101717107974297) (lf 7822230222052832739358) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810587) (lf 882790748645785614) (lf 1810587) (lf 1810587))) (node (node (lf 7453250302387237781643) (lf 3457353) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 100617059360903) (lf 6641539514444890226704) (lf 100617059360903) (lf 100617059360903)) (node (lf 680003) (lf 14362673238) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 1098968477287219236) (lf 16443580645) (lf 16443580645))) (node (node (lf 114908697059465) (lf 107213659176976) (lf 114908697059465) (lf 114908697059465)) (node (lf 130304007577765) (lf 86871619387416) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107668906121) (lf 963865983540789294) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129856929839) (lf 118756383326216) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 30238650327059) (lf 11275624512) (lf 30238650327059) (lf 30238650327059)) (node (lf 12148170899) (lf 6641602571436743295004) (lf 12148170899) (lf 12148170899)) (node (lf 121510330671253) (lf 13422395464) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023641) (lf 135249997512726) (lf 2023641) (lf 2023641)))) (node (node (node (lf 10134560903) (lf 3162407) (lf 6789194543922755797030) (lf 10134560903)) (node (lf 10551960965571011592206) (lf 13423370312) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 516123) (lf 954849988058906654) (lf 516123) (lf 516123)) (node (lf 14832803997) (lf 114359612375060) (lf 14832803997) (lf 14832803997))) (node (node (lf 81000834017453136196747268) (lf 3375457) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 128105521160359) (lf 774698305040252944) (lf 128105521160359) (lf 128105521160359)) (node (lf 1026930679425286276) (lf 7822230229749414133804) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927751) (lf 972874286937866288) (lf 7449927751) (lf 7449927751))) (node (node (lf 14161191059) (lf 13087408144) (lf 14161191059) (lf 14161191059)) (node (lf 61026049810471) (lf 94568200896536) (lf 61026049810471) (lf 61026049810471)) (node (lf 12249124496039062568972) (lf 95665028595758) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 111830139851395719213236274) (lf 108861046964236) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 100615985488007) (lf 783720897659125804) (lf 100615985488007) (lf 100615985488007)) (node (lf 93091568025198314593337364) (lf 810733701276532764) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748167) (lf 14362083414) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007277) (lf 107763280150566) (lf 2007277) (lf 2007277)))))) (node (node (node (node (node (lf 90117) (lf 134156258083004) (lf 135251071254566) (lf 90117)) (node (lf 7895918115861830975622) (lf 94568939257900) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103916265447589) (lf 100066027552796) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804116164759) (lf 698134917183275016) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 13355835527) (lf 3326247) (lf 972891879862108198) (lf 13355835527)) (node (lf 999886538786652302) (lf 622627) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1548459) (lf 954849989938020382) (lf 1548459) (lf 1548459)) (node (lf 6376054815) (lf 738675561106538518) (lf 6376054815) (lf 6376054815))) (node (node (lf 95117487743109) (lf 3514795) (lf 95117487743109) (lf 95117487743109)) (node (lf 101716168319113) (lf 94567664025616) (lf 101716168319113) (lf 101716168319113)) (node (lf 12027664485213765386246) (lf 819749695282135084) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040927463) (lf 891813891691561016) (lf 16040927463) (lf 16040927463))) (node (node (lf 15944596496403) (lf 783715955561054232) (lf 15944596496403) (lf 15944596496403)) (node (lf 131403519221931) (lf 7379508360984463310872) (lf 131403519221931) (lf 131403519221931)) (node (lf 14027415695) (lf 819754095744565300) (lf 14027415695) (lf 14027415695)) (node (lf 16577880243) (lf 134149814779916) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1204359) (lf 3211529) (lf 129754720993336) (lf 1204359)) (node (lf 10330428896601853558792) (lf 900815587817930787) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 65424767508503) (lf 963856089681149980) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287332377) (lf 1098963530357309448) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 92918464454791) (lf 3178809) (lf 1044949475913433156) (lf 92918464454791)) (node (lf 88255274414894044026257412) (lf 1335392) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12685058221) (lf 819750800967778350) (lf 12685058221) (lf 12685058221)) (node (lf 942147) (lf 12349300792) (lf 942147) (lf 942147))) (node (node (lf 9731956875) (lf 3285391) (lf 9731956875) (lf 9731956875)) (node (lf 90068884478223274941366282) (lf 9664200720) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 40136939708425) (lf 94564443062316) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621357445551800392) (lf 1071965573368102982) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 86321931657363) (lf 878297595318222876) (lf 86321931657363) (lf 86321931657363)) (node (lf 26941189365777) (lf 954846689524023320) (lf 26941189365777) (lf 26941189365777)) (node (lf 1071978770662473870) (lf 12080513076) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 2007269) (lf 130851414065166) (lf 2007269) (lf 2007269)))) (node (node (node (lf 4630618117) (lf 3178773) (lf 134153707094086) (lf 4630618117)) (node (lf 972878684850667668) (lf 13087653934) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 9076653869361651925142) (lf 774706004842872862) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1007709) (lf 1062934733606715404) (lf 1007709) (lf 1007709))) (node (node (lf 7379454313395251101828) (lf 3195205) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1368103) (lf 83572547584016) (lf 1368103) (lf 1368103)) (node (lf 105015575691422) (lf 100066833334326) (lf 105015575691422) (lf 105015575691422)) (node (lf 7315726437) (lf 747687708499165220) (lf 7315726437) (lf 7315726437))) (node (node (lf 9346855575561) (lf 3342711) (lf 9346855575561) (lf 9346855575561)) (node (lf 90673421184014633310388236) (lf 702645109854011416) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 128107668906183) (lf 98967723868206) (lf 128107668906183) (lf 128107668906183)) (node (lf 1941613) (lf 1071986464089030764) (lf 1941613) (lf 1941613))) (node (node (lf 7822122132367603810436) (lf 89620801388574) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 97318457409704) (lf 711654507326717980) (lf 97318457409704) (lf 97318457409704)) (node (lf 102762974726248130400632900) (lf 116553870311488) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880247) (lf 129752305074196) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1006706695) (lf 3359007) (lf 135255768875116) (lf 1006706695)) (node (lf 10478164998020038606860) (lf 10939367488) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 101716973658265) (lf 819742000042917918) (lf 101716973658265) (lf 101716973658265)) (node (lf 1728667) (lf 1062934733740933134) (lf 1728667) (lf 1728667))) (node (node (lf 42334217674763) (lf 3539277) (lf 42334217674763) (lf 42334217674763)) (node (lf 8486285992611741450374) (lf 86871082516496) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1613893) (lf 6715398563727063498796) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 891803996086911014) (lf 15906676901) (lf 15906676901))) (node (node (lf 114910844559497) (lf 819744752043212816) (lf 114910844559497) (lf 114910844559497)) (node (lf 6936768500368374268044) (lf 92369178066968) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8560262142083443753096) (lf 109962840309806) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911023) (lf 936857583271591944) (lf 16040911023) (lf 16040911023))) (node (node (lf 100615582834835) (lf 116561320149076) (lf 100615582834835) (lf 100615582834835)) (node (lf 1482805) (lf 774704904257503260) (lf 1482805) (lf 1482805)) (node (lf 9002984002601856041108) (lf 963886874261880908) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007257) (lf 91270471270436) (lf 2007257) (lf 2007257))))) (node (node (node (node (lf 155655) (lf 3219847) (lf 13960085552) (lf 155655)) (node (lf 7896026205551422750854) (lf 107213927055404) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 103915996881045) (lf 10469507100) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061571222) (lf 10402988040) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 7305658333200028598407) (lf 3457325) (lf 7969822198936891752496) (lf 7305658333200028598407)) (node (lf 303139) (lf 963886881576763476) (lf 303139) (lf 303139)) (node (lf 1564827) (lf 117658348077086) (lf 1564827) (lf 1564827)) (node (lf 1585320401457348696) (lf 891797948437413910) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 702640716170477700) (lf 3178857) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 128105521225897) (lf 7822203192758487072784) (lf 128105521225897) (lf 128105521225897)) (node (lf 15503794375) (lf 100067101294636) (lf 15503794375) (lf 15503794375)) (node (lf 16577847527) (lf 1107986671658254392) (lf 16577847527) (lf 16577847527))) (node (node (lf 46732801122323) (lf 89620398735384) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015240155279) (lf 98966247473176) (lf 105015240155279) (lf 105015240155279)) (node (lf 16040845521) (lf 12080119860) (lf 16040845521) (lf 16040845521)) (node (lf 64329148440629) (lf 81373390077966) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 1335435) (lf 3326217) (lf 108864805060676) (lf 1335435)) (node (lf 10330573028832560971784) (lf 95662612267043) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 93696104730989123407855638) (lf 774711505488019486) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441764553) (lf 698140415009931276) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 110512261111943) (lf 3391803) (lf 9003074076237361938520) (lf 110512261111943)) (node (lf 99517145063557) (lf 917571) (lf 99517145063557) (lf 99517145063557)) (node (lf 1548461) (lf 963865989043896366) (lf 1548461) (lf 1548461)) (node (lf 1990885) (lf 13288824902) (lf 1990885) (lf 1990885))) (node (node (lf 96217938927759) (lf 3482023) (lf 96217938927759) (lf 96217938927759)) (node (lf 11745452171) (lf 900799097828081680) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745221) (lf 954857686519414828) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241481) (lf 127557308735592) (lf 15638241481) (lf 15638241481))) (node (node (lf 117108525670547) (lf 89620667269148) (lf 117108525670547) (lf 117108525670547)) (node (lf 62125695688721) (lf 10201169944) (lf 62125695688721) (lf 62125695688721)) (node (lf 5839167571) (lf 109963377180726) (lf 5839167571) (lf 5839167571)) (node (lf 16443416757) (lf 7969822180245194080270) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 9463472261) (lf 3211543) (lf 15839395948) (lf 9463472261)) (node (lf 1269787) (lf 98966986162228) (lf 1269787) (lf 1269787)) (node (lf 1515577) (lf 7822203200455068467230) (lf 1515577) (lf 1515577)) (node (lf 778267) (lf 698139315632504846) (lf 778267) (lf 778267))) (node (node (lf 1138699) (lf 3342661) (lf 1138699) (lf 1138699)) (node (lf 10847144912192639614982) (lf 6641530507245635469328) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1441187619047702576) (lf 109962437689416) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852630117) (lf 891802896575283236) (lf 7852630117) (lf 7852630117))) (node (node (lf 1225005488064806924) (lf 3416479) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 97318390292645) (lf 6346391613663047041048) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455598217) (lf 7896026214343152943150) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129722466349) (lf 78074452492296) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7822230220957885309060) (lf 13087522846) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 97318323159184) (lf 711654510547943452) (lf 97318323159184) (lf 97318323159184)) (node (lf 119311307530437) (lf 117654187327552) (lf 119311307530437) (lf 119311307530437)) (node (lf 135805189939383) (lf 96767089967126) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1543626759) (lf 3522847) (lf 7969786163542802956324) (lf 1543626759)) (node (lf 846763051944411276) (lf 524323) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 833265998702641304) (lf 954849988058808350) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6510321749) (lf 10403086356) (lf 6510321749) (lf 6510321749))) (node (node (lf 42334217707533) (lf 3424599) (lf 42334217707533) (lf 42334217707533)) (node (lf 101716168335525) (lf 900812294115098640) (lf 101716168335525) (lf 101716168335525)) (node (lf 97926681115941660810297348) (lf 7822203208151649861676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041038983332) (lf 1062940781927301158) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 936845489248256140) (lf 954870333050617872) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 8707709974640019669132) (lf 6715389545532692463640) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1925323) (lf 11677564974) (lf 1925323) (lf 1925323)) (node (lf 62129856913457) (lf 81373255860236) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 118208171548823) (lf 13087604848) (lf 118208171548823) (lf 118208171548823)) (node (lf 33538930286629) (lf 783712101364776988) (lf 33538930286629) (lf 33538930286629)) (node (lf 65426915254343) (lf 117655261069388) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443449529) (lf 13959987236) (lf 16443449529) (lf 16443449529))))) (node (node (node (node (lf 548883) (lf 3318163) (lf 130853695766576) (lf 548883)) (node (lf 48929945346069) (lf 107213927350316) (lf 48929945346069) (lf 48929945346069)) (node (lf 9002857885867424759972) (lf 954848888547278876) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777753) (lf 828747552714588168) (lf 1777753) (lf 1777753))) (node (node (lf 40133852274697) (lf 3211569) (lf 9076770958549554233392) (lf 40133852274697)) (node (lf 1400995) (lf 14228676692) (lf 1400995) (lf 1400995)) (node (lf 855787295240175770) (lf 810742502201393196) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 193520556818520) (lf 1071941933532561430) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 774704907479523460) (lf 3309929) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8560118009301034123428) (lf 7822230214356251344912) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15503909063) (lf 963864884029161516) (lf 15503909063) (lf 15503909063)) (node (lf 16577781927) (lf 1044942876092203076) (lf 16577781927) (lf 16577781927))) (node (node (lf 29139004465157) (lf 10939990040) (lf 29139004465157) (lf 29139004465157)) (node (lf 7010555477762724118670) (lf 900803493190172696) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14966907023) (lf 98963563315252) (lf 14966907023) (lf 14966907023)) (node (lf 1675403390463148084) (lf 96766553096206) (lf 1675403390463148084) (lf 1675403390463148084)))) (node (node (node (lf 7158066364012550996100) (lf 3293453) (lf 129755526299716) (lf 7158066364012550996100)) (node (lf 101715094462601) (lf 95668451147822) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107859607) (lf 11275583518) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441666201) (lf 792718755963994124) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 110511187370117) (lf 3375425) (lf 110511187370117) (lf 110511187370117)) (node (lf 125906229502117) (lf 756688309945827344) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592303) (lf 900818892795478068) (lf 4362592303) (lf 4362592303)) (node (lf 1990887) (lf 14496522328) (lf 1990887) (lf 1990887))) (node (node (lf 10671480971) (lf 3277173) (lf 10671480971) (lf 10671480971)) (node (lf 26941055131661) (lf 116557896908816) (lf 26941055131661) (lf 26941055131661)) (node (lf 12101460469257547055112) (lf 94565516967980) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1049465172316979368) (lf 135253890130038) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 99516071190661) (lf 89620667564060) (lf 99516071190661) (lf 99516071190661)) (node (lf 62126769446929) (lf 963853889584152600) (lf 62126769446929) (lf 62126769446929)) (node (lf 16309215443) (lf 116560447045686) (lf 16309215443) (lf 16309215443)) (node (lf 65427854778423) (lf 91269397528596) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 10000375941) (lf 3490073) (lf 127557845188696) (lf 10000375941)) (node (lf 1286299) (lf 13087703092) (lf 1286299) (lf 1286299)) (node (lf 35737953542169) (lf 810734798640676894) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827037) (lf 747682759824424974) (lf 1827037) (lf 1827037))) (node (node (lf 13624254603) (lf 3260743) (lf 13624254603) (lf 13624254603)) (node (lf 100616656707719) (lf 756691608480759824) (lf 100616656707719) (lf 100616656707719)) (node (lf 565315) (lf 1376332) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 1062939682415673380) (lf 7852564517) (lf 7852564517))) (node (node (lf 97316511015053) (lf 878285499884830736) (lf 97316511015053) (lf 97316511015053)) (node (lf 130303739125901) (lf 7895918115857467949080) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668971721) (lf 900815587818078254) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906676909) (lf 107761266884616) (lf 15906676909) (lf 15906676909))) (node (node (lf 30238650343447) (lf 98967322124340) (lf 30238650343447) (lf 30238650343447)) (node (lf 7717969971) (lf 92369446633500) (lf 7717969971) (lf 7717969971)) (node (lf 121510599237781) (lf 786496) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577896665) (lf 118757322850326) (lf 16577896665) (lf 16577896665)))) (node (node (node (lf 4764917767) (lf 3260709) (lf 8781623046772594769956) (lf 4764917767)) (node (lf 8117414155484147122316) (lf 109964249628744) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 499739) (lf 10603724830) (lf 499739) (lf 499739)) (node (lf 6241820701) (lf 828747553519894548) (lf 6241820701) (lf 6241820701))) (node (node (lf 42334217805837) (lf 3359067) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318121824393) (lf 6420241635954756255760) (lf 97318121824393) (lf 97318121824393)) (node (lf 125907571875973) (lf 810742495222071340) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274567) (lf 882802294390292528) (lf 7047274567) (lf 7047274567))) (node (node (lf 82814444134824463330082835) (lf 9663963152) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 61026184060967) (lf 7895981166252251250712) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928551661581) (lf 116559910174766) (lf 59928551661581) (lf 59928551661581)) (node (lf 1990771) (lf 96766418878476) (lf 1990771) (lf 1990771))) (node (node (lf 100615985488019) (lf 1597608) (lf 100615985488019) (lf 100615985488019)) (node (lf 64325524299813) (lf 95667980976156) (lf 64325524299813) (lf 64325524299813)) (node (lf 103367511432038939215151174) (lf 117661971955796) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 15638143161) (lf 135250937036836) (lf 15638143161) (lf 15638143161))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 108863999754296) (lf 1204357)) (node (lf 31337759285257) (lf 810743601377476654) (lf 31337759285257) (lf 31337759285257)) (node (lf 9002857885867424645268) (lf 10469605404) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348809) (lf 972862740790706184) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 9740205143286557491204) (lf 3424565) (lf 8781623057767711047736) (lf 9740205143286557491204)) (node (lf 10773132750418740527108) (lf 14362001475) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4362575901) (lf 963864889532268588) (lf 4362575901) (lf 4362575901)) (node (lf 827459) (lf 11141341222) (lf 827459) (lf 827459))) (node (node (lf 9961448974183116652550) (lf 3244397) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8560118009301034107016) (lf 100065222246416) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8486466154191170060422) (lf 900814490990870572) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282160193960349040712) (lf 114362498113606) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 83418980732527781374738436) (lf 92369916755996) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8781505959783715618958) (lf 10201071640) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 999913480043151502) (lf 963869282746941492) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 2007283) (lf 13959806990) (lf 2007283) (lf 2007283)))) (node (node (node (lf 2483101701) (lf 3408145) (lf 118760544075846) (lf 2483101701)) (node (lf 119309428007061) (lf 107214061568046) (lf 119309428007061) (lf 119309428007061)) (node (lf 105015642742935) (lf 774706002426953758) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564368537) (lf 891797947766325260) (lf 14564368537) (lf 14564368537))) (node (node (lf 110512261177481) (lf 3506497) (lf 110512261177481) (lf 110512261177481)) (node (lf 8412526040113757855906) (lf 7379382255796850196496) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228243487) (lf 98967321706548) (lf 4228243487) (lf 4228243487)) (node (lf 1925315) (lf 16375570548) (lf 1925315) (lf 1925315))) (node (node (lf 11745222791) (lf 3211639) (lf 11745222791) (lf 11745222791)) (node (lf 59926672416781) (lf 5829873772398985314328) (lf 59926672416781) (lf 59926672416781)) (node (lf 110514274869385) (lf 810743595539005486) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726091) (lf 1062977065811017832) (lf 15906726091) (lf 15906726091))) (node (node (lf 117108525670533) (lf 92369916772382) (lf 117108525670533) (lf 117108525670533)) (node (lf 97318524526737) (lf 10201464856) (lf 97318524526737) (lf 97318524526737)) (node (lf 64327403610181) (lf 12214730806) (lf 64327403610181) (lf 64327403610181)) (node (lf 13798700558169410289718) (lf 108861583835156) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 13221666949) (lf 3440925) (lf 135254426697816) (lf 13221666949)) (node (lf 1286173) (lf 12215148598) (lf 1286173) (lf 1286173)) (node (lf 12416639157) (lf 7896017198347805163550) (lf 12416639157) (lf 12416639157)) (node (lf 1827027) (lf 891797947900542990) (lf 1827027) (lf 1827027))) (node (node (lf 1155085) (lf 3391821) (lf 1155085) (lf 1155085)) (node (lf 127005875364007) (lf 711647910256951312) (lf 127005875364007) (lf 127005875364007)) (node (lf 1614019) (lf 11275206752) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 1107975678689460260) (lf 15638241477) (lf 15638241477))) (node (node (lf 114910844559503) (lf 774708755769425936) (lf 114910844559503) (lf 114910844559503)) (node (lf 103915728511117) (lf 810740302104395800) (lf 103915728511117) (lf 103915728511117)) (node (lf 8560262142083443769540) (lf 95663954591790) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129856897071) (lf 127552476479496) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 47830836371475) (lf 13087604800) (lf 47830836371475) (lf 47830836371475)) (node (lf 16308936883) (lf 6715389547731715719196) (lf 16308936883) (lf 16308936883)) (node (lf 134704470204565) (lf 116561655005256) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023609) (lf 6494001593950499291158) (lf 2023609) (lf 2023609)))) (node (node (node (lf 11208302727) (lf 3211559) (lf 7969786164642314584102) (lf 11208302727)) (node (lf 10551960982613777399830) (lf 116561319460940) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1007679) (lf 963857187447865374) (lf 1007679) (lf 1007679)) (node (lf 1810589) (lf 972862741596012564) (lf 1810589) (lf 1810589))) (node (node (lf 86321394720907) (lf 3408225) (lf 86321394720907) (lf 86321394720907)) (node (lf 128104447402121) (lf 7379472327789397770256) (lf 128104447402121) (lf 128104447402121)) (node (lf 8412670170696942895236) (lf 810742498443296812) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 1044931880975925296) (lf 7449927719) (lf 7449927719))) (node (node (lf 12013723795) (lf 734172511369134104) (lf 12013723795) (lf 12013723795)) (node (lf 34637770711055) (lf 6641611576436974796824) (lf 34637770711055) (lf 34637770711055)) (node (lf 12249124504285601153036) (lf 11677728814) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577896691) (lf 13959790604) (lf 16577896691) (lf 16577896691))) (node (node (lf 118208171532423) (lf 878297596391964716) (lf 118208171532423) (lf 118208171532423)) (node (lf 101716973740197) (lf 810733702350274588) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110881991) (lf 14362214486) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007261) (lf 108862791794726) (lf 2007261) (lf 2007261)))))) (node (node (node (node (node (lf 155653) (lf 3162371) (lf 101166881374256) (lf 155653)) (node (lf 7896026205551489900690) (lf 900814494413422636) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 101716973625493) (lf 85767007764508) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116066455) (lf 698136016694919176) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 11208417415) (lf 3162411) (lf 8707836071577133973542) (lf 11208417415)) (node (lf 999903581552459926) (lf 1335372) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1548443) (lf 116558836432926) (lf 1548443) (lf 1548443)) (node (lf 1827031) (lf 747682760361295894) (lf 1827031) (lf 1827031))) (node (node (lf 95118293082253) (lf 3539297) (lf 95118293082253) (lf 95118293082253)) (node (lf 128105521160357) (lf 6715398548333900709904) (lf 128105521160357) (lf 128105521160357)) (node (lf 12027736542807803314182) (lf 7896026213243641315372) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577798375) (lf 114361558589496) (lf 16577798375) (lf 16577798375))) (node (node (lf 46730922074131) (lf 810737553325326360) (lf 46730922074131) (lf 46730922074131)) (node (lf 105015240155303) (lf 7822230218754297856024) (lf 105015240155303) (lf 105015240155303)) (node (lf 14966988999) (lf 100067638165556) (lf 14966988999) (lf 14966988999)) (node (lf 16309182643) (lf 135249326424076) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1335431) (lf 3227913) (lf 130854232637496) (lf 1335431)) (node (lf 10330573011789929414664) (lf 900815593925050414) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 30239992635415) (lf 117658213859356) (lf 30239992635415) (lf 30239992635415)) (node (lf 48933972287513) (lf 1107970729612066824) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 110510650499207) (lf 3211577) (lf 8707836088069808390212) (lf 110510650499207)) (node (lf 99517413531813) (lf 786499) (lf 99517413531813) (lf 99517413531813)) (node (lf 12685058205) (lf 95668786429998) (lf 12685058205) (lf 12685058205)) (node (lf 106994141370981130044981282) (lf 12349038648) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 87420906365063) (lf 3309935) (lf 87420906365063) (lf 87420906365063)) (node (lf 11745468587) (lf 900799095412162576) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745223) (lf 94565516804140) (lf 57730333745223) (lf 57730333745223)) (node (lf 1621357445551784008) (lf 1098987171132375110) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 99516071190675) (lf 810737553593761820) (lf 99516071190675) (lf 99516071190675)) (node (lf 62125695688749) (lf 963853888912982040) (lf 62125695688749) (lf 62125695688749)) (node (lf 14027399313) (lf 954863182198341686) (lf 14027399313) (lf 14027399313)) (node (lf 2007253) (lf 135249460641806) (lf 2007253) (lf 2007253)))) (node (node (node (lf 2483200005) (lf 3195157) (lf 135253218738246) (lf 2483200005)) (node (lf 7969822186296669536392) (lf 819754099167117364) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9076626847213796245654) (lf 94568603549726) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778323) (lf 1071941932861472780) (lf 778323) (lf 778323))) (node (node (lf 7379454317793297612932) (lf 3227973) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 10846928735012479320070) (lf 5829873768000938803216) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 11806208975238779568176) (lf 12215189558) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852597349) (lf 792723704772952100) (lf 7852597349) (lf 7852597349))) (node (node (lf 26939175854093) (lf 3449251) (lf 26939175854093) (lf 26939175854093)) (node (lf 90673421238059478307651596) (lf 7895909108658213191704) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128106595147913) (lf 819750793988456494) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129722712141) (lf 1099008061853302892) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 7822230220957885309074) (lf 89620801486878) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 797232803100295312) (lf 711654508132024348) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 102762089264516544363790356) (lf 6443073600) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577781975) (lf 130851816718356) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1543577607) (lf 3408159) (lf 135255903092846) (lf 1543577607)) (node (lf 85837127663780156267462668) (lf 10939531328) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12416622761) (lf 819742001116659742) (lf 12416622761) (lf 12416622761)) (node (lf 1663131) (lf 1071941932995690510) (lf 1663131) (lf 1663131))) (node (node (lf 42332338626565) (lf 3391829) (lf 42332338626565) (lf 42332338626565)) (node (lf 8486322021408760414342) (lf 774711504548495376) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 46734412161093) (lf 783720897457799212) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 114360350629926) (lf 16443547845) (lf 16443547845))) (node (node (lf 792713258540826760) (lf 89619861864464) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 8707709976289488486564) (lf 92369178198040) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1663051) (lf 954858784151928878) (lf 1663051) (lf 1663051)) (node (lf 131407344877742) (lf 8560181037701221892104) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118207768879251) (lf 11275624544) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339638579237) (lf 774704905331245084) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002017000365523092) (lf 116554675683404) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007225) (lf 96768029491236) (lf 2007225) (lf 2007225))))) (node (node (node (node (lf 286727) (lf 3227907) (lf 118759067680816) (lf 286727)) (node (lf 1253401) (lf 954857684640038947) (lf 1253401) (lf 1253401)) (node (lf 134702859460757) (lf 7822320292945868685340) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076770979996205891734) (lf 738675560167014408) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 1122313) (lf 3506477) (lf 9076626843361478115376) (lf 1122313)) (node (lf 319523) (lf 116561319559252) (lf 319523) (lf 319523)) (node (lf 1466539) (lf 10603986974) (lf 1466539) (lf 1466539)) (node (lf 1585320401457348696) (lf 114359612391446) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 774698310208405636) (lf 3211625) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 128104984289417) (lf 7895990169053459496976) (lf 128104984289417) (lf 128104984289417)) (node (lf 13490512007) (lf 900814488306450476) (lf 13490512007) (lf 13490512007)) (node (lf 16040911047) (lf 891820488761327684) (lf 16040911047) (lf 16040911047))) (node (node (lf 29139004497941) (lf 954852741401444376) (lf 29139004497941) (lf 29139004497941)) (node (lf 131404458762415) (lf 819738699360550936) (lf 131404458762415) (lf 131404458762415)) (node (lf 14966988943) (lf 7822320306140008218676) (lf 14966988943) (lf 14966988943)) (node (lf 64328208916533) (lf 82472901722126) (lf 64328208916533) (lf 64328208916533)))) (node (node (node (lf 1597579) (lf 3178765) (lf 13960249412) (lf 1597579)) (node (lf 84122774184073) (lf 95668450983982) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107957927) (lf 819747501761806366) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564384981) (lf 10403020812) (lf 14564384981) (lf 14564384981))) (node (node (lf 84122371432581) (lf 3473723) (lf 9076870059731589120088) (lf 84122371432581)) (node (lf 125906229469349) (lf 1597552) (lf 125906229469349) (lf 125906229469349)) (node (lf 1548445) (lf 95668786692142) (lf 1548445) (lf 1548445)) (node (lf 1876163) (lf 13288562758) (lf 1876163) (lf 1876163))) (node (node (lf 10671497359) (lf 3539315) (lf 10671497359) (lf 10671497359)) (node (lf 15772016811) (lf 109960827043856) (lf 15772016811) (lf 15772016811)) (node (lf 48933166948361) (lf 116559775957036) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241449) (lf 129756331991148) (lf 15638241449) (lf 15638241449))) (node (node (lf 86321931657349) (lf 107212853313564) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737416605713) (lf 954846690329395224) (lf 35737416605713) (lf 35737416605713)) (node (lf 14430150867) (lf 100062001201206) (lf 14430150867) (lf 14430150867)) (node (lf 16443547861) (lf 9076770939857856561166) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 10000343173) (lf 3277079) (lf 15973613678) (lf 10000343173)) (node (lf 237595) (lf 12080021539) (lf 237595) (lf 237595)) (node (lf 35737953558581) (lf 7895990176750040891422) (lf 35737953558581) (lf 35737953558581)) (node (lf 680011) (lf 698140415144149006) (lf 680011) (lf 680011))) (node (node (lf 1006739467) (lf 3162439) (lf 1006739467) (lf 1006739467)) (node (lf 88859811120685952352403462) (lf 702640711002193936) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1441187619047669808) (lf 963880282695057480) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315693637) (lf 972867689868099620) (lf 7315693637) (lf 7315693637))) (node (node (lf 1225005488064806920) (lf 3383707) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 97318390292621) (lf 6715326495137909162008) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107668906181) (lf 819750796135940142) (lf 128107668906181) (lf 128107668906181)) (node (lf 13429734148749317144620) (lf 81372987424776) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1237015) (lf 94569275613228) (lf 1237015) (lf 1237015)) (node (lf 1466419) (lf 86871887822876) (lf 1466419) (lf 1466419)) (node (lf 119311307530389) (lf 117655261069376) (lf 119311307530389) (lf 119311307530389)) (node (lf 1112522164304265398) (lf 101165136543766) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 2617368583) (lf 3178789) (lf 7969822192339821985828) (lf 2617368583)) (node (lf 990878240020267148) (lf 1335360) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516157) (lf 963857187447767070) (lf 516157) (lf 516157)) (node (lf 6510321741) (lf 738675560972320788) (lf 6510321741) (lf 6510321741))) (node (node (lf 24740957888517) (lf 3211609) (lf 24740957888517) (lf 24740957888517)) (node (lf 92919941079177) (lf 963862688898400272) (lf 92919941079177) (lf 92919941079177)) (node (lf 97926681115943859833552900) (lf 783720899605282860) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 1071947981182058534) (lf 1892455) (lf 1892455))) (node (node (lf 936845489248256136) (lf 963877532305375248) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 8707709976289488437388) (lf 774702703086764056) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1663115) (lf 7896161322331974303790) (lf 1663115) (lf 1663115)) (node (lf 62129722695729) (lf 82472767504396) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 100615582834823) (lf 1376291) (lf 100615582834823) (lf 100615582834823)) (node (lf 31339638464533) (lf 783712102170083356) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 14362001484) (lf 48934106488855) (lf 48934106488855)) (node (lf 1908953) (lf 118758262374436) (lf 1908953) (lf 1908953))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326211) (lf 134152230699056) (lf 77978150488493595035746308)) (node (lf 31337759301641) (lf 11544059948) (lf 31337759301641) (lf 31337759301641)) (node (lf 9002857885867424759956) (lf 963856087936237596) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348821) (lf 882790748243132424) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 9739988966106397196292) (lf 3244337) (lf 7969876246530466807864) (lf 9739988966106397196292)) (node (lf 1466531) (lf 117660831187030) (lf 1466531) (lf 1466531)) (node (lf 1548349) (lf 94569274802220) (lf 1548349) (lf 1548349)) (node (lf 193520556802136) (lf 1098963531296833558) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 1171471) (lf 3342697) (lf 1171471) (lf 1171471)) (node (lf 8560081976655523119240) (lf 810727105280507920) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14430036103) (lf 94564442964012) (lf 14430036103) (lf 14430036103)) (node (lf 15503777959) (lf 1062957274601717828) (lf 15503777959) (lf 15503777959))) (node (node (lf 46731190509573) (lf 10201096216) (lf 46731190509573) (lf 46731190509573)) (node (lf 8781505959783715651750) (lf 954846689523925016) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040648847) (lf 12080218164) (lf 16040648847) (lf 16040648847)) (node (lf 13724904574675183108148) (lf 101164599672846) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1089541) (lf 3162383) (lf 134153572876356) (lf 1089541)) (node (lf 119307280507017) (lf 95665028186147) (lf 119307280507017) (lf 119307280507017)) (node (lf 135802102669479) (lf 6420241643651337650206) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384921) (lf 792710508485935116) (lf 14564384921) (lf 14564384921))) (node (node (lf 110512261111941) (lf 3408193) (lf 110512261111941) (lf 110512261111941)) (node (lf 125905692565637) (lf 6420151563962208682000) (lf 125905692565637) (lf 125905692565637)) (node (lf 4362592287) (lf 954862088324022324) (lf 4362592287) (lf 4362592287)) (node (lf 1892547) (lf 15570526312) (lf 1892547) (lf 1892547))) (node (node (lf 11745222795) (lf 3309941) (lf 11745222795) (lf 11745222795)) (node (lf 59926403964965) (lf 117657408552976) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455614661) (lf 11543511084) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925227) (lf 1044953871208480856) (lf 1925227) (lf 1925227))) (node (node (lf 117108257235077) (lf 10940022812) (lf 117108257235077) (lf 117108257235077)) (node (lf 11215908654132681342992) (lf 963853890657894424) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430134419) (lf 963870382258569270) (lf 14430134419) (lf 14430134419)) (node (lf 1684411689229664342) (lf 96766955749396) (lf 1684411689229664342) (lf 1684411689229664342)))) (node (node (node (lf 11074117765) (lf 3522841) (lf 129756868477016) (lf 11074117765)) (node (lf 1302683) (lf 100059853537315) (lf 1302683) (lf 1302683)) (node (lf 1405154423445291032) (lf 7379508364282998194206) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1810643) (lf 792718756098211854) (lf 1810643) (lf 1810643))) (node (node (lf 11476787339) (lf 3293511) (lf 11476787339) (lf 11476787339)) (node (lf 127005875314855) (lf 6346391609265000529936) (lf 127005875314855) (lf 127005875314855)) (node (lf 581699) (lf 14228455508) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 1071946881670430756) (lf 6778560549) (lf 6778560549))) (node (node (lf 114908697059469) (lf 734172510832263184) (lf 114908697059469) (lf 114908697059469)) (node (lf 103915728511141) (lf 711652310450946072) (lf 103915728511141) (lf 103915728511141)) (node (lf 119311039013001) (lf 95662612414510) (lf 119311039013001) (lf 119311039013001)) (node (lf 130307833233580) (lf 108860778528776) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 47830836387863) (lf 100066832859171) (lf 47830836387863) (lf 47830836387863)) (node (lf 7717937171) (lf 11275567132) (lf 7717937171) (lf 7717937171)) (node (lf 134704738771141) (lf 917568) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577896633) (lf 127553416003606) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 4765048839) (lf 3309861) (lf 9002983975657512042532) (lf 4765048839)) (node (lf 1302559) (lf 109964249923656) (lf 1302559) (lf 1302559)) (node (lf 1007677) (lf 900806794409476126) (lf 1007677) (lf 1007677)) (node (lf 6241755165) (lf 882790749048438804) (lf 6241755165) (lf 6241755165))) (node (node (lf 80999653353768227677749252) (lf 3391835) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 128104984289447) (lf 6641602564839673528336) (lf 128104984289447) (lf 128104984289447)) (node (lf 1026937276696404162) (lf 7379508371979579588652) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7047274535) (lf 891809493645049904) (lf 7047274535) (lf 7047274535))) (node (node (lf 10134659219) (lf 10939924496) (lf 10134659219) (lf 10134659219)) (node (lf 61026184060943) (lf 774702705234247704) (lf 61026184060943) (lf 61026184060943)) (node (lf 12249124504285601153092) (lf 963865985285799982) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7986913395) (lf 101164465455116) (lf 7986913395) (lf 7986913395))) (node (node (lf 118208171532435) (lf 783720896249823267) (lf 118208171532435) (lf 118208171532435)) (node (lf 64324987297813) (lf 7379508363183486566428) (lf 64324987297813) (lf 64324987297813)) (node (lf 103366625961301253300994070) (lf 14227865684) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1108019664322756792) (lf 96768163708966) (lf 1108019664322756792) (lf 1108019664322756792))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 13960151096) (lf 1335429)) (node (lf 48929945329673) (lf 819750800632234030) (lf 48929945329673) (lf 48929945329673)) (node (lf 1499191) (lf 954848889352650780) (lf 1499191) (lf 1499191)) (node (lf 53332287348761) (lf 1044920334828765192) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 9740205143287027277830) (lf 3359031) (lf 9076897063737167347768) (lf 9740205143287027277830)) (node (lf 10773348927599370608674) (lf 14362894422) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4094074925) (lf 94569275064364) (lf 4094074925) (lf 4094074925)) (node (lf 942183) (lf 11811553307) (lf 942183) (lf 942183))) (node (node (lf 9961448981879698046982) (lf 3309933) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1400875) (lf 900799095143661584) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 109962706092076) (lf 1646665) (lf 1646665)) (node (lf 1621357445551800420) (lf 972886381565771846) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 83418980840616371656237074) (lf 774708756574732316) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 8781505959233624260750) (lf 7822320290746845429784) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071971074081079438) (lf 963869283820683316) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16443662549) (lf 118756785979406) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 4630585349) (lf 3457297) (lf 127556637229126) (lf 4630585349)) (node (lf 119309428007049) (lf 11677319203) (lf 119309428007049) (lf 119309428007049)) (node (lf 135801968320663) (lf 7822194193255813709854) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564270233) (lf 114359612309516) (lf 14564270233) (lf 14564270233))) (node (node (lf 110512261243017) (lf 3522881) (lf 110512261243017) (lf 110512261243017)) (node (lf 8412490009117514285188) (lf 7822104113566684741648) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819292335) (lf 12080971828) (lf 12819292335) (lf 12819292335)) (node (lf 1925283) (lf 16509747227) (lf 1925283) (lf 1925283))) (node (node (lf 11745353871) (lf 3252619) (lf 11745353871) (lf 11745353871)) (node (lf 59926403915789) (lf 6346382606463792283672) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311039013063) (lf 7822230230848925761582) (lf 119311039013063) (lf 119311039013063)) (node (lf 15906726059) (lf 1071984265065775208) (lf 15906726059) (lf 15906726059))) (node (node (lf 117110136348821) (lf 783715955963707422) (lf 117110136348821) (lf 117110136348821)) (node (lf 97318524493969) (lf 6346391615862070296604) (lf 97318524493969) (lf 97318524493969)) (node (lf 48933972254741) (lf 954873077803057216) (lf 48933972254741) (lf 48933972254741)) (node (lf 1684411688424226870) (lf 13959856148) (lf 1684411688424226870) (lf 1684411688424226870)))) (node (node (node (lf 13221798021) (lf 3473693) (lf 130857453863016) (lf 13221798021)) (node (lf 10478020865789331144716) (lf 13087719478) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 101717107875993) (lf 810734801861902366) (lf 101717107875993) (lf 101717107875993)) (node (lf 1827019) (lf 114359612325902) (lf 1827019) (lf 1827019))) (node (node (lf 15944059559947) (lf 3440973) (lf 15944059559947) (lf 15944059559947)) (node (lf 127005338427527) (lf 7379409277394614468624) (lf 127005338427527) (lf 127005338427527)) (node (lf 1630403) (lf 1376352) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 792724804284579878) (lf 15638241445) (lf 15638241445))) (node (node (lf 97316510998665) (lf 774698305241579536) (lf 97316510998665) (lf 97316510998665)) (node (lf 130304007577741) (lf 900812294651969560) (lf 130304007577741) (lf 130304007577741)) (node (lf 7969930299079227113608) (lf 95665028333614) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13503521126143666995246) (lf 135249057988616) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 47832447049751) (lf 109962437656643) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282388627) (lf 774704902110019612) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406084) (lf 117661166649416) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577798361) (lf 6789194535126662774806) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 13355786375) (lf 3227943) (lf 9076590809066900946982) (lf 13355786375)) (node (lf 10551960982613777399822) (lf 10939531340) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 94905178124558540946620442) (lf 86867861667870) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1826911) (lf 1044920335634071572) (lf 1826911) (lf 1826911))) (node (node (lf 95117487743115) (lf 3440993) (lf 95117487743115) (lf 95117487743115)) (node (lf 101716705222821) (lf 774698305845559312) (lf 101716705222821) (lf 101716705222821)) (node (lf 1026937276495052932) (lf 98967589650476) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7986798663) (lf 1062946279485440048) (lf 7986798663) (lf 7986798663))) (node (node (lf 14161207443) (lf 878287699444989976) (lf 14161207443) (lf 14161207443)) (node (lf 61027123585063) (lf 783709902341521432) (lf 61027123585063) (lf 61027123585063)) (node (lf 12249124504285601103884) (lf 11677859886) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16443662547) (lf 118756651761676) (lf 16443662547) (lf 16443662547))) (node (node (lf 118209782210711) (lf 810742494416699427) (lf 118209782210711) (lf 118209782210711)) (node (lf 99517816152213) (lf 98966515908636) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415303) (lf 917600) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007229) (lf 13960003622) (lf 2007229) (lf 2007229)))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 107763951239216) (lf 548869)) (node (lf 7896026202252887867526) (lf 900827139401121836) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 134702591025317) (lf 954848888547180572) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571270) (lf 698139315229851656) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 13355901063) (lf 3375405) (lf 9002983976757023670310) (lf 13355901063)) (node (lf 999903581552459918) (lf 622659) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564851) (lf 963857188119035934) (lf 1564851) (lf 1564851)) (node (lf 14967038111) (lf 792718756635082774) (lf 14967038111) (lf 14967038111))) (node (node (lf 95118293049477) (lf 3162467) (lf 95118293049477) (lf 95118293049477)) (node (lf 128104447385737) (lf 783705504295010320) (lf 128104447385737) (lf 128104447385737)) (node (lf 98531217821732469624815622) (lf 819749696624312364) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 972878684984377400) (lf 15638257863) (lf 15638257863))) (node (node (lf 29139004465171) (lf 819738698689306648) (lf 29139004465171) (lf 29139004465171)) (node (lf 97318524477583) (lf 7896017195049270280216) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040730823) (lf 98961147297844) (lf 16040730823) (lf 16040730823)) (node (lf 1108019665060905138) (lf 936838891842076684) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 1597575) (lf 3260681) (lf 134152767569976) (lf 1597575)) (node (lf 10330573028832560988180) (lf 900815587818102830) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 65424633159703) (lf 10469769244) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287234073) (lf 698136016963354636) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 92919001325703) (lf 3277113) (lf 9002983993249698086980) (lf 92919001325703)) (node (lf 95119098552453) (lf 1597536) (lf 95119098552453) (lf 95119098552453)) (node (lf 1548469) (lf 900815594260594734) (lf 1548469) (lf 1548469)) (node (lf 1892581) (lf 13154607172) (lf 1892581) (lf 1892581))) (node (node (lf 96216999387271) (lf 3342703) (lf 96216999387271) (lf 96216999387271)) (node (lf 11611234443) (lf 7822320286348798918672) (lf 11611234443) (lf 11611234443)) (node (lf 48933166964745) (lf 11543347244) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257865) (lf 1107994370387132486) (lf 15638257865) (lf 15638257865))) (node (node (lf 117108257235091) (lf 819744752848519196) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737416622097) (lf 83569326784536) (lf 35737416622097) (lf 35737416622097)) (node (lf 14027391120) (lf 100062001102902) (lf 14027391120) (lf 14027391120)) (node (lf 2007221) (lf 7969732108252646506510) (lf 2007221) (lf 2007221)))) (node (node (node (lf 4630683653) (lf 3277077) (lf 14497218648) (lf 4630683653)) (node (lf 972878684850667656) (lf 98966985769012) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9076653869361651826838) (lf 783713200876404766) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778315) (lf 1098963530625744908) (lf 778315) (lf 778315))) (node (node (lf 7379454317793767399558) (lf 3260741) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 10847144912193109418018) (lf 6346382602065745772560) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 11806208975238779568176) (lf 11275075648) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047258181) (lf 828752501791981604) (lf 7047258181) (lf 7047258181))) (node (node (lf 26939175854089) (lf 3187075) (lf 26939175854089) (lf 26939175854089)) (node (lf 90673421238057828838834188) (lf 702645111196188696) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 119311039013061) (lf 7379517380278345973806) (lf 119311039013061) (lf 119311039013061)) (node (lf 59930564993069) (lf 1099009161364930670) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 7822230218758660702340) (lf 10940039198) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 97318457409680) (lf 7822131141761518780444) (lf 97318457409680) (lf 97318457409680)) (node (lf 102762974726248130400632852) (lf 622656) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577781943) (lf 134150351650836) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2617319431) (lf 3440927) (lf 135256305746036) (lf 2617319431)) (node (lf 103914386137229) (lf 13087014976) (lf 103914386137229) (lf 103914386137229)) (node (lf 12416622745) (lf 100066161770526) (lf 12416622745) (lf 12416622745)) (node (lf 999920077649821850) (lf 1098963530759962638) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 24740957921293) (lf 3424597) (lf 24740957921293) (lf 24740957921293)) (node (lf 8486322024707295297670) (lf 783718703803252752) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 46734412128261) (lf 7379481350381815316524) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443547813) (lf 972868789379727398) (lf 16443547813) (lf 16443547813))) (node (node (lf 936828446616682632) (lf 107212047908880) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8707655931444491223180) (lf 11275534360) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7181279307) (lf 963865983540887598) (lf 7181279307) (lf 7181279307)) (node (lf 62129856946281) (lf 1044949471886901256) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 87421443301511) (lf 13087604832) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339638579221) (lf 94568469331996) (lf 31339638579221) (lf 31339638579221)) (node (lf 9003002018649834291348) (lf 14227767372) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443580633) (lf 101166076067876) (lf 16443580633) (lf 16443580633))))) (node (node (node (node (lf 548871) (lf 3260675) (lf 127555160834096) (lf 548871)) (node (lf 13745439023113) (lf 94568939520044) (lf 13745439023113) (lf 13745439023113)) (node (lf 134702322458773) (lf 900805694897848348) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061472918) (lf 747682759421771784) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 13745036271623) (lf 3522861) (lf 7969876242132420296752) (lf 13745036271623)) (node (lf 1351843) (lf 14228414548) (lf 1351843) (lf 1351843)) (node (lf 1466523) (lf 10604118046) (lf 1466523) (lf 1466523)) (node (lf 1585320401457348696) (lf 972862741730230294) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 774704907479523466) (lf 3228009) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 128105521160329) (lf 783705507516235792) (lf 128105521160329) (lf 128105521160329)) (node (lf 127008023060679) (lf 94563100786732) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911015) (lf 114362363895876) (lf 16040911015) (lf 16040911015))) (node (node (lf 46731190542357) (lf 107212585041944) (lf 46731190542357) (lf 46731190542357)) (node (lf 131403384938639) (lf 819738701508034584) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040730767) (lf 900818889037381684) (lf 16040730767) (lf 16040730767)) (node (lf 1675403390463279188) (lf 90169483231246) (lf 1675403390463279188) (lf 1675403390463279188)))) (node (node (node (lf 1335443) (lf 3195149) (lf 118760409858116) (lf 1335443)) (node (lf 101715094462613) (lf 95662612439086) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107957911) (lf 900812295054622750) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441764505) (lf 738675560435449868) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 92918464454789) (lf 3522875) (lf 92918464454789) (lf 92918464454789)) (node (lf 125905424130181) (lf 5756068777307456864272) (lf 125905424130181) (lf 125905424130181)) (node (lf 1564735) (lf 95668786823214) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 1704091) (lf 1876131) (lf 1876131))) (node (node (lf 11745239183) (lf 3178869) (lf 11745239183) (lf 11745239183)) (node (lf 8633859947400709554314) (lf 954842291477512208) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259970569) (lf 963864885774172204) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108474212521) (lf 130855843618926) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 99516339658901) (lf 954852741669879836) (lf 99516339658901) (lf 99516339658901)) (node (lf 62126769446957) (lf 954846691403137048) (lf 62126769446957) (lf 62126769446957)) (node (lf 16309199059) (lf 100063074943030) (lf 16309199059) (lf 16309199059)) (node (lf 16443416757) (lf 82473304375316) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 11074084997) (lf 3326231) (lf 16376266868) (lf 11074084997)) (node (lf 253979) (lf 12080930868) (lf 253979) (lf 253979)) (node (lf 31339772813337) (lf 783713204097630238) (lf 31339772813337) (lf 31339772813337)) (node (lf 1007691) (lf 10403037198) (lf 1007691) (lf 1007691))) (node (node (lf 9597722763) (lf 3211591) (lf 9597722763) (lf 9597722763)) (node (lf 100617059377319) (lf 7822122127965194256400) (lf 100617059377319) (lf 100617059377319)) (node (lf 1441187618913452080) (lf 109962437984328) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7315693605) (lf 972867687720615972) (lf 7315693605) (lf 7315693605))) (node (node (lf 1225005488064790536) (lf 107214463729699) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 130304007577771) (lf 711652308303462424) (lf 130304007577771) (lf 130304007577771)) (node (lf 119310502109321) (lf 819750797209681966) (lf 119310502109321) (lf 119310502109321)) (node (lf 110016382146554406048989228) (lf 96766150443016) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 17044108140563) (lf 107213927809068) (lf 17044108140563) (lf 17044108140563)) (node (lf 3691421747) (lf 774711505353801756) (lf 3691421747) (lf 3691421747)) (node (lf 117112149942421) (lf 14362001472) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023669) (lf 108861718052886) (lf 2023669) (lf 2023669)))) (node (node (node (lf 4764852231) (lf 3195173) (lf 7969876235535350530084) (lf 4764852231)) (node (lf 990895282651873428) (lf 548928) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 499763) (lf 86867861569566) (lf 499763) (lf 499763)) (node (lf 6510321693) (lf 747682760227078164) (lf 6510321693) (lf 6510321693))) (node (node (lf 42333143932933) (lf 3277145) (lf 42333143932933) (lf 42333143932933)) (node (lf 128104447402149) (lf 92368641327120) (lf 128104447402149) (lf 128104447402149)) (node (lf 125908377215173) (lf 783720900679024684) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449944167) (lf 1098969578946330662) (lf 7449944167) (lf 7449944167))) (node (node (lf 936845489248239752) (lf 107212048171024) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1433647) (lf 774702703892070424) (lf 1433647) (lf 1433647)) (node (lf 15772246155) (lf 954858784957300782) (lf 15772246155) (lf 15772246155)) (node (lf 1657386792662171696) (lf 90169349013516) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 118207768879239) (lf 1376419) (lf 118207768879239) (lf 118207768879239)) (node (lf 64325255864357) (lf 7822203199355556839452) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254295) (lf 786508) (lf 65426915254295) (lf 65426915254295)) (node (lf 1908921) (lf 129753378816036) (lf 1908921) (lf 1908921))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 135251742343216) (lf 1106053)) (node (lf 48929945346057) (lf 11543273516) (lf 48929945346057) (lf 48929945346057)) (node (lf 9002839869819446395028) (lf 85768350040092) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106603593) (lf 891797947497889800) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 79791760533807327459983364) (lf 3309873) (lf 972891881070067768) (lf 79791760533807327459983364)) (node (lf 1351717) (lf 14362001443) (lf 1351717) (lf 1351717)) (node (lf 4362575925) (lf 900814494748966956) (lf 4362575925) (lf 4362575925)) (node (lf 843877) (lf 11007123492) (lf 843877) (lf 843877))) (node (node (lf 25840603766799) (lf 3178861) (lf 25840603766799) (lf 25840603766799)) (node (lf 8560118005452542083208) (lf 98965710602256) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15503777927) (lf 11543248940) (lf 15503777927) (lf 15503777927)) (node (lf 9076870068535266164902) (lf 1071964473856475204) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46732801187861) (lf 13087473688) (lf 46732801187861) (lf 46732801187861)) (node (lf 8781442908838841073806) (lf 83569326686232) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040845455) (lf 954862083492184116) (lf 16040845455) (lf 16040845455)) (node (lf 13724904574675183108148) (lf 107761669537806) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 872488965) (lf 3211535) (lf 135253084520516) (lf 872488965)) (node (lf 101715094446217) (lf 95668451278894) (lf 101715094446217) (lf 101715094446217)) (node (lf 100617327796375) (lf 6641602572536254922782) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564368585) (lf 828747552983023628) (lf 14564368585) (lf 14564368585))) (node (node (lf 92919001391241) (lf 3440961) (lf 92919001391241) (lf 92919001391241)) (node (lf 125906229436549) (lf 6641512492847125954576) (lf 125906229436549) (lf 125906229436549)) (node (lf 4228309039) (lf 963869287578779700) (lf 4228309039) (lf 4228309039)) (node (lf 1892515) (lf 15838961772) (lf 1892515) (lf 1892515))) (node (node (lf 96217938911367) (lf 3342709) (lf 96217938911367) (lf 96217938911367)) (node (lf 26941055082509) (lf 9664462864) (lf 26941055082509) (lf 26941055082509)) (node (lf 119310502125765) (lf 11543642156) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449976939) (lf 1071975468972752984) (lf 7449976939) (lf 7449976939))) (node (node (lf 117110136316053) (lf 10469531676) (lf 117110136316053) (lf 117110136316053)) (node (lf 11216124826914795126800) (lf 117657945423896) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8929188018558074372242) (lf 117659958689846) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1684411689229664310) (lf 101165002326036) (lf 1684411689229664310) (lf 1684411689229664310)))) (node (node (node (lf 13221601413) (lf 3375389) (lf 130856380121176) (lf 13221601413)) (node (lf 1269907) (lf 100066497396790) (lf 1269907) (lf 1269907)) (node (lf 101717107974313) (lf 810734799445983262) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810635) (lf 828747553117241358) (lf 1810635) (lf 1810635))) (node (node (lf 13624270987) (lf 3342663) (lf 13624270987) (lf 13624270987)) (node (lf 127004935774343) (lf 6420178585559972954128) (lf 127004935774343) (lf 127004935774343)) (node (lf 614467) (lf 117659019247702) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 1098968479434702884) (lf 15906709733) (lf 15906709733))) (node (node (lf 97316511015049) (lf 878287698908119056) (lf 97316511015049) (lf 97316511015049)) (node (lf 97318390243469) (lf 711652311524687896) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107132035209) (lf 954858784151830574) (lf 128107132035209) (lf 128107132035209)) (node (lf 1957999) (lf 13959757832) (lf 1957999) (lf 1957999))) (node (node (lf 47832447000599) (lf 100066833752118) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282405043) (lf 6420241642551826022428) (lf 12282405043) (lf 12282405043)) (node (lf 119311307415701) (lf 109958679593032) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023657) (lf 134150485868566) (lf 2023657) (lf 2023657)))) (node (node (node (lf 9597689991) (lf 3326245) (lf 9076770951952484466724) (lf 9597689991)) (node (lf 10551816850382935736334) (lf 13422362691) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 516139) (lf 109961766567966) (lf 516139) (lf 516139)) (node (lf 1810645) (lf 891797948303196180) (lf 1810645) (lf 1810645))) (node (node (lf 81000834017446539126980612) (lf 3318163) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101716168335497) (lf 6715389541134645952528) (lf 101716168335497) (lf 101716168335497)) (node (lf 954873085387358340) (lf 810742496027377708) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7986864231) (lf 114361021718576) (lf 7986864231) (lf 7986864231))) (node (node (lf 12013707411) (lf 9664225296) (lf 12013707411) (lf 12013707411)) (node (lf 25841409253391) (lf 774702706307989528) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249052438445024641036) (lf 117659421818926) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7852679219) (lf 107761535320076) (lf 7852679219) (lf 7852679219))) (node (node (lf 118209782145171) (lf 783720904101576748) (lf 118209782145171) (lf 118209782145171)) (node (lf 93091568025198314593337380) (lf 7822230220953321111580) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215151126) (lf 14227996756) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007731) (lf 101166210285606) (lf 1007731) (lf 1007731))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 118759604551736) (lf 1597573)) (node (lf 48932092846101) (lf 95668450885678) (lf 48932092846101) (lf 48932092846101)) (node (lf 31339772698647) (lf 116558702215196) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106505241) (lf 1062934733338279944) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 9740205143287027277828) (lf 3408183) (lf 936857587298123844) (lf 9740205143287027277828)) (node (lf 10773348923200854310916) (lf 13087146080) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4094074909) (lf 94569275195436) (lf 4094074909) (lf 4094074909)) (node (lf 843843) (lf 11812429872) (lf 843843) (lf 843843))) (node (node (lf 87420906365067) (lf 3162479) (lf 87420906365067) (lf 87420906365067)) (node (lf 3154485291) (lf 79169937997840) (lf 3154485291) (lf 3154485291)) (node (lf 48933166964805) (lf 954857684640301100) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282160193960349040712) (lf 1044943975603830854) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 83418980840614172431630340) (lf 878296495806578716) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1450033) (lf 900803495874592792) (lf 1450033) (lf 1450033)) (node (lf 1071978771065159822) (lf 117659824472116) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16443662517) (lf 127552879132686) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1409392645) (lf 3522833) (lf 129755660517446) (lf 1409392645)) (node (lf 828746454143238280) (lf 11678277678) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 7010591510958326464662) (lf 7895981169550786134046) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778333) (lf 972862741059141644) (lf 778333) (lf 778333))) (node (node (lf 6198790635083801870468) (lf 3547567) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8412526037914533249156) (lf 7895891089861657165840) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819292319) (lf 900819992307105846) (lf 12819292319) (lf 12819292319)) (node (lf 8929278100447367282850) (lf 16510050422) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 6420178585566483398790) (lf 3277175) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 90671650296583557193433100) (lf 6715317487938654404632) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128107132035271) (lf 7896017207143898185774) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943819) (lf 1099005862830047336) (lf 16040943819) (lf 16040943819))) (node (node (lf 117110136283269) (lf 810737553727979550) (lf 117110136283269) (lf 117110136283269)) (node (lf 97318390276241) (lf 6420178592157042720796) (lf 97318390276241) (lf 97318390276241)) (node (lf 64327403610133) (lf 109958679560256) (lf 64327403610133) (lf 64327403610133)) (node (lf 13798700558169410289718) (lf 118757188632596) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 7231862348606289805445) (lf 3490077) (lf 134155988795496) (lf 7231862348606289805445)) (node (lf 10478164980977407000588) (lf 109962102112320) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12416639145) (lf 98966650126366) (lf 12416639145) (lf 12416639145)) (node (lf 1826971) (lf 972862741193359374) (lf 1826971) (lf 1826971))) (node (node (lf 24740957888523) (lf 3457357) (lf 24740957888523) (lf 24740957888523)) (node (lf 6715398561535624495238) (lf 7822131135164449013776) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1663171) (lf 1376368) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 828753601303609382) (lf 16443613413) (lf 16443613413))) (node (node (lf 114908697043081) (lf 878296495001272336) (lf 114908697043081) (lf 114908697043081)) (node (lf 130304812884133) (lf 92369177903128) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560262138234951729288) (lf 11677466670) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1648378493627318318) (lf 936849886690082824) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 84023517546404981246148614) (lf 109964250382408) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16308953267) (lf 774704902915325980) (lf 16308953267) (lf 16308953267)) (node (lf 8117540287063797563540) (lf 13422559304) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577798329) (lf 9076590800270807924758) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 10134610055) (lf 3260711) (lf 7969822193439333613606) (lf 10134610055)) (node (lf 105014031999119) (lf 13087014988) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564861) (lf 86868935409694) (lf 1564861) (lf 1564861)) (node (lf 6510338135) (lf 1062934734143586324) (lf 6510338135) (lf 6510338135))) (node (node (lf 95118293049483) (lf 3473761) (lf 95118293049483) (lf 95118293049483)) (node (lf 97318121808009) (lf 7822194185559232315408) (lf 97318121808009) (lf 97318121808009)) (node (lf 1630279) (lf 819749694476828716) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 1071953478740197424) (lf 7986798631) (lf 7986798631))) (node (node (lf 7748434236364146507923) (lf 107213659242520) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 61026049777679) (lf 783709905562746904) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027415751) (lf 819754092523339828) (lf 14027415751) (lf 14027415751)) (node (lf 16443662515) (lf 127552744914956) (lf 16443662515) (lf 16443662515))) (node (node (lf 118209782145159) (lf 810742501865848876) (lf 118209782145159) (lf 118209782145159)) (node (lf 134702322573477) (lf 819740898383806492) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311441649815) (lf 85221278965768) (lf 119311441649815) (lf 119311441649815)) (node (lf 1941725) (lf 118758396592166) (lf 1941725) (lf 1941725)))))))
set_option maxRecDepth 524288 in
private def p36681 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9c61298270a31b033c085518b84b2094c08551898b5e1e1a8c3c78f121a24c64a48930a30b0a4c1938032a2bf01a48af518388420b2a8c0c821100f201c4668504a2ff009435f517d8e02141626a8504a2f7135403a8506a2f31b4c15187978f2e45de4398933924624ca8bac3d7092545ce242849106c545c6148870f0d7d45be165916da19220828b5c2f70e1e01ec1715169813221be43791679292208a487c90f112b24f444a51658e3e458e1649161a192242a448c9471121457e26a850522bb02648adc8cd128e2082473c94511cd456626d854f00a213ea8abc01510da251c4025155851643cc15151538966131a8a8c49b099113a626984e8a29f1354280514d90da45064a388cca27f0a2c14f512980f2030288fc07700fa166a88dc32509251df63be8666a1df0fb436480450541433e363852b0e41228e22a8879128e228a06ac32501aa04fa81fcf7b028a3e6a089c1750385043e087801902253fee25f90ce90cf219c3474fa3849e12e40e9827a9f3f1eb43d086be9f2f1a44433c4cb0c83240448188ba8afb095414245798af219042be48198cd6188434541cb8cee1e9440141c59032219a064c1c50036072a063c0c9002e031a7c7c05b09ed202e4118809802a202c4044f8d81a60432428c94510a1340636d84f490ef1b7417787328c030a4421982f905c916163b586ef0e450036032806700d2018c0a08091029216147cc8fcf20123fec1c386010dda00341e446058d920a7a006c061229240f4006800105d218147f4460180c2452481e8291001a000417182e705d210f47f490450d921bc4300458580ca018c2c28fd10b123e323fdc4dd2251161603480630b0a1fec7cd910520991fee2c280630b12161c7d14585829202440a0806700c6018400680010b0a402c7cd8ffd070e0a4438a914905c6412417486ef1fd6181636486018e422434405886f053e0cc41e34585811e0244033806300c244fc2c291410c0245242c48f9e8c030a4438a83871f3e14fc17a8f8f2289161689f809100ce018c30291410e3213740308715220210cc21e85891c9e21dc28d857f0b0a17fc30086670ff61fd2302d13f207e023c048806700c6450403082910e2a1814178843305c918161c3871505221c6426e806110ee146c2ff86051a023e3e88d82e49a030e1c17483b9059e3e3c680833d0fea1fe47d04877852214f429a8f9d1f2e21dc877911f1f1e15cc7c582e91f4201641ac86e30579452e2fe851aa2930a4438482f505c5451e1ef8492a28b137429f87070a35229689588a491df251c4854811902223bc314514382ea081a88dc1f116b9229e49188a6a07f446c20e81490122019c034806300c200340008f9920123fec1c3829105ce0b7c35386b10dda1c24174903d1fd21b24390890d101621bc14f8331067a1d5481f511b80ce018c88d8ffd228316247c8511b883a052403180612202446c80583871f35446e030841d220205240a0806700c6450488d85350b4d450620e806105221c5417291010122018c89f8389070e0bd41748fa31f3e21dc7c7513f829201a40319102a27b136c147805d006544ee2dc8628a2731b8427a5137a2621c82422c949108924d6485891f928e247a409c813126944d62bf85850c02199a899ce650ccd44c6895890ca25f1ba402e84f8a25b23dc464512b929221ba894c5ff0a7a146a893c5bd173944960bb8492a247016420781c690ef1bbc363800d000243bc39080eb122a0a7c40bc81710ed036612c80d8a23f16f488f5121870a0e04249511f801e000436386ef0e4243b4275510d924623ba435c5890b0e0e6240fc86b0d22207c4824863a21a218a88ec6e30ea9446e7cb9007070e3fe288cc71305c9445e14882e6a22b05ec100511382ea0802888c32507720e62887c4a904dd44364a688f8a21706ec0d58032a213069c0da8032a20f3bdc2c48ef484df19e413751058b1e165481c5103a0163e4c2c49008850f1a2412a813d050d4406148871505cd43fe4628831927a20c2877c6ef21dd43f631e8694a1f71b1c3668770a1f3067c46388479246211a48dc93d123543de4a488c2a1eb1c5417248e9929a23a2475c85911f522264a5888890332064475492984a624a2879c8c911ee21d2878c62911862524476489b9136251442d49298cf624a2877c00f00021b1c274872121db230c4a4890c925312b4138481b903624a2875c48d073943a614982950925436e19283689657436c59583ad1a35435625890d4910b22d442cc94b10b10c8e40388850645439e15284a306c543960be82849133252c44c50e389be138433345f78b5617da870c3b30995437e1eb90dd864a128c24950db875e0ecc57d50d9894a06bc26750d784e209b425281c6a1ab0f3c21550d388ba091a868c1b70491433e12a81e90509433637284faa19721b4864c94710f1431e06d814a917b207c45e4907900e241c35250c582ea00ca861c255050d43062d685e0a17f093c1d984b5099609f485ec8b32177253443150b989460d9242fc4b3093609341d084cb01ce22ec131881d903a217a41dc24d01ce098c0a58859129620ea137c253036209ba267c25304dd1336267846d099942de126866f0936098285ac24f0d0212d413d4695817a0922349c6950c7e1a4a859c45109621332858c7410922199a857c56b0b31) (ReplayFast.packedGroup 6 0x44e626d91389a03136c68047fb810e1fea43bc70910ed05fe12b817e865f0a4c19742e385220b8a170c29105c109ae129826a84db094c136427384a609ca160c28f05810afe14782be85770a3c15d42bd851e0af216fc29105bd13de26d84f689fb136c27e451b89ba146a1f0c29507c116de27085b685730a3c15c428384aa0a0a144c25505110a0612a828089f3136c27c44f589b613d221ec085087918060428600a29302048a4510181124402897c4db225d4a1624684890881140637984d523c21402941c1e10065481e2959206a5031c643fa438785ee43d2165c6f5051a4464165436d80f60a44179838705c50d9e1b3848306d949fe02884dd0dca13e293ec181048549ee3b3871aa3a714ac8e9527982ae47a293bc7c90c1549d6066811aa4e7011c8e948ef8ca6195c2cd48798de621e447791b0a4e31b8491150df897a437a937c17b040d23361f181c6910722c44414879851a135443c88cd0596141c20e85e9040d10b62168492a2c70a342c2837322c5459614683730ed64592936c0510a9e111a935c6f3233d481e02390cf21da474a427d207109d49a604f9119a2c21c8221ec291087a4462933c809119d49963308610a4c70a4421a871305c10b9614882e505c610b489052038522480a472c94b11c9474e26986c723a5498617890f4a4bf019c390924724a9494644284c4a35b1354928477d8efa199c0be85b68bb317648d644eb89a613aa92ec28d0595496e3799180a4b3050c04c4945810a0a4421e8944a4af1bcc28250f5852243d292ac039043a026a929c135006549462f68506a3b70a348ed50f5886643d2927c6f523e5493636386ef0ed61c7a925c1490131492636291b0a4071c4c90151a39056468c38f5247a34620aa922c76d0e3d48fe3de809aa38708dc91f4909a2da0252352c8830d4a22c44844919810e470a2e6c5cd0ccd164e2c98666909b01c442648f180ce23c22d0c949123116762ce865d0b41490e02886db22b218ec062493d8842228c04f4835928e20d2490c93d1241487e19d86cd0ae6487a920c239247f013406249278eba220c4588926a3eb1b6c2eb91f491532534454847ca3e70a348f9523d91a248428f3c5ed23cd48ee36b809c8a07135428151e789aa479a91cc4a7082132d62e08cb4a3cf1c048f39237883e47da461c4d3043e230a91ac239009a0302919c731018147be03a91ef23ed48c614890f49283471408d48f18dfe027c3ba87bb240e220a476c7c90889179e11680c48bc7178c32a85e6918716f4023862911da23c44a488f71186250427586990f7547be8f78882a45f1f2430644fb89b613ea8f3d1e70a0d48b628288d1823620e4468522b8cf209b2914c6610cba181a448c89110f1489e02385bd02e213ac0ef88c11093251c42452258cc2181a911c4db00ae13e2910c06923e347c404d409f851a027a90fc7370e9d487620480c8850b0a148cb521b82e2077a8e1c70709ba150c8e15149870e452290cc6b50d6e00ca90bc4d5084e17c48fb91e7a3ce235290ac4dd0dae015c29c84f8a297137438285432295484e37c875ca4231be4282520f80d21412906c06923d5482e34b915ea41314e439952079162250a464c29105c9204e01e85bb0c1e1e3c40988c89273251c49c5205a2ce1afa8c1c28d00ce027e37f9182813b1ce43aa4001813a000404f5203886a0b92900c22f228547d626d91f4a3ff1c048af51fd90b221928fdc32d0925459e2b587408f7b459c46147b984ce072234ec7bd0d3a1ee28fcc03d0c1d47d602d91f4a3ef0a3438082ca8c031c2430051f58a9a13ea8b7c28d042a107c8b7809ca3e70dc416451f1905647be45888d722f947b60298112a3d7135437e85eb0a0d47a611e8309018d46f64898720922b2454441435b883e0fc445191bc869b0d6c1a68492a3cf23dc44051df91aa477c38d51e58d721d928f1c6c30e4147868ee8720a3bf23dc48951dda282242a8edc3730591183e26986d10b7613aa306c60d0cb6183a8ecc62f23af16b430551d58ef61b9435f51d38b7a13aa8e8c6e50baa4562866c4db2199473e21391bc922b22c448a871c9f0f00ec01b8f868be31bf42f88506a39b46c403491cb9226472604d882991ee20a2223c23500f20312222c445090e111a8e3c04b02a2464a877c28b21dd46f614691bca38b21f441cc93d1071470e2ff851aa383006c00b8200a37f005c10151bd8dea01c4165484d851a05c4108841f0596077c43f89231099106e1878559018d06fe15581bf082f106c2408416a3771a142848606a1eb022487a51b983d61a1c30551b7836219e42f0420984123edc10e901e8413086c1108fbe840b08240118204a36b12d434088669fa746d47df901f04223f4a8dad1b51f6e08647d751b5843e084c7e651b382ea0702445c92b1115035e2d0859901ae04fa447c8bf111d46c63798720a35f1ba416051ad8b9e199a8d5c7390ec946a6099803285cf12fc26082e6a34f12f421f51a582ea080a354c6a70d521d9260bc0eb182d468e4588914a3431bd403a8721233f201c485429f8516010419e829ea33b05d40e3519b837a10528ccc6890ccd465e067813ea32b1a143335193819e0432872c25521ca199a8c8c291128b1c4c17342858d120a12457c47d117e22ba450c9451141463e1b2836d064e042a143c4c1050d)) (q (ReplayFast.packedGroup 6 0x432430282a112464a3492e83cf093a0ddc1bd93a19152221c1a2539f807214b4985539d80aa0af29cdc3ed05354dbe374936ea7331b4c1fa809510de0a829aec05926b9233636a88cca72f4504281539585de0afa9c9c16d021d1dfe3bf83e0a723209c45384548f73014c3dc53018dd20174980538f810a10cc464538d80b21b9c20782bea717015c27b5389828e457a9c3c0390436435a9c2c6c9265d4e0e374805d09f94e0640788b509914dfe379852900764df6364936ca6f700dc8af5379807a026a9bbc6c90dde1dac989932ea4b300dc0319258a6eb0bac87a53738bfe14dc8ea537185fa101c15f536f80ba13ea9b6d1a301314dae2bf85fb8bf617e433352e5a5ca0a828dec82923794da629a9222a6cf175c7c7458d8ba2172c2c1858d0ccd4d9636d854924454d8e02e9302a19b016c8665361807a457a9afc6d3265d4c0e1779302a67f1b6c99f45938b22164a8edc6fb23b54d7618286dd26b7101415f53598df624029aac3ef26a94d5e36a84e8a68b1bec01b814326894d5636982a0a6a70fb465953518a921cca9a7c7070e654d361eb8442914b229422a52e5a5ca067a9a5c5bd26094d260ba857ca68f1bec1644cbf888a107c65f42e581120b929a2c37f268702648b682c8a68305841e55121819a0dfc08d440386aa0b9435382bf057a0fec1a59121092610c416f435586aa100c15c533f8a7213e299ec71505c54cee1a58492a67300dc0a1933780c648448ad8096a66b01ec0625129846a44a2999c84910d9477e8ef8504a66301b4993532f80820cdc89f532d808e0fb4150532b8ab2013c1838446a65301c420f925ca64f03340a292a2a6230124290931105414ba6974890ca64b0f5c25e8442921f0edc4878722a647194c30553218946436a98fc1b721814c760f2817ea6370dc4653531980f208cc0625317860e013c03d9302a62b1b7415e5313a256243438f5311a25624348d851958b5a4652987c0490daa4c2c1f6930d9196205c150530b8b7a13aa984d2b510d94c1e29593058daa44fc87984eaa6071c2436e930191920b8c15f90df05794bfe37482bea5fb073c40252fb96522aec0ea8adca5f31ba415e52f786ae0af297ac213102346b42f6881111a5499e0b880cd007e499a979c079046602fa933c4d524ce46b2978c04f05714bbe37a92eda1de1b2489b52eb8d0a181a974d12b05414b9e03e854501854b964238872a5c701442a880c2a38f0cc48e352e18d921c82958c6f52561233602484eb054216e446652df901e227c21552dd8e0201d41b99226a5b71c5409782e2a5b30e3c90bc70f222d174e1c792168b9b174c2e651ad80e646b296bc7750c1e1eec45588c6a5ab033437e922ca5a70d4c068c73d01a12106347884111f54b46037921106ea2342967c3d708214b3639a875ca5970f7c8c452c9865a1afa963c65b0cc2167a962c65f0cca166a961c5db09f90cbe46988ab0d390346068832ea5831eac2ee50ff8d9a0334021833b01ee43fc27452bf87c611aa95ec859216d4aee2418270a57310242ee52b792164ad68a0917ca5671bcc28286c723c14ac6363872091ef1ce447b52af921a1c82956c6c50e414aae36884ea985f2d7466681d5185d4aa6363894a901b203408d52a780a21b6c27c52a587ae104a951c37124854a8625f8280a3df107c8f7529f87b205fa94ec2fb00f6030a94dc2910065203641c880ca5330bcc03d921e8e4b1b1c4a347238e4a1a5c39150cd8bb6433294bc7a50bc14a5603e91cca5273b2c33352918d120a0a947d28b0d8e011c48690f709d5493e036924ea51b1bd4164528b8d8e1c7a944c70d0a354a1e0379236a44f489c8be527f8dc213e2939c17523cd1cb639687dd0fce1e1c35f52698cb619842cd5249897a1102922c0fb0065490e08d91c5059148de8be870106e2489e46b88830591487e1c492178e1e0b8a8f3c203040e12fc34490c2a3ab1c5428d51cd8e0e146a8bcc213244d1df6871877ca2cb14ec93f42e585e20b92409c52d1025435e29491cca1ab0a2c8bc494d84a6435a41dc4a11075252e37a916492931b0c92249478dea49a249fc54d248524f6033893c925b01d48f3492b8a4a4922491c063249d23c621088f092071da490f490180ce47ca47bc4db23a923d603a92168be313542f848f380ea48da302c28b0c090986126826084ef093c13b427d849e09f214ec28b05390a8e14582a285370a2c14d42a185160a82131c24d04c50996126826484bb093412e425f849a097a276c4d309d9238622690d484f7093c13d4279849e09e2166c28d05990b1614682c48a0f135428342c9851a0b22163c28d058d22fe295927290c322fc4304855917e215241fc8bf107d237e48189009163240c47048539206214a40ac8b1102920ae458882a91ab23dc46a483391ee20ca46dc92b11bd236649588d8907b24ac41e484192962102407c94b101d05ce4a58172915b252c46d4651929a194244ec94d113922ae491893e905f25244174805928e20123bcc92d0ef119464798650908323d4328447d915a11f2407c8ab08f905ce4208172802b203c00a480d901a0052402c8050029205640a8014a457094c915521180de484220dc23d083547de03a91f6a41b149c90642e785220b9a8d7c28f235d45ae148916a853f1b3c14f517d80ea45f27c7c4db1f1d) (ReplayFast.packedGroup 6 0x20aca4e4a078a42148c77d83071c21201e242849106d2095c2458259140e39fc4038393294e0a3c89e94a100661374a548e311c4e38e471d806d246e14842918e41060e380aa54c33b295627eaa53c48b090a12441b48a07100e0e4c73f825704b252a419d94a713f600cc26d94aba92a15cc77083711cb152a67188e271c5e0dc419c89faa94f122c242849106d2281c40383930d7a1adc3b254a184ae0964a5048079cfe12142488369140e16542c7825704b2529419d94951e5a136c89e8ee51e3600cc7f5870100ea1abc14f84f910da147440354a58b1e38f2a51d16d0131528615e828f0d5a00caa4fc4b50991525612b82591412282c0194f2d9c7a15cc7874e7f890a12441b48a0704ae09647218eeb1cfe00cc14786af1da60cdc4e68f2d1e2a525479087011c860a3c7698337139a094c4ce80410d5e282427c80e90a3a256c8af80bb1c3d525627c853b0a720c52796ceeb051e3b4c72193cf10da432479694950b0e3c82a4ac70100ea525273fc48509220da45038eeb1c86136c26e8f151e42010c38080751cfe3b4c19b86d5227e21b479690c9292b47cc2c78e629cff3bac26e8f210e02136c78a80430d5a0af41608e7f1e760c1c70f81490a46457a73fceeb09ba3c8403a870109b63c542908e7f292a2354282549580ea1c0412c82551102493c1648e6306de3cb47a2c159027d39fe26d8f1509ba3c8429087191dd601d40218e1f063205242028407013239fc7a2882321ee4aaa503c25704b20a4401984db09ba1ab4a4a8e431e2a3c840218a071da60af417682ef1c3e3cec0a4852f292f1bcc8af4a0789b63c540218253066e282c4cf80e9139f281c79d84db1e2a1b5419b804309ba3c844e782fb1c3e148ca4b4a0792be137479084db1e2a14843028a07139e21d405d88291c3e52760348098a92b136c26e949106721b3c50594951c7238ec02494991c821db4379852129374c4c30254998cb21214a4c549589b6121432c80410ae6525478994998fc2200aa4bc0692779525619c84dd09b63c34367876d0de61814a49d12b121a1c72a48c6ad09ba136ca48833b141615cc76482bd05de3c4c3b68a12a923095c1298e391c7638bc36682bd05d60bb41778e371c06390401e852f00d21db4379871f121a244c87b882909d6026c2dc820d0436070c71449fb84ae09644fd89f70065523e19c8e2ea91b096412b913d1c721bbc148948b006613743568e3b057a1484176920f1c05522e12c8257227a38e401a804f00b2380c714852f251e1c7c2e089131c8e20a43739489043638dc1759482a913026c9e380691c4e521e2c48e3aa90b075413c53018e2a02249805483880e0aeaa40c0f304c551fe167845d063151f60db8463048951ee37086df0bb951e634387c903fa182a450c8a1116d1cfe39f8666a8ef0a4c1488392a8eb19bc9fa54739252014ca1f547183ea07ec019546f897e1a1c0fe857ca8db19fc6e7546b897e07a414054698d0e07ac14154678d0e07ac2be5465897e07e414054638cde42a2a30c66f2152517e475868ea8bb19bc854945b91d61a4241fc83f12095166330865d0c1511c613e834990c61a3a1a1c34908e20d0a932c68524ca168a854c4a101ce098a851c68118e53d9e8518f670a4642a2a2bc0db022a05aaa2ac5ab0c32171aa1fc67b287d514e1678310a8a311a41de839aa89f06bc20b544789320e84a23544d8dce0b02a25c67b21b10e6e1688310872f0e6c2448396a8931a140f286350c1550c62529430a88f0c7c1a25445859e1112a21c4bd077a0b3c9428394a88307bc123543f895a133aa1ec71305c150ee2da817ea8730134061543781020b7aa1ac3a5063e1d2c0798344a86715b406c5431835e09aaa17c6e30579479635991e4a7430c7c9d047818f0216daa16c433010a444aa15c7a7082550a62378428a84f15ec323868aa84b1b9c3718802a8470c7c1d28344a84312b4137541f81b624a2a0ec1810b8950562b69414a8370b648d35419825e0e4a93ec1cd24f9505e08180fd0065505609180d8a8270efc1528310a8231b8427d540f85a610faa06c1b70bc1502e38782e0a81316c40bf5407835e1052a02c2a52802500e3fc8364a8030a9420953ff8b5a18229fec10512514fee28986bea7f306dc20a53f7810200ca9f1c30327c54fd60c68260a7e710649f8c48d06c94fbe3a18574a7db191c2bd53eb837a133a9f2c0f309ca4fa49f28578a7d3127433880f3032e09929f3c57b27cb236c42e53e3809e03129f0c4e30ae94f7e0828270a7bb17749edc05b24fd4f661678392a7af1b7415d53d581d6045c1d1827d27a7052c41e8868a7a3019c29387010136456c28353cf8daa4cba9e6c22d234943c610f85bd008e43c427553cb8dba013c15e52958a8a4a52904c6db24114f269aa83ef11494f1e031814701294f1610d932d10de00029e1c04926aa43cc30753c180a6072412982690ccd431603f90c4a77f1c0416453bda65e05248b453bb82ee0f829dcc08125b14ede01d814922d24e129dac221001b026c0068000a7671c0c9d8c6dd0e654ebe01e8221247f48fc30753ad807249543de91d2a557170495553ab8dd2151c91145d38102174a9d4c6f50e414e9e37a90ce8f73014c3dc81c921d249129d2c0cd058a4e8e08c81d910110dde364803b0dea018c41188212256))) (q (q (ReplayFast.packedGroup 6 0x95c32f86590cc6096487b912b053e4a4c89e8f0d0ae614bc2744917a932052419d808d0012201c01a848509220da448d891f1e5a3cac78d805d1fd60a2c9c2886d10ea20a42ca81691cba018c48b93c6923f052419d808d090a12441b4891e933f21d4414800c923752640a4833b011a201c242849106d2246c48fc16f15f9246e03481491e5a3cac02e876d26fe3faa48bc03504a62bf4563895d1e5a038402d8805030639e2487cf1b0a4e3ca23b4cd01090a072a3aec4850cb2200a3a7c57321fd1d3648e912d09d102c62e083f519f100263a68807006a002405885a106721b3c89f886d10e2247c48d874f1c42014478b474f8b421b3c19c836f0922122c39b87690eba1d3c37c890f00a23cb44358f0c921f12442458e1710d63862058c48509220da41b7848b073202c448787370ed2249470189031c32245c435891f2426385a492c04f1d2d243e710804f1da902c6366803504a60ce489f886d10e221d448f891b225a243c7228e210ae601345ef8c99016213b2487c6cd09c61cdc3b4875d12061d3c37c94871e59225e89588928b43168402e80511c19168670a804f1d910026248848b0e9a0e541cc836f100e00d40048a73133e1b3c89f886d10e2247c44a85a1076e1db43b48f3d1c8a3cbc2c48f2300d24ef429387ed1e6d1686248848b06de052471e8e4510d61cdc3b4875d0df238ea004c49109161d341ca839906de201c242836904ae096489e8009029238f47228e6310d61cdc3b48e3b0df201a43ae850511aa2492004c05904b2095c89e836f006a0954004890f0ed2390c731833b076e224c44b85a11052240c04a8e75041a083c10d8e891e023b4e21991c09cc738e42918e629c871da412c8257227a02644118821104a43dc8a08895076e0cec71c8e290d9a4e7c95584e91c7e391c796948d0fce3902487c36f1c8a3c5c19d857319320bbc79e876d0a5e243a004c25904ae44f403480091cc6390c7918e7f8b123cba731ce3b0b1238f2721c76906760edc44985a1105e240c07b8f0d0b123cb24cfc0350cca197c32c866314e638bc76a81490ed20edc44988970b4220a44818ec900b639b470f899f0129387e12b8255041a086c1078ec71d06249e21982008e9b249c3a68e9694631a04238499f80d24a4c2c48fea8ee7491c04c474d8ee6249c75c873714e61da4367829f10e2246c3a64773933e12142488369100e249c75c876914e6196432f86650cc642c401a8e2f1c061b3c89f886d219228c43b98e311c23019c8ed47738e6e1da471786cf006a44fc438891b0e9e44ac4868875105221b4424828b003a007c242848f1c22390438482f91c6e387c71c8f2d09a6390c48387730d7e1b64723841307de33ea721c6f70df2392471d914b0b1238fc7138221278d387e71b8e2f090a123c02d8e2908220fb467e4e118dde1c7c28e852f0a5214c471c8e3b1c7e016c9b991d5220238a47158b6f8bd21074032820f243528c6242849106d2327a4cfc99f1c59284e12c82551e89267e4038051090a12441b489271d721da439b8a7304b209544cf86cf053e21c448d889512061d3c79689a31e8a39624d1c375028a0eda4cfc05104b20954764857319d232641ba80af027e3942058c0b11d02063c5b74927924e3ae24b4c70905c5249e12c8257227a201c027848509220da439b8769133e268c71c8e030d9a249c71882e30dda1c244b48e40940f15cc64c49a386761da464f499f8ed20164027825904ae44f401a82ab133e0cec4d18e151cea05245038ee106e61bec03383b711220b22503c25904ae44f417582ef1e023c4c10d86ef140e2524923800c940f122c247851d0a5214c47868f0f1e2244048ea87150ff6273e2fe844293470cec12985730d9a240c6748bdf19ee24741b9912d09d213b40cb8e6f1c0e0bbc2978e7c933f1da439b804f04b2095c89e8e391c061b344938e3105de39043778969a91638f2493c3730df6019c49382c8900f1214248836904ae122c12c8807133e0a3c14b913d294225a401989cf13460ceca488e451c620e543b483731475268e26e849104a6122c7218f431e2a3c8450383951dd60dcc51880f31345281e37c804305da0bbc70f8f3b0292148c03480990ed6491c94549cf9d6e1214248836904b2095c4cf828f006625a414b8807091652441ca8e7f1c21267e403848509220da412b848b04b2281c53994951cc60e541488033133e273c72287691425273e26d85731d4d267e5398253133e390c76980e901de273a731ca7304ae096412a89fb1c2239fc7a18ed306e60dd40208eeb1cc60a4409f80330282273a73fc9fb292a199412b865f04b215cc77e8e7f1e5e16641b984dd25363b9277ec66504ae197c12c8a0b052200cc26e85a29cff095c12c8255027e169477e80330d5e284427c8e7e9dfb136c5098e7f8ed23c5a708c9fb04ae09647218e450ed20dcc7188291142600ca539ca73291e390a539c33706763b4a505ca0b06ea0dc47764a0b8cca197c32c86631ca60dcc8994a07890a12441b48efd140e38ca403c48509220da44038efd1c6625a4503cec5067a095c12c94950ae63bdc77984db00660a4435784f90a96152418a89cc92d338cc77e848509220da412b825304b20a3c89e94a100663bcc26e85730d9a010c77a8a0b135a039c4b48a0714e613a405d88cb1c22) (ReplayFast.packedGroup 6 0xdc12c8257227a0024371828f04a61ce47968e6309a61b1c2c785871cb6033403192591046208487b882f219220d42758923023616e4771836f0eaa1c3c1718331054e0a9407a8033039239dc0c48197129e2022796ce0b1d3e10247578dd71e4e05248584f2784b2095c89e8e9f1c7e38e47938f2d1c893c9e12c8257227a38e401e86c71d3e1dac377924d1e4e242c71d9141241d3cb601e92189baf3abc74f8e0b1bae1dac7968e2f1c8a00ec90cc5871c764864a4b522d9c724876370809ca43352947904f2d9d3e375c3b58eaf1c1600dc0a4922d0b0e3ae26ebceaf1d3e382c2048f2d006e0524945921d1bae48647664dd7890a12441b182530a7a303c68d80f31bad4a2e37980691e860264766882912261c7c94586c10d8a3b2476b91df8a8e175427a4f2d9c7e38bc364803b1e4e38ec379806923bd3c9e74f85871c8a3c9c37781410e3e491c79652379a323a22916d497243b1c64332865f0cb2198c94993b726ee019c03180651e463b8c72d8e8b0ba64b64219831aa4373c347a18ec8a4334edc9bb80631e6e165472f4f2d9e5a026410680652427346471547738ee64a2a8d1c1491c7943fe0a48e2ca16300dca4b4f4380d24dfa793c5890a7a3a7c24884850916123c1cc8f2115d62c245058715222e47543fd85fd08860bac1b18b1d07422bea790c1470292389a78ac6650cbe1662777c07512953bae066814525a11616037922c88133a7c12b8259081216147018e15227a38349c2937722563884486825904ae44f470686c923623c522c2c5851d4d398e2c38f0c924f184c1068221043a3c0473a80591cc5161674f80090922095c242825304b244f41b189271c5e1b2401d8585121a244c895882905423cb41f1820d042e08747158e291cdf016c8d9458584b2095c89e8e2f0d9216148d88e451c76161c71e49278dc239bc0a4825904ae44f437089271052244c2c2809d1da9249e01b825704aa003404c820d0442085c0338ec71d06249c7614e95a26229ca737d385276e4ddc43a806910521d5474a87391e4510d60068e3c88133a7c2048008881f01a428344098812208c41490f712263bac86744099e42103c363840921ee243492690cf14e646c437a8e6f1d2a38ec7918f271dc6496421a93b91cb53a5674a8e3d1e5e49642ca8e5c9d2b161c2c48e4524b23992737cf091e06161c7824409807a1b1c27188bf09d6183c2dc8ea3081205240068099041a3a5403382531dde48747374e958812052404c8069001a085c106825704b20a4485882eb1d2a39dc02f8f429d2b094c12a8e948813094c7148e4708120324106822f0136019471550b184a609540a4800d0132083410b806921623a56a1680c908123a52858ce7721ea39a27a2c25704a601640e14f21881e380c7098f210de21bd47128e0f24060bac706938510ea44b47754f2180861b1c12b82530e42481c4868e0721ee44ac275860f279e16e47118e0d081201640e4440f8d8e095c1298f210e42481c486891321ee44ac4148f3b1c06381c02193cf09d6183c70685b91c46016420781c89e431bbc3798f4510463c8479d8f149e8b43dc7754f4389ba00ca79dc03d04420034796d4891c793c867108e45007a4ed2775c6f30de21bbc7758e211e2b385c2c38e189dd747e477587f91e8e161c7984efd8e7245c2775cf270f9e3c92731c25704a6196433181c32572070268cc25704aa17fc1014afd8d8e1b24779805d1d8929ce3788720940f1b842a384f8933f01a448bc2210135204e1f784211489201e12b825924311da636888128e5b007400f86d7091e198c39c872d0e651d763b3871c8b4321bc04a4183933e0a7a004ce9f00123ada058c065041e0252004c807090a12441b48009030602c43ae876900a229cc05a8a070b423c4478785570a823c4c48b8f0c940f0cec5034a738cc61964028804d0bbe02c419d8a730ae6347c57e8e7b1a3239dc2c38e7895fb16f47584a7380a23a9a48bc6cf0eda1bcc2928a728ed31d74242849106d2201c00481830162386c70c8afd0b0e385c48b85730b423854367829f225624343b48e1d0eda1bcc292871e81ef03340a280f69a33147c68c4afd900e00240c1848509220da40588e1915fa15cc48b4afd8a3a168470a86cf0a9214d470e8e170eda1bcc539d313053d245e40380090306121424883690162386419d858f1c0a05140b28afc8ebb12142488369100e00240c18e0b01620144753804d067615cc48b8e790ae615542c38d191cee148473e87e70eb9245e75785550b0e346448b891b9d56148475a491780a2013c02687e704a62f7c2428659091e198c20c85e519ee065c68f40b1806a380c028804f009a38e45398e2f122e39043f08e291c5e38e42428659091e198c72384190bca02c248bc6cd0eda1814895890d1c7a161c71d85210de61c7a0c1ce2d0012201c01a848509220da40a49499122e246c0c1891f0b1e398248fc0690eda1b0c29486f326d9060e03484d502920cec01a80cd123e398c789805d00b63b4473e828b053e21b44388875100a20c441480f503060252731c1490a461d3a48fc76d0d8614a437991a324b1246e01a858702920cec78f876d1236208c43d8893076e0dbc48f805b1cee163c72d924f278e3b8c107821b0e1e445c7458e4388663c0a48fcf0d0ae6349248dc6c30cca)) (q (ReplayFast.packedGroup 6 0x2c021e9caf307a62c3a070c7ef01c10f4e1d78b0681c3002432c8c9b04b2095c36b87550d761af4019803513f603842048e9f0e861244129848b091e198c51d83d300b21cd415583950bca249c3f687d712d611045058b1d195e32a46778bf11a8235a49f28d70995f33946aa8d391aae4f945f54ca9875e33a46718ce119d611342728f00963b339c6b083af1aa5249e28e85530a7e28847908caf163a208c41090f72282343465489271e2134367928f472422399a58ec099163a01a47814caf8002208c87b8caf1c7232a47234caf995e32a478b8f0d26723962657cf251e8e4ce47334ca9a55647e473d4a3b801219642428c9b04b2095c36b87550d761af4019803513f6038474f8253091e198c02f84131952154c2ee80c9041a14742a98a3b1c5e3b247668ed7001a1ef48fc4a3ba1fe28ea654c00913f6096412b86d70eaa1aec35e8033006a038474f87ed0fae25ac0b285a69477154c29f8a3b163a208c89593551e324f3c7234c9b8ff20022595c6f922bd2c7604c800100d2088478e4a3b9c6e3c0c7808ec700d21b549de4a2184b209542d2813e92d71624517896b165634346df83b1163925ae0a08ebf1d5625ac75849fb8dae1964331854927b613d43f6929681c3102470180091d3e385471086d70922122c32c866301c20f4c707839506e627ec182948326ba388c70385e50b8232a24fdc3d31c1e0dcc3fc8e13051e385432c86631c461cd44fd80590556381c2f285c107e234f24fdc25704b200cc4fd8a3b075e288239ac485091e4f5ca50805908290f4e242848f0e120bbc9eb94a111921e9c02c83b588b61052070ce210dae383465787550e6a038436b8e0d1a7632bc3aa87350daa0cdc145804309a6121424793cf10da0f4c70987f9076a388c209890707de1be486a8e1709ca14fc67a43d38cbe198c17c9203271e1fcc7128e090c16386c2f78c9a876b1fe4711877506471f5c71240e19c1a1b5419b828b09a638846ff84910496094c24582551c1e0e541b986fb279e30d46488bd710da21c418880e901c24324483889508960ed419182c707a612d424d93809a77383437687090e0e383c70b837300ea4f3c86582c8995f1b5499786d5066e010c4388875106244b407b84e91c0a16244498e1688130024204923b12d928e63f68a2f945e149c2918f10945f3c342968f1c945700ec01b8e2e92df1c0c515496d83123ad2204c18908123ad24b5c06922ba4832207c5e9081d10267058189090a12441b1840912d61f5c2c380090e723a7c38187651456163c1b788771e42154c71f8f1d1e72397c03492d492d7382c3eb85870cc6184c32f86070e06096412b848509220d8c89e80090dc60a3c39c8e9f0cb2123c3f085dd0f0e1afc515858f10ee3c842d2896f12da18544b54a2b8922122c3b2858f0725102612c8257227a161c2048e171c2a3874449c51f0fda386a204c4090a4614b478f87ed1e3910267868f130a4e1fb478841898012124412b848504b20624204889312ba44f41b1921c92bb161c4ae852f0a52398a4aece170a423852449ce19090a124412c8257031227e489e83630812147474f82550a6214a48d18f291c7a3e1c7f58f1b05160cdc9c28595251221b443a81691cba17fc414895d15aa03340318e8d25fa4f1a204c18904ae09642048893227a27e670c852f1e1d224e20481891d3e224c70c494f82de04fa449c25704b214c4297852923463c3c7948e3d1f0e3cbc7f58f1b09b61dac19b938510e221d444a8829076e0dcc772829126e600cc746805b016239e2204c1890a3a3a7c0048491090a253c1b18a390a6214bc29484091c7e38bc71c8e3b00761b849ed84f50b1238a42ea8f211c4e391c0319399041a083c9094409946a3ae42c4876b13f2102476688931cbd27e63b58ec911263962204c76b0b12121424786e1140e016c27a85d5083210247368e4b11270cdc9c28897134510263b58491091616241cc8149006e094c44983371ca20334031837517e203cc69d89f9031a10224fcc0f3030e28ac517880891271dac0a48037112620bc89593851ca20334031837501ea27d44fc8ce1030e2022449c149006e208c44980b113460edc7269373141528d6332865f0cb2198c9498a351e4528e64a78e9f1c0638847068a358ed61bbc36494932709253e0c48e9f0922095c2458259227a253c7018e211c2a1dac2908e170b1238141cc837504b2095c14784dd0066094c6578bf1054e33bc0798d68929f096412b913d051e3a7c29785291c723c5c786876b09ba00cc2c480591cea052401b8f170922094c24583991cb203340318375147232bc5f88a35055635040c3818d10121026411809483133a7c2048e0b1d5e375c7938037029206247219497129d390e0c48e0b1d3e10247578dd71e4e096412b913d051e1374019805902921244245858910d6390c41088292192212448990b10a7a4a2c732806312463bb438a91d50ff617a490c528b8ed649346b083751cb148667328e811d26248c0b8820f1dda077c20e9116a1633cdc9268f109e5b018c0328e5f0ff63932721c037001a496404c820d1cbe019468c8e4c929f052401b825904ae44f412a8f231e1a4934363890d122643dc41484eb001a02642dc820d00ce01947a28ee31d1639dc100821b1c8506267058e9f08123abc6eb8f270292) (q (ReplayFast.packedGroup 6 0x1504274873505da38b47538eb51d563a6c0a286c71dde393c2c78eb88e6b13a40708eaf015e155c28e8e9f1c5a22440a2858f1c9d13a600480e11d5e249448d80af017602d474f849104ae121412c84e900660a3c1b1873512b513a675780e1015e15040048925123602f405d85570a3a3a7c248848504a6254c4ab8e2d1d4e3ad475586c712b20d8c27480f312bd256617683031d363a8c03a896708a20b2a274ce971d4e012436a84e9279d224675a8e2d1d2e4ddc75c40af801203844488eaf124a246c05785a6924f256449385210a563c724accf0d1e26149478849279a723c7a448c25704b2224435686af0065224600480e11d5e249448d849104ae121412c895900661aec4488307124d224612c825712b200cc35d80090eaa38b412c825712b200cc26e800901c23abc492891b1d3e199424884850cbe122c198836305da25fc4488f0d1dc21bcc03a8ceb124a3b842c793271cb125fe26e8ee91e3e1c0403a897f0b1e4c9c730497f89ba1994248865f091633aa448c4dd0922122c4bf83951426282c51485211dc6396c791924f0ed622444d1497f89ba1244245858f072625fc2908ee31cb61bd499849db80da4a8a4bfca7514520ea45304959801203847578e9f09221214245828f05220d8c04e83951426282c51f49258dc201442a584f892373abc0708e9f09221214245891b051e0a441b189cd124a0cdc4ac8a130b1e0e524acc2911c62122ca3b8e2706e22742492c25313360a3c71780f313c1246e242849101c225640278363009a00d46868cef1d5e3a7c4928e2d1d4e39ac19b938510e221d444a912d23a63ac42aa8c971236161c2c48eb91c9e1dac4d1495984ae096401984dd19de3abc070800913b625644bf89df13c7246c753497f8cb2198c2aa80b913ce25fc75887f90c4617744f149db9d3e27ac1d989da9a73147c79a4d0d9d6a33be75780e100121994248865f09161b5c2ab87330e061c243838ceb872a284c2d144e9a1e613a2673c03309ba166a670ce41066e3b422d0c5a11c711cd639a8e2c995f199432f86590cc638ec19b9292995339841b88ee899373b0c1b88e5096431c0c3b24a219d86493c7684735866e3a5a2d0c3371d9110d6248848b04b2095409f8595072906262d0939a81c3038470c84351e3601a464d8e9f234638f40c48f2b0cca197c2cc859b144247fc7728b210e6a3faa510c0e1086a38640c48a211e55326e12b8259145644f44b54b2185de174a58ec733157f1fbc1884a218fda243a4b6ced51e124d747404735a4164ef221ac1891d6a1cd40048491090a1b5c21a873912da0bbc493496d8dae137439c9171091e198c91887c30f371e6c3c349098522242221ac73501c23a7c248865f0916198c21a82f921ea4cf491887f324060e6430592db1c32468c7948e8d1e6617bc10b8461157d10d64b680e1086a1fb470c87059e5214b478744358e0a10d42a1896d04b2095c26e8735052200cc01a80e11d3e3c3c7828f291e76208c87b860f0fc23cc2382c0e11c3110d60708e1901c2197c332859f0e6a3a7c8d1843505de288221ace9f01c21cd48ea896d04b2095c26e8291006600d4248848506c62c7448c8e2d086a1c145904b699e0208847884b219d8e08847664435886a208c8958ea7279e3a5a58ed1a30cbe19942cf8b21163a38b2590c48b091e2bec09791010f92110a58ec3371fd52c0673d82211ce52bce1f68b8294434cf40978aea93f7197c33182f921ea1f7c305496d9d3e038439a84850922096412b913d06c638648d18e3d0cbe199429c859f23aa096412b84dd052200cc02d913d006a12142478feb1cf20cdc4b68f29043a27ec30084111e0a0fb457a8b69025e07c488049fb92da3ca410e865f0cc63a34305806527321f44798496d92323a34032820f27321f9c798494f8916123c8a5891908851cd607087351c31249e1b1875492131b5c24786630e721afc3f487df0f0d224e04c916d23b51cd639a80e11c791cd639a84dd12da1c1c28e80e10cca124432f848b04b209544498395129e167a461c0671212476a449c0090dae124412b848504b21ce43aa873306c60a9c14780328e6b3a7c07091a312da1c1c00486d709ba1244242848f0cc61cd439c875506c60a3c35f88078f361f5c3c34735806e3b940338099104243248ed8f2e8e0b0cdc68e440982ca2b9a191c25704a60164202823b038103860c48eb508123a7c004849104ae121424582590dae03841b1828f227a1cd47018e211c2a1c144fd8e1706460a9c17780331c1e0e541b988931dd628a45108e048647388437c825904ae44f470a80430922122c399851d0aa63bac70d8e0514420e54464841d06461ccc28e85eb25ae388c3f4938d1c26230c70347059c42096412b913d0922122c38487070e0a201c707839500b20dcc3f68e071c4a385c70a865f0cb2198c70d86070bbe16f42f58d6c8e6b249c20486650cbe1cd438385a28e6b249c2488409090a03841b180090dae27ec39a4a3b9c623bb47718eeb1ca527ee147825704b2137429f8033054e1cca493c25904ae121424880e106c644f42c48a39124d25ae01b803d1c71249e2c4825904ae121424880e106c644f42048e9f1d4e3aac716803d00d205248ae8eb90b123aac37c920e8e6b199432f85a287a70f4c39a8af9074a2c8239ac3a10752) (ReplayFast.packedGroup 6 0x96401a8003007a00ec449876b11ea4b442f880810066136c3ea921a91eb1994129865f0cb2198c12c87d52525224e12982590faa3b522f8c25304b21f5472845a182323adc12982590b42102601a889283b3046475b825304b2076437a84091dea17c48af889380763b143eac3610221102620481d88be300d48af44099d721bd4033916283b3046475b825304b23b747718eed0ed63d0c761836100aa044208cceb7001202bc00b806103b20464040807f081217c444987d51dba38c47718e85006e1bcc04c8ee5104220a48a08913235a388c5038ee68fab002408c808108123adc0ec85f1112601fc03080af0dea23dc01b8e331c7638ac47a8e451dde45bc3628e370faa391a47bc6f50012018405780991042432494688f706e6457c77a48f78dea02bc8af8f229127002403080af1df639047748f3d006e224a2f8c009002e255c2f88e291e3d17c629485f0881304642c78009023202040ec80af11ee102478f8e411dd200dc8ff440983b2046447b84091d6e002403f8081015e2754379915f006e23d4515c70b235527560ec8f1a88130024040806106de275478f8ee308124a324eac00900c202bc4ea8e411dd200dc380934293ab002403080af13a910260048061015e220441484090131275671e8ee5006e528c94648f79e5614a478d48f59c8238ac7188e490a5223d2204c0371c5904660ec800900c2009c0578eb702321b8c2048f1f1dea396c71d80cd0be2496441090c9106a493c771811b06de0dd4791873923ca45c22f8c51d0a5e44bc78644098012018405784090a521bcc9bd86f30a52389c8c08e1c881300240308017015e3adc77d8e411cc200dc7148099104243242048e91010a3ba4380890088133adc77d8e611c82002400b8e291dd63cf405781d9011a0734045870f08120dbc8d544099d6e005c7148061006e0264410883524e904660ec800900c202bc75b8491091609548b98a2b12ae02644118821225645042f884d508120dbc1c982d90732021416881191df63b447208e611d220a2c9de8337019a202434b8c2b03b6141a08cc4d5015e00240308a2b0132208441a914122e61bcc28388f71ca238bc74180cd0232076c0ee89d5100923de057800900c2026441091410de6141c26a883510460a2c47b8e551c663a1c066880903b6046247bc6f31d6e4edc9b0922c8be33c7c77a8caf0c0a3b2a204c409015e28ac75b81d912ae525c004808d062a0b5c04280af00c228ac75b81d912ae02644109141104644ac0128efb1da239047308e91279e4ef477585f11e261b4c79e8f4111ee3cfa4abd1730012005c4ab8a350a5238a67148f2a946b3c7c71d852f1e1a487451a4e298a52149c2918f35140e3c4a670ce5124223b522d0c9571dea3bec77f86ef22bd10260ec8a2b015e10244ab8ef5292e3bea204c08d015e10248b980af011a05942d041d983b23aba2d0cae5074a2bba0ecc08d001202240ec83150916020c248839300c2005c75b85871c4216847748ec31dba38c46708ee09c4314d493f45a1801201842d08eff1e7a3b547228f1719c314bc9db45a1945645cc0048061015e38644408829013238841bf8c911c4a16842978ce09c4b3bec2978ef29c331bec8ed82c906470dfc72a41d98012020c044808700c202bc0468e19063207642c38ca906463bfc7798edd1caa3bec719852f26890c8e1918e251cca398472992a91cb1389670e8821105243244898e2312464d6479e4e239dd23bb49268ee0995314d489743238a3a44bc4b58e21195214bc4a98ee11d120c8c4918e75110220a40584ca99c4225ac7208e911dd232a478980cd0a5a388a710ce610a5e39620ecc0090112020c0438061002e02bc77b8e211cba14740468eb71e5627e42988e8d1c7a3b94a088f29006e03341b885d703b239e441080b09c47076479a8821064602c473e4e2180c2022469cc087010639747468e3d1dca387401b80cd06e234e270ed2591c59386670c8efb1dee38cc00480831caa022476e80611c3a4d142c38efe9c3b1474297912f1de5386600480830112386450585871c373b941b88e5c9c33122c0048083092202241c980af011a102251dca3b1db9385e286855c9c0b01547024e158a7e167a709c0591ad1383e1ae810e9c1b1b8426d8ecd0a620a4433282570cbe1964331825900b6279c0199293010a1bcc74182170bda46b4469910d227613f2704c1f10485381e11680be9c0b1b8c1b082bc9c0705440ab80089bff1b5c3aa4dd78dae4d3a6dfc7a7083135c603b92c49adb199432f911f001135a61ac942e8f7b1ef492a4d538dce4dc26a0c21d21ad34f636983f525c934ee86688029a7307644104d0d86e2085420f93c722da0b12677c6dd06021cca675c86f21dd325e865913e94eb015c8c54a618a461412514c25304b20442509c053021127ae0af804b0185279e12b82590522022401949df8daa01248b4913e92ff0dfc37d924283b30a3441a90c905920b1408c869f03b220124b3c6c30e3d1dce4fc87731e1d257e77b8f2f23b63b924acd0bd0991255e77d85291de9254e29785311e212526044933c9237222c45c48978c3e07547474891a70a0ede44b83b68e6b491c4a444e98dae1cca070c2170bda4f42057c0091d3e38b40a281491c9e01dc705400980123a7c0708eaf124a246c057851d0aae))))) (q (q (q (ReplayFast.packedGroup 6 0x1214247914b1232150c3f98411129e39e47f58f331d1a3c141f684231b01076638380170012015412b865f0cc6095429f914509d20c4423487df08be1fcc100860a812304643838017001201540298057011a3adc28e81d90a5a02441918ee709d21fcc18843238a5a046400b851d239a1c1c004805500a6015c01a8eb709221214245848f0646161c2c4886b09d2440417c87c90822253c2218e5f1d9a39ec79b8f0703e20dd41f6821b16f50c8e3828e791fd624643f986d51d1a3c14058886f2659024628e81410b4e39e404880930a3a47342f487051fd6452c48c86d51e663a340b887f31e0a4cb4211824b90da21240ef41d9802e002402980571cea3b8412581d9028e0ddc787424b843a0c8c78841d9802e002402a80571d92014c73a81190a3a473401a84910916076438289fb0b1221ac7808e5922020fb49e3841d2721076648c8e8900ca4e643f38f188233023475b849104a6122c08c81d90a3a49c47128eb50a5214bc4fc89531e1a092c00b803500a601544ae8e751d923c5c2c483990d921dac72c8063028e0dd45f88323012a230c41188211dc244ac424871523aa440415087fb0bd210740c381df1d110c8e106820f246d092e26e8eb704a609644f3918b02223b840aa833106c21bd472c8ec9120200ec865860483b33ad408c808d1d6e094c12c81d909ba092c01a803d007600e44f384050222176c47b424b83b20464191824b1246137427f89e700ae398c787424b8232076419184dd0496279c02b805300aa3c3c7798f170ed617c40a383778b123962125c11903b20c8c1258eb704ae09641bb913d0bb63fac7978ef71dca1b243bd43779de63b843b980671de639640a383770131176e370936886ef3bcc50588f484973adc06d824b04a6096400b80610112020c088918b11260d840a08e211d9202647008ee106ee3962191c1d902323adc129825909c6176c191801700c2020c4498587231604440a0833106c202644ef8ec5193623d2449cef711263b92191c5db03b20c8c491c5871dca019c53a85870b2a224e72e81472946248a191c5db0d8e138c0ec84dd02320234248848b072a224c76e8ef71dfe019c580805300aa39c418a93ad1df214f42c48323194d2c0612b825304b2462c019811102820a3c19889df1d89224e3b98a0b1126018c47a89d5828e026247ac82110524324489928d1c45224e72988930ef7019c4a54773811a045421a889302820554377876b1dca019c3b945db83b2137408c89e700a61dec74f81470bb639e42c48e4a8bb72c040a084dd13ce015438a80890d8e094c0a3889313aa1bbc3b5890d12264a3c89588290b7a176c04d810f11ea0cc42c486051fd52c062ca85871dee2bf60a38e5c946b39449a58e5e944339c40a38e4a8ef704640ec84dd13ce015402986c70ef628847388e79249a161c7404a2183b213744f3811900a60154363877b011a094c5108823104243dc89590c9109213ac45f8a350b2a161c7f5860506624e4a53ac5871ded28d604484dd13ce015436385db00a602342488253091628d41cc894922020c6c22e843314ea3b1477b8ef9054214f40cb8b4094eb1c5447a808909c649348588f2f243214f42f491d4946b13fc08a8893249a441a510c4dd13ce014c02a86c70ef61c5404c800100c6087447a859513ab224c9268e9e91eb018c7968e5c9127199432f86590cc639fc899477b802e0954486891321ee44ac41484eb01320004032820d0bb639a47698d191601176e2ed8e1e8be309547648e750d923c5c377871f121a244c895882921de00040588f01041a3b4c7444505a55614122edc1910541141676a8edb1dae1ce43bd86df22e110260338e9a880b3b2473a86e31c0a0d8416084050631076608c8eb703b210242828035007a00ec01c88f51d6e094c12c85f102220d847f58ec91cda1b8427e8a070bb63b347068ed714424584495450584a6096428288930282042a449c505292e3adc12982591e36462c0aa81111cb60cc41b080631d96026443786048a0b3adc39c850500aa005c1988103112644ac3028e969127168446792571d55168612c825500d2019c0318ee31cb60e3c09f450580aa014c02b825304aa043c0a0850510460264000806900ce01941068f0d1cee3b2c7718e8b0d8e4f147698f028a0b3adc89585051cea3b2436482a10eaa0fd436f8f188a0b43dc36394971cee3b2c9e292ab117e3c0c79287eb1e39102675b825304b23bd403485050812026441188292256244c2d0811115fa46c22d0ceb706620d843028ec48813094c12c84088a0b01a412982590282141401a810a8a0b050412982590216050428241d9823207640a085a11dea01a48c580350a0b1bcc12980551d8a043c19885048b43050412985a100d21bcc449918b021e00d402a83311daa1416302914d0a09224e37982530ed6224c8c5810f006a015c02a83311d921b24a4d48938de601a48cf924c8b43094c791918b14ea043c01a80551e1a0cc4765924d226218120ecc11904ae094c12a81d90522168444994971e461bbc3b589d5249a1b1c486891321ee20a42758099000216e40308065041a3a2c10084331e06086c8f68e7693ab3adc12b82591e1a136c02b803311ea01849be4957866204422f8c25304b217c4085811102aa23de1b08fea91270a4475b825704a6) (ReplayFast.packedGroup 6 0x1b5402487de871f0e3c224807d100f1fec00483771d5d1f5606080c3047a0c4a224c0911c161fec22487d5100e0024332865f0b3604bc8c5480784aa199432f82590b36380c09f47d59ae211263fd87d50fda3adc248848b124a0ddc224800900f601dc1c9886b100e3a7a435c0771c9d201e03d89e31d364c6c1b880a316111f561c785550faa1fee00b804b00111f566b687d52315101603a84048fab199432f87d48fbf4aac1fa930c8fab05442cd46a19c363bda1c7c0911c150dde0af918a83b3012436a913e8233199432f80770b45024675b811901220ddc1c787ed145e07644874449828210d68c580ae871f024408c8eb70cca124432f848b09ba279c1c7800901060e4c449859f09ba02444f3838f0012020c74f8eb70232122c24883931126282c0438377091e076421a8ee11d0a14b477387dd0fe611247788edf0846354221ac1191d3e0ddc26e809113ce0e3c0578009010e020c75b848b09220e4c44981d90fbe1b5c383851d086a1ccc030808d0fda1a841828b1c8d431a842968f1716d2230a350ce8f1a1a3c1a21ace591ca63994726852d1186085472f87f31cad10260418434871f0ddc28e8eb709ba02444f381190e0e1b5c046825304b21ccc0888361157d0dde74f80911d6e0464248825704a6122c12c840903b21f7c1bb84dd13ce14fc2c483930b0e282c512803300c2021c1c7918b0222050419883610d410e3e24584910726282c5118a27091e02bc04c88231042432441a87d51c3238c47298e85071e1fbc21f8d468fab199432f86590cc639147769133274a3a4a204c40906ef0ddc75544098faa3a7c04881191d6e13744f3921510d623d421a814108123a9c26e89e704b2095c019828f0ff600f404c88212192476c2ca88068ff71fec77048f589ba02444f388f500ce018c72948f58916137404889e709220e4c74f8afd04b2095c43580330faa046475b921511ee3964770837111ea289247bc09109ba279c08c8eb7051e122c24883930e0e3a7c36b808d04a609640888331163a277c64d88f58e6227423fdc25304b21fec761486b8faa046475b921509ba02444f38e9f0922122c0308083072621ac449c707235521ae57e8f0f12be00f4a51480784a6096476a8f170ff7255c4ef47d581223a7c1bb8009015e01840138f1b13ce34e21bbc1190faa0ddc01b8eb701221f7c71e47d586ee00ec74b8eb70122094c12c87d48fbf00ec01e825304b207644b587d51d911dee1778e048d433a9c4ef8e9686ef02441bb918b00d2050404c882322563adc8af869714520cc41b0913f1d2d1416013917e86ef3adc08c83770012009436b8703004e1ce435f848f0cc6201a1c7c0cd27450dde03480af0132209c453882122824324411800909aa3a7c0488eb702321b5c33284910cbe122c32c866306ee0e641c78709010a457c34b86a10df239148998e93277a0334670880905de4e540b882e107c625b420e821508a90dde057800901020dda1c7c4ff1476282c9df4377a3fe457c37c8eec86471b5c248848b0e721c0c39987650646163c16883928647199432f87650276166a0ecc54924fd024674f8017001201540298057006a0464248848b01220764384832306ee0e3c1cc82e305f21414034877b0fbe086c3fd809b0b4220848a08ce08ff73c5c72c8147266d1f7e00b800900a600d47408a2116551dee7848e570e5b1be49c445a18e0a086c8e488748a0b3c3473b8ecb1cb63c0c36a814727890e3e12980170012015c0298091064604641bb838f0a0a043c1988055006a3ac47358e9726963a9a282c6650cbe05542cc438f8232024419180170012199432f859902aa154c2d34377802e002402b8a38864704640ec87090122005c00480571d6e199432f91ab071e166c1bb8a2f1d6e04640ec87090cbe199400b800923560e3c048801f0dae166c1bb809d02061684198890900aa014c02b80350fbe208c89583231cea3b249cd8f0086473adc08c81d90e12197c3328017001246ac1c78091003e1b5c2cd8377013a040c2d083310eae01540298057006a0c8c0a38a3514410c8e19189df1d950dde2a9872c86473adc04c915f10461a5c37e90f7225644fc76485051cd9076619180911d6e04640ec877b1dc9076600b800900ae3b847718523006a3bb40ec86f92712394a191c091002e002402b81191d6e0b0c0338377145e0c8c3bd81d914161f7c41090c923b60b243808f228fbf005c0048053006a026404d81471442087472f477b8e7225ba191c0170012015c0488377145e0b0c02a8eb702321b5c04683230aba1c0c58e44058e02489a1bbc7ed02310c8e1618035002e07641918e5b25ba3992191c067028e026441090c92282476c8be8f2283b3124424583950012096412a8f1502aa04fa048c119011a3adc04882c303b23aba048c1190e0e005c004805500a6015c75b8491090a197c2458659091e198c0488e9b064614fc8a2858910d613a488082f90f9210444a7860b0bbe07c420283771d923c045b48af286ef0ddc3bd81471cbd0dde10e912686473a6c0488119002e002402a805300ae196433183230bbe3c3c73c8f2906ee16f417c8cd48ef73c447668f070ee71b549e247058daa4cb22f8c5f1156e063c56545f1832e06445574405802e00240298e6a86ef3c3c73c8feb1e0a4c3c7944323802e)) (q (ReplayFast.packedGroup 6 0x126c1d384b30ce639cc1304edda89635346bd83a7184e126c76a8dee9db70cb48b34ed79236511a76ace7312013b4e0738f729da30aac2084ecd8556105a765c297082534a60c081b704c2097433980e71a5138ae24d8def1c5649444804de58cee3792707c803082e1d0c7074ec9836610426f2c49b1bca24044b78d229d8f126c4804ec58656124a288c5090b390e560f785110c1906862728578833b121c2468394800b0684002819c9d8718f41224eb790b20eb475b4eb9852e105a75bc8b50995395e14a8e569d6b07ac1444eab8e864c82753c32909253a6e25182b30f52104a749c1e725053a4603b80c29d1f04e48d44e8d8c5e16b48db4e8b897609f2744c13b24a53a1e12b83d921b93a1639587a90fe9397e09b8e5e9d070ac40d984169d030c4c03d831a9c67045c25d8e329cff222c42e4dad980224046d64e7d8562463273dd197002e464a73cc08505c539de0d481b9006539d685e82769ce722142654e7183d20a22736d0bd099539a6252919a9ccf1cc498a4e018c6238026bcc3a7076635e2732c41508263d142494e51891a120c2488e509cc72ecc0ee8b549cc3123424184129cbf04c40194e5d855a02f418d4db5834a00ca631c57d21ca081a5c7cb8f1b6a0754631478787b61e1a72dc413082a016415e4d07844e214e42988ba96eb341c2288b749cb3128c0de867904e60d8420b4e5787b200ca72ac4a321ba43a41ed86be9ca7036c1394e51a1d24b242494ced874e0eb46764e4f80aa4c526a6c4b31a99393613884cf00a6464a725c8850999392681f900a9a9b12c46a64e4787b6124a6f2cc1d1202379270dce1b083139164ac8fa29c8742f426243fb89460fec99d4e4180ae13f2656c3a7195938fe03d82de9c7b0ecc1d68d329c7706f41394a218cf2288271cc5af0bb938de865925c9c671a0c13e4e31897e124a717c1cd048538ae25984b11af6437c6dc4e2980aa4bda55fc4a5157d389e0ee868304f538960db85e29c4714342ce4e1f8d7e1f1c16d84409c3b0f5c6174e1b891a0daa70cc36706d60c941e44e0f852e0d0a3e3c7c30f8e1afa706c4a5099d382e152831a9c071a142cf4e018a1218326c0c4bb27a935c6022939888070bac201486b808a21aa4bfc06d12fd34360338d0c92cf1bd44b3491780ce245a4cfc527133d060e02081829adb14ac9d64d4780924c1a172c71505c934e6037923c9a331b549884ce780da4d12670c52125650ed63d583b48bef19fc2fb448b8dde122a539c6c514e50466369811894c301a45304caf8b6a5122655c683290902c601c80b08e9f05143a74ca7894a501a64dc49f27e9003601b800c985f128ca004c2b808a4e6a5bdc6db26a12da602493049657011c985477980da47ca128c7f70ef105ce128817286b708441ad4b29894228ba3efc07d0fbd2c760b08e0e961301249ab4b0180ea4efa57ec70724112bce29691f895db011c9554aeb845e50b2569c07927992b2e25493de957f19e49f5435585fa0d5244bc08726e50a263448288900f1b8c44b44018802201a332c6e50cc9279e26e89e6956f017497c4aaf860e4f2a53ac551254d28ee04491d4947301748d74a358cda1a42517c675290128a633a92512901289e33a84c9110a5202512d12f24e20d8a511c27128e60432510c4cf04e2033c8854a0b837609ca1dac3d7037a0ed24fdc4a713f306dc3d7841493bf0b3c8d3496f8ce642a2480c67512010a26260813d05110e561ec839492db0414a18496b83a642d24afc67f0cde1a3a4aec1fd2541255e34181d504f5254e30e8692929f1a2409690c28bef18542fb493f897a4f62493c7ab2819248e0f484bf087d0e561ca8399019e4fda487c4a308ca0a949f89400921302048c8490181d2098a47bc07b05e6030a47ac04f05fe35a244bc05506c20b0236fc6df1df90b9e173857c912700ec36490d690d716fc1fa819e900f05dc3bf47fb80ce4a323efc54113d51a8687b912b1199199602d92c289171b0c93d443580f60bec49f438f8a8a4a9a1bbc0490daa13aa191c07902ea08b4103411987ea0a82057c6e123bd02ae20f82ca81231b1c295894a8013024470580ab001201dc7014009871e3adc004851d100e01f405784e30232249a057ceb7071e201c03e86650cbe02bc78889250b3502be75b838f01560024403807b014601e403e8323124a02ba191c65f0cc60e3c304848b09220e4c78d86a11d1a17b465540af9d4e3ac428f8eaa801302ac3fd838f0cca095c32f8259015e00241bb832319ce3a7c727848b052251dc51283711d350c8e3fd866504ae197c12c80bb19ce122c148947713a23a6c72783711d3d02be248865f0916198c12a807d014a01ec03c80a301420e4c3048ca7185e0c8a055c7fb0156462c00440ab815e1fec1c7865f0cc601f403d80ab015201dc03c8609086a122c248839304aa2b9c5598ad315da0754191c8971d0d02be1c78eb70922197c24586630fbe0024057807d00f601dc03c83930c120c8c43588f51dea3a1c77c88930bda2ca247ac38f0fbe0024057848b00f6124403b839310d60c8c03e865f0cc601e43048eb704aa224c44b8aeb014e4bea44bce8506e23932449c927124a1a82435c07d0cbe198c03c860904aa2c245738b0d15ae029c44b8ab486471f7c004807d1d6e0466191807d02311f7e3fd918a8893) (q (ReplayFast.packedGroup 6 0x2d8e795819d028229cc3cc867b094e0f8c3d388031c0a0f2c5b18fe5202a1fc43ed86d3201a405c3ba8791125e24dc8a0881717c63d3c01d82a08f3305040ce810e8f271e6434c879294273b145094f319f123d7c0a18fa89e5312641a04f258d12438a784c5a30a12169a321c4a70c86200a766c41500b2104a509ca131d993b7e010801702193b5e20982ad0ea92f465e8810904b2124a764c2ab1d913b4625387af0cee200a74ec04b11ed2d8e5b183cb20093996075814e9c7b1b7436c84169c5714243428ede9a4738f468a83b11ba10ade0eb81d3190d06e60dc82b7082d33b619594328f3f0f5c3d4879f1c3d336e3b087630d7d07e60fc81f30065305e1e08085072530060298055082d2f46246832b0212014c7684a73993a0ec466d43c19e620e62068c0d108ca06746008141078229cc4948bd11ee529ce0ce80d1180205041e08c170f4e40541f187f10fb61fbc8069017201e1dd43628791125e24c48a0890d17c63d3c2988a7297c7031c784851d00c201f48f59008931f263c5f180e91a452f4664e80e717a1305e06889fb08c6331a5d3ced71dd1263e0738c1684bb16d433340d1833a30044c7825d0cf612940a087a710060f1c6bd944b157e24a475090051d3a036c0688e2b174e2dd418f8dd309323ba467688b496eb2dd468a4e2b87ae12fc7324dad8d12438c6d6498f8282097449480db033a30042528d7b131e38ac18f83c71ba61e9c24c8ee9116a3a8474e8cec9dd312642654a7f8f120604a2a459f8b3e16742b593fa83fb12fc0fe4a7d94fa29fc01941bd8f5619e40de4ecd8dce4e7420846e788221b9c20a4e81897e1102707c6891c1d396e25281b9082e01541354e35897e3ba2718c3d71c6133b64448e81101d30066768ecd1ab529661138181287d222e2098493052e0c741a041bd837a3952321c4130dc6396a23ec64d0ae9097612e8c26879b22c42bd425d894e1e9c0ce8141049a35ec76683c71c561284073831f04ba29641e68e3510061d0c1a2888d111620748548643180212cc23e4e35863e039c2508ecd049a0504334885f021e38d46004ecd874e0e8c68a4ecb9cfe0d12715c19d1a69221e0d98ecc867f01fc100425d8942215c443825d1c560cfa52cc4a10826105414b818114b13ae618f833e9d030f34765833e9cab18b48604a5994b20972715c1811d7130061e683d7115212dc6d34ba7896e36e254fc6891ff5202e405809a94b339fc19f498f897632320dfc85d11160d0a0ceccdd08ca128c6008cdd054a06fc12990df0cf61e9c40187510ea6513c617819d14ce296454f898f07662e9a0cec3d9090e0a5419283b91e4a128c152836304a635e40ce87031ca9300666e8465094606fc3d38cdd054a513c61783d71802374a6bcc0ff06ba3a040194d4d977211446dc4c019af236e45dc8ba79e76114480241bf984e3d8c3a987a719ba05045d38c0108ca128c19282a507720d8c61781bf090e0f6c8c6810b1e524442600cba719ba0ee42518325054a0d8c3d38f2b08ca0a94617841707b23d1a5d3ccdd08ca3d146bc849b0f4e3cac66e8c2f091e0f5c6a684cb116a21646008901174e11447154f459ec61d0c3d38f2b19ba0a945cb8dc50cea03a47a28d5b0772002486f8da71f0e40fe42b885d2176236c2bd8647050e3e8c6374f458f4e3714074867519ba0a947a28f879e42060423284169e8b37441d587a719ba217441e814b022a045c63786891e893d8e3d38f2b19ba128c401867708ca0a942518c2f082e39841ec836b1e8f014c0e14f45a186121c2328c2e9e8322142644f3f864a0ee41b24f358ce63cd279ec1e725213cee33d892906ba200a79cc07922292d8e5b18cc69e6f19cc24d8f35831e0982799c2dd07393cc63b188c907253cbe0f6941a9e5b124c1a884129e5727ec6e94cad995a331a794c393005a3bf2793c4fd2706015c1b14f2589460ac47724ef589460ac477a4f23803e00c40e14f2181d2097a70ace150b453c7e32e8f1d81fe036278dce8f25211e1e2d987c10f3e1e1a78cc6350c193c5e2908f629e2b0f5c21f4f1389ca4282788c57d00fe430a787c4a30372041c1354f0d9fea3e4c1bf9012850b095414282809e13012c05f4f079d1e0a02782c6530cae168a781c0790401166628486850b313c0602580c09dff16dc33343fd87fa124a491c1e91246110c38982e301020a0277dc4a3056206e42084ef98fc20c5a77bc079040d3bd602583629de7021490f4ef180fe0352777c07b11913bb628e87209dd701ec90b4ee983f2503a773c7430ee13b96083836283fb1f240fe84429c7719e471d4ee3a4c6502c88082df286e3b8604292649dbf49a43044edda87a440416f80850c193306258845109912d8e5b184511981383e24383d91b5b3a3c8614c019802126c6d64de58d0a28ea694c7ab194f06dc20b49fb93f6512c69a83ad0932129c3d38467184e039c6f288b51c1e36e41eb8415082634a414b885d11160cfc23b8ca69c1f119c3d38d35184e379445a84991db9379607383ad0932129c42c88891bca34a470749fb894e1e9c23389fb035e19eca27827306c2200a4fdc9fb0f4e37bc2338e830282309c0748edf1b72437c8c58e2c9dbf37bc24d890110b222d476ec4b1194f132c1d98dfc93f7119c76e83d70f4e129c4fd8ca7082a06046138d7b1bea) (ReplayFast.packedGroup 6 0x12cc2588d50927b085449e52e58942098a96ec1f1245d4b6e3408c328f9b1f343fa52d98c7a18d428d4d2988ce34a2545c61b0c422a2a96acf4104c52c360d28b0ca5a31a0433f8c8aa353045c8d452638d022b8a902c4b512ad454625a9150960b2c1456b4e8b822e3a2a8cfc6850c11196e32d919e90c7218c348516f8d02516a7a5c29524093d268b78f491e9605247b45205891a0f6c9024abba4c62aea09fc13f1f35386e3d492d089ef386c27b52d185661baa964c49b1f2d4b0e2508260a573129c40152b38746345a955c3a7075a33c2954cdc10c423722953c48708fe104a912d2250b454a8e349864109994a86014801b02194a6e2b98f7aa4f70a3c93d4e7d89460d9473e8368a52f19ec4014e3b894a38ea949c09304514a3e28587169c6309547184a278942289a593c1c3082d2aee5938abaa51b0d84a27528b9cee133a944c0db2507126c131527b85260d9293ac66d0cd6370a6b2c66d0cd63592931c6270c422af2929d015200a3d3c4788ff4a48f01a467051a3894a39dc72b91a2a4871d0c0044b0d8b6a2c3291ed23d17ba0e9c5eb523d875a0e8c5f552378cda19ac5975233a25e13d47c786e5082d48b633d8e4ca44f302c6e380e91645486e60f8623169148663118dc8982719bc336866b1825386e02e8e1a94f719b43358a7aa32346448054eff87b20f6c77f5217894a395c20a8413051e39da90ac9450c0d1c4e1478291062d1a5623181b70d290b9e389894505cd483e147920e84f31a0440f8278a42730e45948bc2961b0f6498e4b05960a226c586413fa016051c7ab40198032005c09f4db580a636d2907c2910621483642c8b28a4173f9c19e9022a413128c9f95203a0a61bcc81d4e418dc239028fcd00d20ae3ffc96e903a9e93051c0a28f48a3e73e6c7bd81431ead47b603e804f0185218e431827aa3bf1a041a4827aa33733fc58c946117fd02ae03880aa9c37128c02b805b1c3546467bd81491ead3c560f586330c11329603f80811e292ba68c88ae8992b42ec7d14ae9994a2ba464a5191a33646428eac919047d474e34084b523931a44431827ca35f256413e51a9897628c2426c6fb1099469e45986490c9622a284dd08b20fe0dcc84d4ae987462ba28d1c273006619540bf44718d0212d4238519f8cc2168a8c8d19115cd466e1d683a719212c9e3118b268be719fc2f9519187422b92565c6791595463650991fd1135462e09694688393008c00b81c8910b2ca44428ee8837f03cc3a581bf1651462625f894ea30312d46464a2f81e61d2c51742db85b61d8c1cb517f859e50625c7c1b104e50ade15b8b8e8b4300f42d05173813621bc89f517188be0b3c942893e9cc7021488b433fa2d20cfa15bc2b71cc53b961538ee48f07041c0d6826a887310e43c148a1896222828b7cf731e9e050c7c940bf809e02fa8b4c029004604fa8b1c5950b1e156a3c1c17b0f060f82352d43f03461a94a3551618cee17728aec11528d544f6393855ea2770a1c6bd4a0b8cf212a40838a0a983b063460e51338d0e475a0cec3cf03390fe624b83f8a24f0f744ef46a5a8e6397a163c28d0d4a0b1a88fc35d078d444628a808aa20f1f042d986069e7b3a3c79e8032a1ff0644a2a4f09863e127440749df88be277a701c6851e12380a879c0190052071a872d43f28e6071a86ec889101e0fa41a050d588a6392c64d47698ed2401a721c44d1c851a5631c8694a18312ac24948a1889a2282858c18d03823ed20cec49f033a284a850c02b004a04fa215c44f085540fe02981c09f530c4c7c4d23306213e1e014801b02153d8e014810a9ebf169c2cd4f4787720c9409e893e9dab126c76a4f4590b2284a60ec19118393cae2298f4119353b261478291062506760cb819c9d8b012c0854e7f8e861dba732c7a51ca9389e2588db89ba307541134d4d8c760912691c5ab0b8928bea118e7f145d34563988318988324fc24689de981311346dc4815830e064c40a4be385b20e4a5e8c3dd09252dd619290db06ca01545b1c6dd057d1e761ef879d23110e061c0928494e71f240f888ed12923c62470c1f10d0a4762450c8e111421312509c49f0ce6065c13049fb896213224c7c04d0381226e25c8e268f33216413042ab80ba4bfa0cec89b07f1047600d8023017d03460a0819d094e0aac33d80d1023a12f41eb825309260cac51142ab823a116c068811d097a0f5c253819d0282284c3cc89fb13be0b3c22087a7082a104c14782ad0556044c33b8a73131e38b2539c4bd23f61f1c3ec8a6789c2136c2ee49fb8282067406884a7023a0f5c25e8a1314e60f2c4c78f728f3305040ce80d1094e04741eb84bd14262d8c4ef8ec913f607b40f18a6714ca1e640198e2d1d892d8e0a0819d01a2129c08e83d7097a284c0ce8a7302820f2c4fd87991ee5284e5aa810917a209645094b5580aa014c208411d81a20a1c08e47999a2a039c604411d833a348c08e89291e5605044c78f73079611947ba8b751a9a067408e8929131e3cac0688b971812369c6e88dc50cea1d2c81f8b28823b36e479580db0f3219ec3d384a710061d0c0ce8d23028251cc8c9943f03523b7c100810d1ba6032c5b1846501a20dbc5f18f951f9a133403588b511722224456883d1e8a31045aa8c7d023a0d0c73288370af2024c3504f4583a62ee25f1c4511771)))) (q (q (ReplayFast.packedGroup 6 0x136c2d2855a935b3f447de8211203919a633489ad04a6438a84dc66f09364d4284cd45f14254256337866b13613d862948f60a127236c47f43498c3a0d24902508f822a474a320c6410991422e90688faa11319bc41d50878d1a23ac67649ad8cde19b44d64e258f5618ec71250858d1241b214ec4dd09c218d4343829ca10313947dc507f89ca40b283dd3c51f7d41de3d39075894e1052839c6770bc941c63ee83169e2b1a1c78a506f89b6138433b85dea0db094c33d90e2a0d71194834c2a5082d3eb647586929f4f416480f83ef1fd92a5634089ca8c2f0c1c15f44d195122a744e589b914e22a4c52989970ce212d498342c79396045c521429d83d6182204fc09f058e149414e84db0f2a40c2163c4db053a1374815429d813e147c29584dd0f2a40f204fd04723de185c9ac830f05f60c1c18692eb09b61f843eb809f211e422c835907b2122424c024807520d1027e9ac87d70fc247bc30b830f05f60c1c186915525d6136c54a8701053a01d4838809f10f644ac163906f212a429c367932c858f47bc30b9359061a0bec18787d725d6455418387e1152a1c0414e8075013e21ec89584db20e213443668fab1f4e41b483a90770eea10842c782c720e53eae19c81d8813f476c1648fad013e426c2c78faa9f5b42b42c78faca0e342948389063213242ac0249069a196027a14ed2eb23de455430b9359060e0bec18787e10fae2a5438084db0ef221ec895829d264e429214ed2eb23de455430b9359060e0bec18787e10fae2a54380877910f644ac26d907f0d9e0ce414e9069263a425283fd1ef0c2e4d641838feca0d30ce49b84a9589b6420483f9069210a421c84486d500924db41f7877515294fd632984cea2ab455428e85a6a2ab4bac8f7861709b645548178fed0a420c1c82951558c2e058c80692eb09b6455430b86bb0d5a1d540ac91ef06624bac26d9053205e3e7417d93711ffd4fce2c58666a7e31bbc3ae535989b640bc975852120a54bae26e903aa3df137481d851d0d6a1ab439984db20a64556290902e9ecb294c4dc81971e75185e8f786170a4e4d627a9c7a515152a3602491548c2f47bc5468f5309ba147c2958f650fa21e949758616a2c30ef40979170952b21cc4998790951b3d4c5458a9309ca2a22545c4db09c2458230bca8b152a185c54652eb89ba13849754f5389b63d4a9acc4db09ba14b481551ef89ba136c817903b0a463d62431c6810972218a71bd1ef205121fe26090c28f2b147435a86ad09ba21fc71b87330fc21f5c3f687ef2086411481d901b0eea14b47aa83071fd20fbc3ca50cba1964d5271bc87f0a3e148c28e86b50d5a1f5c3f087ed0fde3d6482c905b203e1bf4399830705f63fb47ff804900ea108471b935490ff147435a86ad09ba136c81587330fc21f5c3f687ef206a40dc81790190eea1bf42938f5305f63fe403a842124ba21fc45593589e2f14bc78b53eb876613329f2c8fb0d254f662d293d8a7bf1cc405e855ea7b3137426f868927b14f6e42d88e70b894f66096859aa7ab1a3c8b9c67f153913b62e084ec88631b3c8b9442d886210b28bbc6a70d621d523cac6d3009245dc3ca51c380f6470a9e8c14301294f2e03293caa79b1b2438f53cb8076085404d52ff819a050c69c50f9a41e27627e7c5c115da0fc487c45ef8f5e4bfa2f5c5eb1f9e17bc82245eb8bda17ac7ec53c5a77e3ee42dd8fc6a77f16fc2de9034a2af05c48ab53b98d9e4db29dac63b0bc54eb63d28ebaa74b012427550ed847a0312703c0791c0d433e30790ed219d47b62a0816323d94e8e0378ce090230864408539d883a17a4191539b92164504530c6f314c14e6603480390436026a4a3c075128d4d6e02c935aa72b155411c939382c6031a9c8c8c12713450453053818e061cca9bfc915249d273e91889cf14754df6032821526e549ae935892aa28701fc8a1512180ce050c890537b82a6464a9bcc6c321ad4dce2979378a3bb47749b0475d8d861d721b9c7c50c0d0b1e1b98737058d4dc63808779219607629b6c339227d4da603d804f05da030a9b0c6c70a4246c23cac5bb0da21e529acc5eb0dfa1eea6b4c3011ad14d5e36e830106b20aea9a8c4b50d023e5a9a7c03d0d9a13aa8aac6d522a90a8e02286d3054506661088171008e06628b9c33922e5179e03c804d0bcd4d2e89593549147228c8fb49d78a3a13e24e9c9d713b211344e9524b806e492a1abc30106ad4d1601d8098a687085c2f686289c9f019c04c435786ae393a99ec557267945ee380917a9c0b0c1c702474d8ae6010c3a68902a67b0c34399533b883a3bba996c3ef06720a72993d071213242ac0249354a2ef45dc150532189ca171298ec3ef214d4c6e02482a29ce739cc85b53158cc2195c2ee41c9839250e28aad15509d94c4e3e49230a62345dc3c9530b83a612e48ef5307993647f44ab5305875e3ba297fc3d708b24fe297ec7a725714bee3b7881b11fd4be63378ad0898f0ebc26352678c821a4a79dc49f04c13c862558f3a9db719d4790499f8076267a74ec15d1d39221e2318886876b12941da4119808a0462676c49f28e91d8609a8cec89231d8476d4485892200243a1848506d121e603a8878a2f3128ca024dbd80de499a5cac4d322f128a62508a2897272e546de862317252e56313862117294b5624d92d4a5ef) (ReplayFast.packedGroup 6 0x137254ac325152a0eec26ec39321b613741b14135864a03fc09a9432a1c3119c1214e6f8bc239bc2ee48538456214c26450cb89ca15d2862d0bb216942f68498574992f00ec0338c9724b90d7e1a8835f092542b69aa877510da24e43dd507d8846107c83e4fdb9fbe10847ed40a9816602a401950aba4d246ea852c7c903e23c6238dc6f30d8e148438d4e1f808613aa00fc0cf00a6007a359d0c308fe09c2358c6b108b60f5c35986a71c3d392e1d68e4b21511e863d086dea12b1b542de93a493ab018c4ea470d8e721c3435f508f80c600dc9e850858cd61a3a840c70f071210b4170507382aa464a837c0571c8213f43728802803f007c862506d803e4a2a819c01f242d3d2e00f8f4a9caf007c72b4f9f803e468a6dac01f1b6939de00f8e7683f3007c0fc4f3d803e3cf2749c01f1d253c6e00f8f1a8d4b007c352479f803e1e7a66dc01f19b5167e00f859e9e0f007c7834d79803e35e2707c01f1c1d3a2600f8e889d1f007c7474e5f803e397a728c01f1ca1288600f8a209dfb007c77e46df803e1b7a70fc01f1c3d1f1e00f87c69ecb007ca384f53803e4422792c01f22151ee600f87b89e47007ca0b4e91803e461269cc01f1f3d1afe00f86be8067007c0194ca58dea019c364803b194a497469c809b089e4ba49d44d398d9246f2652c6f50d9244625f1c1591d212d56028853b09f12ab602c9302954f0ba49804a9d85fe47b230bc04f0c2d1ef63de939e952701ec1799240951700ec032809a94f705d4116804d0d411d7637791310eb929e689890ee94e30cf46494a67889a27ea52ec07b05f64902529c2f32669290e0339344943305748f449f39e1222d24e5c2f721d926e637993cc93630c249c9499782be3c0232fc1450cbd25f624d866f22de098a4bcc453215522460c7825e90ff0ecc7cb4795803e12f419283d721be3a1c12c848516aa00cc6528be28d77144c93246b5891a120c208465f866e22422c2c0cd1a71137e00f81012489137600f86e31df9000e2c2800322bd0f0600d91be858f34b43118b78853b1164992409f8f4e513a013c3ad1dd1007e538829d139612d4553809f12f2007c549866b004e2a7435a861504a6477c238869303ba0b1c4828a5d117a2ab41d985df0996286424b90df14a5009e5538a71004e137426f8685211e168a00fc6bb003d027e00f829d14862a9a00fcaa7003e29e404f86130c761a4c47d88590f2a197c33d83c08f2b0a7453c809f0c2629c455389cb003e18ec549866b08e225e41638635153a12d48ef81dd14ba07343ec90a713e50a7614e82550cee3c9235acaa722e6425454e8a930c2a1a3447d88590cbf4254538801f1372197c85b84670f4e060420b89f3054a21fa14ecaa7003e29ec14e9085212a45cc53889b90d22126c47d88590f2a098a356d41d287d1386095946a89b7239c46e401f954e136c3568613003e25f431184e11361007e3568613003e299c791403187661dc200fc7a70062007c35a81c7287d1ad635a86ac91170ecc95146ad94e2136c3568979132e26e4129867b095a2ab41d9869311f6241444488bd2166133452e844b08a6294c4f987a725fa0f5c3a18c2f1432126498284af11151386018801f20de2a2c3d781c089b729c426d84e11e47265c3118a9289c3126c26d899715263eb479a44db94e219bc26d84e10cee3d4c3d286130c5a17949ea81811c0b4af447d4a95864a0eec1cc4a89892e2a2253dc68914f52a2622984c894f7009c26e84df025a168a356ca8914f600c4872867b27fa1ab22f6c6870bd929ee53d809f151219e41e04a8993722a9c53d809f0c26136c270866f151218b48b9868f0fc623ec42c8a71216e06048394a8984b600c400f81c314f6136c5498a892102265c0c78a9294f72a9c7028a791487137401385a50b3a04bc08a86bb14f62a5434888f92176290c4e54e05a7b229e235dc6371ea51ab635d86ad0eaa4bf2521c27d0976290a5bad00320ca0dfc7d24a2f820a0d8a4f1c83f0d1921fe4dc8a89165228623a6c6cd0e991e5654489b901d225e235ac6131ea519a67d68cec8cbf3d9454945ed825621fa2efc4b52609165e25984ca8b1740b494d904a89a34bec34944198302036c12f43c18d761ab425693fd0eaa1f8c40140278782165c20c802709ba136c7cd902d20721fb40378ce120910f0635a86bb0eca106426e84df0b3641b409783c1154d106655384190b1641b41e044198d761ad42c58765004e2a9c2d282870c2629e420c90e30f2a19dc836866909b62a4c3ff8aad14e22a244dc89cb09ca126c8da90310eda40ca20cc4dd09b61fb44f1402d894228ba013c6bb0d6a137426d8765050e009c016906d287e162c342855d15a6137454e9039208e17b47e84027954e00b401383c18d761ad43b28287155a272c4dc8a8912f21a0451a8905117a42b4538402d813e29e2013c6b50d761d94097828709ba137c26d84e10b4a42942ae859b11de02e405d865f0d0a3c8c2ef90bd02d6007c0168111004e2dd470284d109560c943d390df0832121c1e04b7589564bf45ba50bd89c2136c35a86bb0eca04bc26e85a511de157405c86ad1e46177c14384df0b361a141dd875525fa1342791c031003e136c2708f2325820702533c67914cd42b625a849b21c1421e3379086a157481485e949ea14f117ca2250a589ba)) (q (ReplayFast.packedGroup 6 0x28fe4d38a6c946f2a1476a89b49467126c7394a1d8d023e5c24b8a4e937b26f45168a3714361a04507c66d1413125c43f4a01893239b24f2c85911f628d24e0c49f120126ee14a828f2471189628490aa887f10fc31249a7896628fa4adc01d0056042c149828f073e256c2558362930329b45548981263a12fc1d384b314b626ec4d38a4f0c8e19fc24b8a99099622d445c88bb115a20f446f86930c2627045478623132651a44948115218d2706256867b0f4a072c2d687430bba4f8454249bb851e1e9c953846513dd269e43f8691092e241452788bd289642cc4c94985898228fa389c6d3073e261425e83c914da1c4c55189c7213626d2389c45f052200740178f21287e1e9c3d287cf0fc2071c222822d0e252616261839f154611fc1dc8a6d130a271a4c6c4972345261614a828f130a112ca1589d2930b1a0426688bb11be1a444c0c66d150925ee745811727a5258e4ec89bb1336426c4f2496188c229ca4aac49b0cea09824a8c61523bd204e51989a1213626f2369c3bf13dd110630d895e887f039c0748a08884f490c93d440d85220a4c1cf89f72832256a084c291003a009414a828f005611042348fe31d92483c4ad840d0fc240cc9538417045a10fc08487d7084d042600e802b0212269c4b18ed31401103622084691fc63b244ad828f0fc210340c08a050fae1e5a206c44108d23b243eb844108d23f8c764895b241e0a447da822d088a109c206896288830a4400e8025005e0a3c01589c108823e240848465038226343ed87ef13020c54060851d10263f1c7e08fb11f923dac3698e9526bd204e98083ad12a225840c68954888327042208291051e26344c088131d920c5422f80bb12f5204e4098984940b1fc43f68ec89303260480a498d8fc21f947644981938200bc00e81c11f6a25942dc828f1fca0fd498881188f2f3f9480a9017201a3ed436987750b7e0fd43cb811892f726343e9897b1546260426483af116a26cc4c88a4b10b233b24c2c7d3005e00740e08025051e1fbc3f087ed200a27dc4c482011f6e3f4c7f3902707ea2612409c02f003a070435e86b705220a3c20e845f1d921f843eb9249088a27dc3b288131f6a404c2f490051fca405480b80450dee42b2220c9c108ca129c22049ffa5f60cec7c04981930229145028a0e93830074012802b138211943d39032938327fc33c89c114910cee19d8a56931b12c4259898d1312287252bcf6f06723dca502ca01140a27ec313926694931af435784ad0eaa200a4ffc02f21c9270601787a521c926be19b8d46934b126c7a08f36931b12d425889c093130a4414984c11d0125ee24b849913fd25c6311908492cb25944bd898c92cb26944d78a4884db19ec136495b92ca48944ad83af12e125964b28a690762280a3e9c7d313112916501898108a228024c4ca4514ae114c4c449f7942227dc50f83af146d284674f8a030752284274fc3a1074a29a2213ce9f084e3f6c7ee4427884e41f483c4e9fa11a41f47ef4e8b8d023a2a74bce9706723a7a975c01d005e08dc0e04e8182560e4a4bdc985032e25ea4d7c18d135d204e1488025005e0a541018e81040d1036148828f081a40147fa8fe50fc21f5c80a8813202d48961d683b3142144d689a9224a4930a4414a9248a14311a47f1c0b7241d3e26148801d004a0a3c7c48ec89f2312d44e34f8388be1cc43fa49a5831e06444d24625933a03ac4d545a98c4a13942d485c49e5707c447649bf893e3caa451c66f15451f4e3e9844f089a262a3e9c98508a2291a220c01d005e0a54147841308221eac0e1440d852a0a3c983840d0f12110425384128883293c206930725d6050400e828f005604347b783ef1ee9103698389ef02820a44147840d097a26fc98f92eb260e3e0c0a086b705220074012802b01821f4c2208445048623b43e890cd0a3604347b88f751efa3de47b68f7f1eee14ac4964441a63e050400e80250182083420e92eb260e103425f84bd08fe1adc14a828f045a07c4208851b08823e447ba8f6b1ef23dbc1f688a29f230074015810c888305048508291051e3fdc7f18f9108823eca3e9c291003a1f4c8948444a63f050420684bd260e27bc39883c71d9126fe1e3831088830fb44df440d9f064c1c4f792eb02820a4400e8293052a00ac20e8441087e4c740848e2d09263dd41478f6f003a1f4c3e88f7d0e263dfc4528f6b081a08b48d948a587da43bc10f88a4a63b0a541498253095a124a7c1c141003a00ac975810d1f0526fe4df811714354c1e22f89eea60327fc4c0818d13394bae9758a14a5f70cec7f7833720210cee19e833b1fc94baea0f80e7136910ae1e7842a833b11340ce44dd897a0c941cc82530952124c1ee83df09ba03fc0838032a5d31ebc98f52bd81d603a45f34efd87323bf41c940218042005c08552a38f9245c24acc95904f54a6e712912f1a514a2e1768eeea48b0f5c22c8414a42f19d407492d4a3df15dc8f6c64d0b8946fe25983a1110939b625a83a71cda3a2a72cc7af1cb23b428dec61b0d25468e3369350a327075430e91dea30b04b49485173898204ac14051538742454a8b7c2f11dc5053641f814ca2ab1a248618f11144144c633f9084a23316d40fa860aa21700a40119032a21318744af50ed81ce3b2ca314eb78936039c75b92e4a1c714248cf44dd864a) (q (ReplayFast.packedGroup 6 0x10482285891f4a4d947c280c7061f161c83240c78df64cc2020c29714fa031c28e80411eba00ec291852720a240dc82d93650db647d47c28fc902921fcc7ae839f058640a4188821b2702230c8324041818e29f43808075061e40dc024851f20a2416c020841b20520cec43d8a8fa25629ce9aa8a5d8fce419a19dd1db0ef241942c78fa4861f29d453e42338b1e4192063ca7d0e0201d41cf8297151e3d7482880410aae031c81b892526ca418c1b38f8506760a7c57d886d21920b241d58d1a818f29f45478f5d20a2155c02084ff14ba29cc814830f0466031a547c03b20a22a3c7c2814923fd2a3e01d8a7d26ca40dc36a92b5104221b44ea913f1f4a0cc40aa4a7da0c229f48308701073e0a5c161851d0a5214842928f5d20a240dc82d8041151e01443ea938500ee21b47d290c90ef12a3e830839f052e0b0c7c28a7d0a3a14a429085251eba40dc82d804100961f540108edf271619e425485d7099d2a0601d86c9104221b44858099227e0ec438f4a7d8d9246820acd24f1f490106380815f02b23e147d2833700821de49b8887b206e44ac53a860520c129ce5328fc908924c3c83387e720b52996380807514f621ec467925d273a45ea52ed04514ba0c3c20d905b14bf18342f58ccc94bb38dc7ec4a5b948645b47084155a0e60554a39810e94af17fc82d4a4f80f6013c20140ab8156292e3799361240e242c7e49141135629268d68fd881571b1c18482ff05e640a47f9900301564c3c9d38fd9148f3f2453d890c948b087410b8fc9003e3f6251fc4ad252d28de01e852d247d28be29693ae945b0fc410d8b5a943b05c4211821103bd286e027933494231c0c677437f86fe44848e28b00890b095c791848493b312f41dd947713b1281665e8bd519ba33645b389f999da23ac88449f783f20a224ecc4bd064a0e4c16c84ab13b23c8c12b8bd093b312ac25e8325090a274e8a38a9493a3126c43349c788ce41da109c49b116622d485d8859216a084c130479f88b61e7a4adc3a112b5002674b8008938b18bc9744979892e25e2448c673112113b602384ec9147019c9254813897a228a397c72f1025270e3408d80937b118479549b38cee39924d5c04d1c0d26863439118933b006c88549998ab229722f7c4a70bdd264e17b91c293231b5498d42a387ea0a8a4c5c4891ca1185e36e86169313127486e4985820e35e24c1cf1118c525d612a8dac8f3f12f43cf459f8d0a167a4adc4b3174d13de89c84f6924f1294836448f891e3bfa451c3bd22fd228624b88a09027118c72e480f80824ef23e9c63b124d1e5e23389f8852b0a54707462b8b5a18ac87146418f4a3a32213c4b5004d10966948ab71c490de6320868e852712ac2138293052a0094860416b88fe253a0a8c4a9145d044624c849b133900ae28d859c804b12bc23f843f0d7a1adc0128989097e1d94088824d14da00ac24d84c9116a0544802837902d627421bcd0131d420a447fa84bf095e0de4786880f04fe3f2c2128a5a82a3096c257847f05260a3c4fb836301b626644c2411194da10fc01589b5087e262435e86af0cf64ff44fb875512b64012015c15100561e9c4e9402b852a0a3c22581510826274a012c43f004a00ac4ec816b02211c4e4d48a47003a00bc858898a82d70a4414787ef0fca1fc43ed84650f2e0c5438992ea8223276421f90f91fc602ec502898b14be2994313900c8057009421f802b022205ac4e8810927fa204a0b5c4bd13de05462258293052a04247f191790fa5044601284cd116a2164802843f051e1f943f887db0f2e1c4c0c089b50936228c130402b86de009435e86b705221d9478689ef021227bc257847f087e0a44149828f27fa0d8c54289b501b605444ba844b06210096257847f087e0a4c14a828f004a0dbc508899327fa0d8c06d8a6d13320ea422589b315023f8c8bc8675132226fc525402594da10fc01293fd021227a41d789cc804b12bc21f8293052a009422589ab005627dc4c989a1145a3f8c8bc8675130626fc50d402b889611fc21f8295051e12f4015927b0ff2104c4e98fe30fa500ae148812f072e1af4357801d051e00ac08887551ee23dbc0b58f691f0216942c3833b09f23de49b88f76935711fc35e86af05260a3c06d83630eaa4bec08489cc804b11fc35e86af05260a3c4da802501b60d8c3aa92fb14290096257801d004a00bc01592d512ea19bc53e4999875226cc4ba8a80932727644f483a913a126164ba8a2c930301c48ed9065239e41724bac67525a9256e3f288028e2719ec9fe8a48892b12d4721889a887f25d421f8a6c87f311341e783f8887f2a8c21f83b3155110fe24a89c7087e256c256931d092a1c4c93d87f91252036c2578295051e25ec4c084bd137a116c209498194b610fc98e84af150a19b450e88632896074c4c9495b887e12b401581410cf6288a24ac43f263a26044c2443f946e0a1c4e2849501b628dc149828f087e12ac1b183b9133512564e289c30282256c00e8293052a00ac4cc8495093226740858e2d1ee61c4c2494999938a05044ad89c313322a8c8d189aa938b270c55189c512fa271a4e2c9c3154605044ad80e9213627124e1c9a9138628fc0748a62947f2a8c34089a928ba280c255866f0d2223ec42c8295051e098c12f849f030236fc5234a378282256c51f8a3714d9) (ReplayFast.packedGroup 6 0xc80b807720c23f2428e8525208a414403e892502c6161c83180c320ca0c24814875d21dd024682d8003202e01dc83080910a4a411454e90508123416c04880c720890246828807720c21bcc3748003202e0bfc7148f8500a23f242a5816317c64da40618fa5200601e41468dbd1fb1000e0018189012108ce8be90028123024443e400380063e945518f5d20a201dc83085290466400c0338fc9007202447f9829b0672418c3b68967123e244c0a4837086733f2401c805d00ee41845038d4120b50a6e03b90610d8a1b0c83387f920c508ce03b90611f9200e40488ff30466418c361876d053641943778339208a14a448f80690e3e0524489905106e33e1441493ab24aa416a19cc00314f90a6e119906300ee41840488ff300063e947e485d305d640a43ea85290de61cd49cc423380063e9411990650b1e4142119c07720c202447f9876b046620a4489829a85c717549b7429ba25e1474391423381223fcc02e8fc920a232a48978a07208a147482d806924a902460018fa500ee41847e48045012208cc486912b270a18147c2833100ae41cc82842339eba418452d9045053641443b58232853714a44dc4091a0c20244895890d05c6418c3b6829b06e2411214dd06320c2165414d42e3924a4142048d3850c0a471c7c240038122000c7ae81898a964142001c0910a3a000c7f98041200601dc8308fc9008a018c0a389d5276e0b8c41188291f0a418c89589131c82046483387a120ca1bbc3b593cc8123000c7f98041200601dc8308fc9008a02441b7837520ca0624831876d277244ac48683391eba051c17143399f92011403b906122d63bac814841d06e2411419c91651fb2419c10893c886e31b24379871c867340a403b90611f92225c452905a85c701dc83080031fe63f2402293b910ea20a43b68041200627540588f430a623f64822889720b506260018ff30082400c03b90611f920114048837520ca1c3c1b7839f0dc249c47c28145270a21d441484f9002e014417191171eba0c6c05884331fb102460488f5d00c6051c0c4906324e23e1432f93b70ed614a482890650b0e41120c4c76d27720ce41db409180a202447c292710312418c82293b922562434828858705374fc483240918cbe1db404841898de61b2493890630eda524c9dc40039f921ba4001803f00723e147ae90510a96488a001c0031eba41442a5912e818f1ba45aa40038dd2017403b90611f92051c063821b041e40a47ec80032006493c440882913ae393a001c43305d64dd404282df119241141b786ed0a52000a063d12f018e411407ac53520a1031e897851d278e20848a0806324ad01de7e480771f4a031c80b8189208a03d4801804110f63fca07ac38f1eba051c01c8063267e21ec02b8ff31f0a0cdc06680f502360dbc4a482f920520dc4615886f278d03d60668039106e20e4417912b104a03d414d818d211d062606390170db63f2482893650a923e14461900314ea13e48978f5d002e3fcc0c4858d20b5230e2a4804110fb44bc7f9454da66e4192063c0c71f9201dc828854d1f4a4d943f98f85205200fc4618f5d06e2248418082f51fe60fb443e4921a6ca3e1436d8b7b27022bf43849065208a0dfc80148c38a9a1b6c18691590c764e4a063c0c714ea3d72063d05b00ee3f2401c821d018e0c2c18082f520523fcc1f6905110fb400c7d2806326ca3e149e88823104244ac864829b05420a7c198869720c60b2490e8b74818f3e9436d905126ca15249c08afd1f0a41948228527267101de7e480c700fe01dc04180811fb23d748229003007203842a8c7ed20b5031e0638ff30aa2416c2a6912e8aa3031c7f9887b0aa2411243dc05d267d15460638ff30aa23d7475f936320063f2410e803900ce149c8f8455180ba0c1c2a88be320a1031e7e480c72006452480b905126ca16242a48f85208a062482d858d1eba0bec0288be28b1b0cdc0228149043a01a46b8809520ce208c8958c2b086b1fa48144189866e011421a8f5d029201a42c682f920520dc40c4458d886a3d7438488c90fce1fcc20e906720520dc49e440c79546010480b80c71eba011475f905110f64884293905b0a921634680487b843608743fdca9520510dc6110821b20b647d47e440c780ee055c18692e2812349fc8314041a0a2031c7ae8041208a024481b838f20c21bd4364858720ca1dac1b8937f1f49024604890508fab1654822409181223e941b8c041021b162482240918092010482280c71eba01f41cf829705860dc403687fb1f0a012c086814120a215042c390650df6476c43d887d225624849dc81d920c60cc41d888c320c21f54048905a91871b5c9668754821b41440638f5d0ff63e14025806d008241142c3815f20ca1bec8ed887b22560764198810d0196276a3fdc06d0082411446193ce818f031c81b803b0082411453e81470ff5031e0338041208a031c83086f51502476c92790650b2a3e92540c03b10f643248958a81270a4ee428e8aa99f0a49c48314aa394b6411253ecfa514b7162482840c7818e41423fdc3710082411453e93b903b2418c19887fb20c2296c82847fb80ce1bd429787fb21922a0252dc08d008241141cf829705861c1c91d853f20ca13a452d8311153314b454ac7f320b529f603388c390da43248ed841ba0ca0cee2c39050818f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x416c40885b927050006001801f1f4a051c000905b0bae4e0a000d0450de6011428e800304420004414866512264ab483340af85d64d6a048c077208a01140639065067240a404880af20b5031e03b90450de60a44022851d0006016c75f80b120b6024481482f108063fcc0638f8501ea3f6410b91ad22b62a2a07ac2910006016c0ba8aeb08660b7c1b78e5f25fe3e92063c0b120b6011428e80030cca419c4958893121629148a092111f4902c602280af8a8e4142048c0030442224c7f986e905d238a47098f8520c600dc9bc407781ea011202bc01f1f0901160019367008a112c38c8003219a1fd2022c003219a419c362902900ae3fcc147936f008a16e42eb82fd06060bac82d90171eba400c29880672752252c485891112264194864910d1052493c4518fa51f0a165400f8a450bd618a202bd02900060244801936700ae0bdc7ae803b05e2405c03b80031d7e416c0578fd900ca085c9db8431155102be148805b02ea2bac11780850866081c01986871f1e15b42ec4091a05201dc02b8003219a419c3628ebd1d821bd4020901706123d7401d8067015e416c9d482cb121a242c489912b219220a430282a10592026c1f483f3096e0c7c10b92de80ef015c00180912006010480b830900ed024600182f700ef3d74298809080af02c480180571eba000c06393670006016c82d80771fb243d4575938f010a10cc353920109f61a1c2e78372818f0834449846124624112058c0571eba00ec00190cd20ce1b1403380b1041a08ec82d853123964ea2058c0571eba019c01d8003219a419c36280af20b614c49d482cb121a107489592bf054102be9b3800281234d9c82d40778a62085c5ae40578006264c11b900300820bfc80b40458dd24d6a001c045208a04340578fd9018e015c8148003202e01dc8308fc90122419c9c3835b1eba400c02880b111ed02460868045208a015c814809100ee41847e491d10baa3d749b78529273233ac7f9410d808a411402b9029012201dc8308fc90a3a153c7ae8069053502be05780c7812201dc83086c90d8a3fcc1719066815f015c814807720c23f2402290450122000c80b93871eba01440634045812214dc43e80910a6e015c8148003202e01dc8308fc9008a02bc7ae805123a2419c0638fd906b6084480193c90e2a0bcc99d40c7a25202c60b19050815f031c02b902900ee41840589003015e3292058c05720523f2403b906121de21d441480910a6e225c7ec80b10282169c82840c780ae40a40488003202e01dc8308fc91d7e1bcc37a86ef208a400c8328537154e225c51d929907123fcc7ec85e91eba44048778065041e05c420e824a80af000c80b807720c2015c37983712089015e0488003202e01dc8308fc91d7e015c80182f1021a3d7406380391fe601743748355154e100c71482bd208a02040428f85069614a47d28fd92102050c107854c821b01442a7823d2669031e04880c70fd6419a063c003202e015c80182f1012201dc8308fc9023221b442480c7021a0afc7ae410d8a3a0bc4294904524c248c451d8b6f1fb1031e7e481192256243403b92e120c1015e7e4828d018e3fcc0b083751eba0e3c02b8f85076e419c08c886d10ea20a492c90511f4a4ad408643b78fd602421c7c0c71fe601dc83081610d923f241c79067226e04621c7c0910dca175427e43759f9201140488003202e01442a791d1061249e411e926d018a28644ee90671f4a3f640308f85023203348ab4161818e3fcc0488003202e02bc7ae8309057d02be28e807720c20b0c0338529208a41440b080570b0e3e14057886d21920dd416440af81223f2408c829f20ce02bc83141618122000c80b8ebf1c42418c1c78331067a3e1491181610d4e4e2c76f8f8d0ba217ec28d438f80ee41847e480450586181443690c90592161c1bac58916e9031e063851d225d0afe28e8374818f000c80b805d0dd20bf415e8ebf057e0fec7148f851aa6419c048807720c23f240638f5d0a9e0dd611e82ffa7264142063c6c500ce00fc39082cb1216244c20e90c910520b2404d809924b20dbc106820f02823e947ec827f067d0246001901700ee41847e48ebf20b602447ae8531018e411417f902906e20dd47f9805d1aa62a9c83390030d8a497a1bac07720c2000c80b80c7208a0bfc814837120b602447ae85311f921b241ba925f20050dd603b906101223d740019017018e411417f90291f92416c10e853124c20bc412080f516b90dc637a86ef20064194044833985e2487a17fc0c7208a01dc830905b01223d742988003202e3f2417f8ff3194a4bb445290030dde1074832838922010bfe063904519524142063cfc920b602447ae807720c214c403480c720520a6e92d9398818f01dc8308fc920b602447ae821d0072000c80b80c71fe601746a990670d8a435a063c21d1125024682d80911fe60bfc822807720c21bcc06386c90006405c7e4829b25da40a48f0807720c21bcc02891ad1fb2062498c429b86120a6a17fd05b01223fcc0638003202e01dc8308fc905fe0bcc184900325de40a217fd05b01223fcc7e4807720c2000c80b8051018e14ec17f902907da32cc3fa87a916a90bfe03e80c302ba3e140ab8fa5019a0314364804505164c647ec817100d627742308809246224349d4900285374bb481440c780a2) (ReplayFast.packedGroup 6 0x20404d809920b63f24106814100b205d407a8e8f067d03d60488ff3008a400c0338fa520a2031c0a385531422405a04ac04504650246022900300ce000481b803d0daa024404a8823104243dc895914103b20a849aa83e507d6414407a8589021b45f482240f5a0ce1b641988001206e2c241bb91412192011480186d5051a134c75e8ec11f4a031c04e9063066a1d1c2c390450e022c048bd890706f616ac4578250818f400c8328b75268d02560229003000240dc048803d122e4f2c82d8fd9123241140229003261229ca048c0452006019c0009037007a148c296904520b6414448c85891fb21f9c20f906726aa21b486482c50b0e2dd2022c001206e011417d82ef05ea0be47ae8ff3202e40a401e80910a4614b4822905b20a224642c48fd91f4a08549e38a8f1045024604a8fc9000240dc02282ef1fe61b5417d8f5d05f240a417a90170522031c8228069101e3e140488823225603d48284091800240dc01e89d52796024207ac001206e01141778ff30daa0bd480b82fb1eba031c8228069101e3e1401e93b903b2418c198923b02aa41943968fa4818f000481b804505f63d7401e82f920520bbc7f980c7104644ac9aa80f4818f000481b804505f63d7401e82f5202e275453e4095800240dc02282fb1eba00f417c902905ea405c1778ff304361c1443a8829278e3e9455180818a464e62022c709000240dc0228fc9021a3d740408ff3012a405c8a48fa500c6031c81485a10a3a148c2968733208a416c36c8e3d0112419c96c8a2c818f02047f98161021a3d740228fc90c02031c3f987e91fb2231c82d906702e2211c435409581023fcc04a9051021a3d740009037008a3f240a38fa50b12411429180690b4211240589028810302540868f5d1d7e062480b8149028e3e147d2805501024c0a0c4c095021a3d748a483571f4a050c7c24095a0a205840868f5d000240dc0228fc9008e1c240c491491f4a018c04a8823104e43dc895910d018e40a43828ff319de14742a9853f20b641142de9343266e3f647799064831305840868f5d000240dc0228fc9008e405c0c48fa50496232c41593c6849706248288161021a3d740228fc90e12000481b824b20c613a4063851d0aa640a4124877315663fcc3bd8164849704347ae81891f4a018c0b080451f92000481b8ebf0d9a4e7c82d87e720ce13b45768d710ae6148c7f98f85208a015411dc089260506268288161021a3d740009037008a3f240238589208a148c0348097104643dc57680f482c304347ae80451f92086c10790290c023f62086c0451f921c2475f93171dde3fcc0868f8502c23e948288001206e011c2ab84e920c615cc19e823b202e03dc0c48833208a24742c3890320c908ee2ab8001206e4e4c99e84610db240a483383ed0b822a320c4c33d000240dc2b980470e9e03dc28f883320b621d43f382a320cd05860868f85000240dc75f93171fe61b5438480451f9245242e9901720ca41442ab858909d2411483185730e9a240c28f891d20b644b43f384ed20cd04662e08d3c821b01ec82880578aae27aa022d051008a000481b810d1eba015c2a9853f20b641142f580690c0240a451780f58fc2419a02bc551021a3d740009037008a17a451d90450a461c24274906305223afc2f58601010a39e48148aad01ea08847f98fa50306015a086c0450bd226642ab929520b6179c2f54045808a41440868f5d0aae264a086c001206e18047ec80c7118e44343f987e920b6419c29682170b7618a2063c001206e1fcc3f4905b15e6419a058c7e920cd011682880c71f4a02c40228f5d20521c2407a89491cf20b848228fd9042a000481b8523199a25845ae40f58e1213a48319029000240dc75f80f5208a02246f28a3b24622ab42bf84bd1fe60434296905b1232273c3f385f90b9a4c94240848d07ba419c9e083ef1f0a0dac538410d800240dc39986d920ce4f0c2a840f58e1213a48318001206e00f429180f5202e0e2467790650e663fcc90886d9119e4d2c83340f5800240dc291803d13aa208c410912b22823eac9088ff327664192063c0b1008a3d743848001206e3afc04091490ba62ab480b90651fe641442c484e9208a418c29180690df23eac8a68506816302c4822853f20a102c682880451eba01a428e9029000240dc2a9905b0a06233c46b90f710562bcc4cf9067271a3fca022c29100f601344b4836f008a179c0ba89ab0a3a15140198141024241140658fa500de2344281404580f625a43848eef097a4c942218045015f155c8284045809a0a4403d87091dde0f74019848d12d212f475f899920b6000481b929d018a0114822929511c21ee4a0a404589fe147c3068ccc800300047ae804514ea418203bc30d060e405c0208ff2808b00047ae81890089000e8d890448003000c00090610db6016c27c854920a1000600180450a3a02c48018077208a1bcc332906720a2151c82d80011fe6224c4958221042e242c8148fd922820214219840f24010006001804520a2151c82d80b1200601dc82286f30a3a1ba400080af2706021481485b910223f62058c067008a147400190510a8e14d482d90450cca49ac83340919fb2007c7d240018122405c03b90450de60a44022851d00061ba4057902900023e1401b814922bd000682286f3008a14740008fd90162)) (q (ReplayFast.packedGroup 6 0x1ce7ec8073008241840008ce1206d0206020906100ee411437980452006000481b905b01020bb417b8ff320524c3c9b08fc9121a242c53d91411491020682d804120c201dc82286f3000240dc52f85e7240e3f2203bc045200628ec04085ff012a48c44a480771fe6013c9b48a1b025e276414e82b880ef0204022900300f602549208fc9129248c451d85ff00ee405c0488f850096272c814932526a502568288077202e011480182ed1fe602447c282f72052020403d804120c2000481b858702be419491a924d14f23f22048c041012a4182040c077202e0114801804120c202441768ff301023e1404ad3770835020682d8001206e0244022900305da3fcc17b9029261e3f2403b90171bca28ec03d8081045a265c8284081800240dc82d82ed1fe60bdc81493c320ce4c3c7e48049010201ec14894590c1616d42d98033019e0254486912b0d424ee405b90630dbe380a04ac04120c2000481b924d0e4641943b686df20c5024603b901720b602040229003147617a46f2807b0522000481b804120c21b1c75f92311292107425e80c5018607c4470829d025e3f643058fa500d616d45ca80331f921ee43b04081808241840009037009601340278f851f923fcc2de89ae80ef01148018a3b0bd21c546f2807b0522000481b804120c21b1c1798e9d06da48c44a48fa5083a1d8403a905b00ee3f2445f88cb102e02040278ff321de40a41c38fd900d62e52040c07b0522294c01981f107ba50ea03bc04d0bce00cc0bc860a80eb3a7417989490ec20e141b79231083a1c541b68fa5147617a403d82910082418454985ff1f923f640b8806b00ea40a44e7821107ba077c019884b009e44ac8778ff280eb3a747c280cd000240dc02184d31d7e293c8f48ff302820a2c4064045808a411403a890b2192414416185870b123e9403680c680eb01048308001256240da02bc6b90ea901160009037008241848ee804120c201d492b4041808a400c0408f5d00ee015c7f98041202e02447e48095046e02bc17f409581223f2402b8ff3012a02047ae80452006000481b902901ea416c0588545208a24b45328fd881630114801902901223f2404a807701023d742f380b081eb0114801902901023d740488fc9009a025403b8559088e02c665f8fd88123011480180571fe6025403b80811eba000481b80b120521c14987886d20b645042ac8091021902c604a80571fe6000481b87f320b6425446389330b7a1fa483383f50f25015e02b905b0fe602047ae805720b64cac7ec80b11f9205c40009037008e025481482111f9e2972058c0811eba015c82d932b1fb2156404a8077008a400c9ae8cbf2051015e0408f5d00ee02648228aaf051e02540229003000240dc30980571f924d749c680f520ce17a430686d10b7645ec03c81751356233c79190f70231015e00090370b7a02c43819065008a400c0408f5d00ee02648228701009e025497a8fd900f241442ab8be300ae030c7d28b751f0a05042c240b1815e02c208cce1f1f0902be04080af1eb903d68148045200602047ae8077013241143808aaf0c2e128c04a8001206e4e3483385bb10223f641918ad3250a38c2058c0772761026636e87070a8a1cca04ac077000240dc28e809520b6147c822870701324ec47f9409980ee02047ae8001206e025482d851f208a41443ef8f850a3a1c1c27490630ae601148018041067a405c0b1933d25ce1b640269067278a3f241fa8a8c80ef02047ae804500ee400a04ac51d01023d7404a8ff3009e0264822807d0e0e4b6406240998fe602547f9851d09fe414402280811eba013c5f186dd27022dd4801902926563f6420f84450c2e328c1cb8f0511ea4bf204ac7f3205214740408f5d008a400c0009037052e010480b90510fce4e4c9ca9067082e18ec7e483ef196902460009037009202047ae807d123249043f38fd91f92419c1088171023102060009037010240a454c80812052000481b80452006024404a8fc9043a019c51b80b0812b02540488081205201148018001206e4d747f98041202e0c2c3f49067013216ec8318b690e720cc46ff40998082405c00090370daa184c033803d1d7e419c2dd8af3146e2da446088cb041a085c198833d219220ac40b8fd91f0a290c150817500a605041f181c1038e0f14133826906de0e341c185dd058a124c2d7841d27750256832809520c61cdc00090370d9a011480186fb012202048148067007a0a342698ebd1d8202649ae8ff301ea419c2dd8af3146e2da446088cb042e43244838817059249743bb82a106fa3c2444f842a81eb020421a4099808a400c0488001206e025483186cd1f92019c3de4095a0ca02440409029008a400c0338001206e02547f9935d1f921ef492a86d11042419c86484071c224d5c80b4095808a400c83280812052000481b803d00821b5480b830b20a202547c28ce71f4a16240ad904507960cc4984913e812b0d749a040918ff60206022900300ce000481b803d01220204440882911aa245c04d905b042a3f6448c810c812302447f98001206e00f402290030a3a148c296904520b6414438389190b1233bc7ec90171a1a3e92040c081208a01148018067012a0cec0634095954602060488ff3051e01148018067000240dc01e88f3160247dc7ec836f083a025446b882b122e) (q (ReplayFast.packedGroup 6 0x2241de80bb016e13e43b2801d005e070496385e512ca3ef2044c9e913c21d2c4e64081887e05740ab816302821af435b82911f0240047d080cd12fe41343b283bd13c22734079899a80ef10fc14386d3078501d685981d31ce9019e30a886680970aa479f40459a7200da01ec5ad0c5a475c9898608807316b431686850a260dca01bc6791e4a3952008c137026200cc0fc9126801710ec21b8492800b3abc0088099000a2d8c7ab887b04760f8c816800b1ffa4d749c68067203a413c517904712321f747e8893d0001004603b904f002200dc3f38074806f14e4866401190f6002e7de902d008e002c18382ef060a0c0403b8f571ffa4074805904f00ea150c48c8fd11a1a3e6c0418595239a41342f4884c80173ef404c800b000a3d5c1ab8d6916c6162c00887f31aa6411c9df85e3043a119c5d1401181323d5c757800504763ff4033800b06ae35a42c58fbd203a086c01c91d516bd0016005887b06ae026402c80050a8624643f98dd7135a08fc2c58baa800b01647de800b10f640b426980991eae0d5c7bd8037208e01d4296804b043a16f482785e30c1e3ff446088c5118e232c14680671062211c4158917012e40740228011000a039c40a803d170a0ac45b8400586ae3dec36e800507c64d5c15d858b066203e201ec0e9102a119c6c84039a08e40b403a8a37209d002e04c8f5700164d747de80390fda411c43d902d00ea178c9e2852d209e183c465882b208e3d5c7de821d16c24954120806726ea3ff2005c0991eae1fb48238eaf203a0884040887b205a01d4296803d209e28dc00580671f9e3ff45568fbc8103020c043813f02da091c5594077860e0bbc18283011eae3ff480e900b00ee150c48c8fd110f640b401e8d0d1f36020c8a591cd000217a44784077860e3d5c1778ffd00ce0c1480e9047145e21ec8164075a05a411c03a830705de0c147ab8ffd203a14b401e8917104243248c187d1000101d681690471d5e02649c680751ffa0224981804b00aa05bc8c887e9208e3d5c7de821d04922aca03ad047205a02647ab852d271a3ef40338075201649543de88210d2e43243bc8e111f361654826407581323d5c8169047271a3ef42de803d0a5a01d4465882b122e1fa480e4075a71a4d3c8259357080e0ffc83b404b9eae00f429683571d5e022455691491f7a3e6c8f985bd043a018c04b882321ee2bb49a7904f20961e9c9ab4045900a03740cd401b8fee1efa001c06b019a2032000c04120c2000481b80030a5e3d748288521208a161c83280770d8e006c7f98a9d202e1dac48a804120c2000481b80030a5e3d748288521208a006c7f98a9d202e013c2c3807d0a56416c28e80450bfe3f644c090030e2a4da4176858925162524062829d13b24bc2022c04120c2000481b800320a21484822851d1476400c2c481588037020481480030a3a000481b804120c24144290904500ee14ac82d852f1eba134c1458049003608d411c8fd91f9205c487783ed10da21cc864884726520664801825b00ea162480b8fa5008a01ac7c288050096057c065810a8037020481480030a3a000481b804120c24144290904500ee14bc7ae807d0a56416c4cb8f85008a405c03a8163200648d40608fc9003643bc43690c926523f642ff858923cd01160209061000240dc00190510a4241142c390650d8e1dac0224081808241840009037000614bc7ae90510a4241142c3906500fa14ac82d851d0d8e08f44d88997202e3e143b593e31fe60116997833710e222544d18090800741440018f5d000240dc02090610d8e011441088292282244c53080ae808b000c7ae8045008241840009037010214f42c485090a1a416c7d280631ada4dcc7e4820d042e49cc7ec4081800240dc0018f5d008203d48304073a5424392021d3f50af9000e022804120c2000481b8003200641442aa905b274e01148288541208a000c95b900280070114020906100061bcc822854120a1000e0399017000240dc02090610d8e010c04a876b20ca41442c38081000502560218001206e010483086c70e3e4144040c001206e010483086c7121a43dc27585b91216450402285550a82416c82290cf165646b48338fc91fb208b453d817522463fca021c045008241840009037008601247c28ff305da41442aa854102be416c525904480e701048308001206e0114828855502c6150482d80ab2089011602280b120a10116828804120c201147ae890b2192043482280c30102418c04a901700e616242c39065018e1d9c1788cce812b244c414810d208a000404a9036810304647c28001206e01147ae803d122620a448590c9021a411406180811d7e01cc58e943f04ce16242c382e5018d04660228f5d122620a4086904524b229f2086c001206e01147ae8041248e418207ad2472089030e8289029000240dc0228f5d00824184058890b12264e6c864904510524df47ec85870b123e940319373018e088452b8a3a8163000481b804120c21b1c8d880af8e4201dc8224095808a3d7401e89d5012316247d240818b12405c4ea8fa480ef010483086ef061d01ce0338065200649847ec404581020114801807b00e649047e48077208a01048308001206e4d8448690f715da1f8c83340738082418403b90450de601148018001206e0bb417b8ff3205201cc9b092ed148d) (ReplayFast.packedGroup 6 0x5148e9401fa87e007c49442bf81fe0a42138c0070ede15d43ac8e1f16d223041fb83d1120d07b631f86470f5e3b442f1874327c1077e1d484b31f2d006e8458a348027036c96a4007955607b4537800700362a44138899500263ad48c58a4112ee0ea42598ed5150d004e5488a6f03da2a94337833705f20b2c15f82f5002606042258a51075e1e9c4f89069142d006e0f68a6f09362a9400d8a41075212cc2658e731176060446f89b3066e28d4543401b850e001a009c1ed09362a94337824d09b2135c420847b10cd001e00389c8801f23ec42c830d216d001e17e81ed001e001c24d8a6e801f12d4537400794de2a9434081ed0cde001c40f90b4800f0bbc5378613154a1a040f6866f049a134c26c84d509ae0734003800f089608644ca8243048e060413088570ca23aa4756853b1f1d003e552868103da19bc12684d909ae132445986510fb63a92003c2ef14de001c2f48aa50d0207b4337824d09b2135c000800f099222cc45a865110b2006c130400f8d46004c007869f0432108c0ef87b48037000417780070bd2006c75287e5152216fc75d42ef800e17a4552868103da19bc26984d505de477c7598ea91d5a17f429b8ec126de3a6419d8a6e8037003c34f8423143a213c00d433b83da2a94337868f11f621641308263001e1a6c15f8867143a4ccc9974339816e0912003c00705fa0be617c8aa485fb2a943408aab150e2a9417e874b0e86285c0e2c4ab0395001e54d80070b7207b4552866f05de1a0434788f911d21a8c26c869f0d3613540e285f30f6e24ec498878f2759001e0f68aa50cde0bbc23a86810d1e23ec42c826108f6239447c88e90d46136434f84d51536464c0e285f30f6e24ec4228931000e284c548400783da2a9433786a309a6004c00384d90d36067c3c885c284a318e41284337954a19fc54d433587be1e6a17acaa503da284c0cb885b11ce0bd2187c7c50f8200ca138caa503da188c138430d830226ca01ec1f111da42946f2803c86173b3408c4309893607743418958860f1d4c40142678966099a0efc84f03bd0bfe254810504e507b655289b705fe07b426984d51522188430a8a771536142415d902a860b055449443038db21b5c51f43018a2a467a17fc1ed0c2650844ca861d008a2a6a17ec4d309ae19b485e8a34808b12b40e5867904a616b411b8039232a51ec3e0804485f71774a3d84f885f32a6c30a8a9082d705ac13742f7835e2c34a18815503de028412042f589a6136433585c48597134c26c82ca85e71f8c51f42f18cf604b414186b328e603ec04a41ed83da26da177c4d909ae093c3408840854716d40fa81a9253d07b654384ad09a6135c552866d03da2a440e587430aea22b49f241ed8cda134c26b82a309a6136446e88e70d59078e0f181ed02a90baea1f892901f60ba6a39829085c7049417142e5a8d60b14171c11f0049071626c84d503890b8626080ab05010b2e33585c511ca23ec3474235858a12fc33c8281218607cc32e8155046a0af2162c12528c90afe26c84d70d1e0afc47c847508e6194215fc4d909ae0de423c847b10810af6044922a857712b433d906f04da016c33284fd0dc228fa15cc45b04790aa62e2818104d90a8ea0f8576853715dc26d85c4838b077444d81c50be90a4e3e482368523068c088428f8936114c9288c9a851b0ecc76a428b83ae2282138c4d309b219cc0c793db1e6d07f61eb81fc84cf0e9c76a41678172059a128c0b90489092e167845f097a45c41c0839c847f0ea484d423d87ae41d211cc8eb1381002601c867904a6002211bc0390d0a19e4129862d0b5a181c004c515232a15ac2b68008846b055495d80d88467068c0aa422d80a63d8c0e14221877224fa10dc499098d0076024801c83f31a0464241c1874e3e5a0cdc4ad2459066625482708313121c87541799dce28fa0b7c16f02f22d040cb8b9c82f306340c88c0c82df2fd45c1818f1b19011639d8032801300240224037801200da008c009002105b6004915482c700242424161801227da00fc009003d02a600480a882bf0024386415d801213720acc0090d61055e004879482ab002426f41498012249a0a3c0091f3d04de0048db48263002473b4119801207e2088c0091e7904360048e928213002478d40f980121a9207ac0090f3d03760048cda819700242cf40c780123c1a062c0091309030e00489748163002474440af80123a3a055c0091cbd02660048a20812f00243e3409580123d92048c0091ea502260048f24810300247914077801234e2019c0090d7d00960048032803b0ddc36a930c8013002400e80252639002600489ef003a0a4c084400980ee0a3c00e82931406002401290e9094e1034389407793de0074850843e805f125c24a401d805e007403b8a3f13de0a4414787e51df101de03b8081050e0e7c044809114d226a450f8a63005a280a048c111134e132a044ca15150a22d442c8b291369020603b839f14da044453689b51f22132c45a8859142a2ca454240778da610fa017c43f0d7a1abc017401d887e1af4357801d005f1b4c3aa401d887e1b4c21f815d003a00bc494808100ee0c2405b808913763b440e14077873e01dc4b14089887e05744948163003a00bc05b81c11f7a072c4b24081887e0574494815702c61af435b86af003a129c40087fd0102)))) (q (q (ReplayFast.packedGroup 6 0x1d4c3a883610292141428c87c504de183400f8079027e44f42d34177896a1a04a1f90e502ee10fc221897108661a42221c4b50d0212a412988f9120a42ec45e8e8b1f462a246c28d43097a446a21fcbab1716283c5dd4437896a1a0447c8905217622f485a8fa31512073493b8d8487ef1a041298b9b1b8e19b434888f921763a2c7d18d5f1b520c943e484bd21be08dc129943f07ee4392137c6310fda169c824902d1fd6346481c407d895209bc1be8635086e50fc494807d034603fc20785a7208e402c1d9843b9bee18846f0443786fa12a41378dc71b9250fc49482bb034603fc2078dc10b4e41fa0bdc5151e31033e06785e9086e10ec21f8b5902f60114642417b8766188c445845302f6317a21fc437191d01163168044887731cc21bc68704a619ec494947301fe025414180af0b6a164c218c6090fb21842067c43106fa033c63983b3287e24a403e81a301fe402c20785a6886b19ac3368c78886719b46f34431819e323a215cf270abd106e28a860c881f009431a83950fb6101a03ec37d125203fca1f81a3004a07bc31a8f210fca1f3c123807d0c1910360f28024880f18cc01280a92881100e3108f12880318d487040cf86fa0a42041c63506fa51a40f58f19134246e40418655004a033c0cc4291a8ce121ca3481eb02660444148943a87ff1a0440f8e8a87f71ad4a01841680af0a9487383670ff23982011c401277628fc3558056802f008c00b81c687ef05dc86043f3976e188c6f943eba89a201c51f40c38d124d24061428f8cea0a3a1f4c35712150f96336862109ca1a341efd0930af10f4624c88668677188c43342e18cd619b46f140e581ca37e209ec107004903966fd82e101ca2cd46e7813d1bda309414680071ce20dc2170cdfb166a0cec1708dce867b0a1c64542998e920a641a1433b9bf60cec0728dcf095a0e3c1e8866b0cda378c0d88a0b0c761e940e591b70b5e09b42f187530b62037419e85db0162196a1e8cb350086001c968887f092e367a0bcc7190fc205e21c7c67b035e1e9c23392fd251a09b219dcb3507a237ec6e7838f06750f4659a80e5057e37b433692d10d2223e485d8c8b1d1635da15fd43f035a0afc494435d89c615e2072c0e51bf1092e3ab824a81cb2cd40728dcf1bf60b86170833b9a6237b417ac4990cda03ac3a5833b146a191c2bd88e3117a223c17a433b893223ec4828889117a0bd60b084772609081e0c8822682c303ac3a5834481cb2cd40728dcf076637ea072cb3501ca05841038bb31b9603446cd8c21190e114c25a92171bd1081e0b080e51b9e081c00392d11f2e126c612421588b64c920b0c28702c1081e337866d182905866e780e5166a04f46ba8c2304ce37aa09ecded066e0a3461240e5966a039419281611766372c0688d9b08a6133445c883d027a24a406d814b022a335c1dc8221040a0adc7e5413d82c2372c59a80d101ca04f45d9416181ca2cd40b0892901b6373c0bd8215040e2d4c5d2898d170d08566448deb131a3672103c00725a237b43368a3510fe23e447f8905092e42ec41e88bd18b642d40a78215099905ee49480ff287e19ec19883e30f4e4bf455f81311e420d8415d806120163f9480385a713221474286886d272e40220b0cdcf176e19ec12982f5027b05ec25584c104a60c948a38135027a0a240b0800b1416041c1ce82bb04da037402c83030f461d4c375417b84a60c9426090c10cf61a2409e828902f6081c77b877f07c2021451f878507260e7433383b906ba1604235833b1e610bd6260832509564bf472387530ea200cc2608325027a0a2406e8f3305e90bf63a98751006503966fc8b3501ca19ec19882fd201624a42d380db01fe14741e8814907c64bf455f80610a1a0d8415d90091fca401c281914d13210bf66e78dfb066e19ec2558b3507be1a246cf8497099622d445c88bb115a20f440d88df0d262edc6f686130c46189c3368a351be6377432387a503960bf43a187530ea21dbc2ba875709c64c542ee85a30b5e142c01943df8cf6094c25587a725fa2edc1ef8db7097e116c1eb8f2c87bf2cd4228888b0c462afc6f940e5966a03944948f2101b61e9c6fc83d19b9e0f446b38c4d131a34fa1e8c97b191503966fc8255079212ac07284bf078a24a4790834d0f4a0f7487243c588ae0a941eb83d11c6109c622f87a71c3903966fd8bb71aee2cd46e784ab066236dc22890b3111622d445c88bb0c46189c44c88ad1036237c54b8ded1be619b451a83c50396191c6cf8743092e1dbc3b8857b0aea1d6c07290fb219e09c21e8c6b51c6a3bec19381a900490f16768911f1c750ede3ac87450edd0b861e283b68087130419284a906fa010c17080ab021a3c7c861404383c2068c02143c5875a0ec46e643b79a260ecc697438f871e35641d98d74871f0e9c1d58dcc87131d2c3b74387893e098a1c2c8eb1d8d0e0603c820a86fb12a43c1437ba3fa518a1bbc2a5062e1f8420b4075896a01d21bac74b12b50dc62588db6800f12d46454003800e000a1b6c00710150056003801486b7001c4024357800e241a1aac00710110d2e049814e867b4b1c2d880b082db12a40b6433b88a632da19bc4b31aed0c362b280870b450bf633c8115027204cc0a580891ca50be62b68f1c85eb3a1c86f820685df188c34942cb88a239120a2c97d2136) (ReplayFast.packedGroup 6 0x13a406484210c62140c7df400d884218c400f8c13001a51bc20e84210a12147406486850bd21f24883922f000246ec32a804702163eea023c001083a147401a80472076480c037403589561c9c3f08034808f12ac0e68001083a1474023810b8dfa01be197914e808f147481c903d008e40ac28f854b04f23d5410e8b58808f1bc402386c721e24b5c80d87e52085003621085090d0a007c883851d019217a4030800d1f76042c0a682010b6a0dcc30382fd0f9e1f5c7e18fc700de3f020a6c02100fe01e420f410b8842142400f80c91f76018434291070a3a0a1c0fa81fb07c2042c3e787d705ce3f1c7e085291f65042e7de85091f7639ac03084ab0d0a441c28e85e900021bf48a788cf11aa44ac489810b04fe163c75390c11f8a134c7e0848b1f860d7c1a9834f1f623dac9c28fb4821717a428e85091f76000437e914f11aa244c46988ab2376195491482871f7a3efc3428e03218612243da86990eea3f1c29087e11f72157c7e093a71dd63eca030c4ab0a121a1488390e30c1a19543e787c5006b0bf4401400d88421424342801f220e14742f4800d207600d403082010b6a0dcc30382fd0f9e1f5c82a905920a601be365850080c3008403f80791efa3e740a18f58806b1084284903b0d0a441c28e828703ea07ec1f080350f9e1f5c173905920a614a47ff403583ea142481d8eb109561a14883851d066217a400086fd229e233c46a912b1226018408a827f015e3a9c2699053006a40bc8b1855f0e36415c046876b029900d601a93830c0a3fb2030c5e90a3a142481d80010dfa453c46988ab2376195491482870d0a18947018f9d218601bc24487b50d321dd482c85210fc21f94817855f20a6407c3928eeb1ffd003625584210a121a1400f910709e6470400687db0f9e1f5c21c87c50c060bf440186570cb201841008029021605f42d1833f1de2436c1c590c082fb007c609817d277e07e43488c85176210dc6e4417da70613f48c7836b07061aa2030c021010a01e4062855f05563862006d1c10956142434291070a3a00048dd817d04020184010807f00f213648f588d710560034393873105fa2d8c70c400d8d0a17a422384fd0d82140400644d989b23e62279c4210a121474342828703ea07ec27987db0f9e1f5c1738525203640848138ff70a531b1443c452589ae087c5cd44f388421424342801f220e07d41f0828704aa12ac19884f30a4a04cc13f80af1d4e134c29491630abe3b1405a804f1c7e386494782fc8a5300d42f4851d00021bf48a788d51226235c41588cf225646ec32a938320de0144006892b0c0a478c7f887f91fdd00367ad8f7f043a0032292c5e90a3a000437e914f11a622ac46790f7237619542849229050e1a143128e03218612243da86990eea2cac29090350fc21f942af903120323bac4a38ff88a4312ac28e938320de15241b587f90a02417a279c421237619542848685003e441c0fa83e1050e0954255851d0bd2148408a910504fe02bc75384d3207a13cc815855f0d8e02d4878846b203513ce284903d0002410437b851d270641bc2798fe91ef200cc9bb92ed251e440c8b7901a8a43142481c86851f32430c257851f205616f46fb8de7183e0a346e4451fa0de152c26ccf7902863d52210c01f0a3e05be06485e90b4e3ef43ec87ed0fc61fc40b780012092413c80e86f10d8a1dd41f88791125e24dc49c88170f7643bc21184211fd63f447fe912f26d217fc26c451f803e142a28dc6c30a01146624d81de8a1703242d390471f7a05bc3108627176113a62f88acf157a0634589441f9f163d340a18f6a872b420c20f9096854712a4012813d035a09ca0ccc5a7208d057634091c8820f0e9c1d98b7e818b0c5c9c1855e803f011400f8b310cda2c8c59982bb018a184c28181070c4212540418b17165a2ce49318ae3092e0e5451a91d326a2077c4828115073e2c4445e815d293e113458d40c5803e2ccc598866d1646125459c8693120a22f4062926315c612d48ef81cd03322c5c24b949f03be2bc42268b11214e2c6a0cccae30cf612a497e87a7071e2b0c985819916360d8422d92a4818b007c3498905117a23f442884951646020c56180c5162e125c2298191151227ec11384b31636073458890a715e1031624a808315862ce433d84a925fa1e1c15181fd05fa2c6c85983a915e22c44152846509d21ca406244958f8a1252083c6130cf64bf43d3838f0f0e1d4c3a88abb05fa0c3c393850f0fea157c3068465020e4bca283cb2f0c422c92282cadd0c422b7a0fec45b03f9140e5618623166513ee32a932289db13f42af44e9864a0ee41b1437788ca0dda0a6c14d0d25137e3f187f1082913763e787db0829136e06c94590ade0c3a26ccf671e2e3d8484f44d7890a2e442268b8a89ab02bc2da8593233d134e393872b0065131e28987c50c1912563e087cf0885121622884531b0911ee349883f029d11e63108692889344cc0e587530ea20c3a21fc325077210fa223d2290abe3d7a083c107009a09b2221c2fd147d10fe2548ee48867196c8cf429d83e20a721cdc46307720a94053839a881b18d428493de87ef1f240f890a68383125c0e0426f892e299a0bbc1ef081904f607f813c819f19ac219407d87ba430200fc045019e01f41fb817707c61e1c33d892905761e9c97e80ff1e42)) (q (ReplayFast.packedGroup 6 0x42e284851d0bd2413c81c822d0fae042a116c63100c207d428491bb0c4a195405780350403156c0288560828b01bc00683e30bd2169c2108b93209e40b40cc86d10fb21fc43f68001203a41243ba86f1060e1e4205fcb0d08ce101a037c0bf003e003425187a706e60314037411385fa4bf2062c3d70f9212f422d829d269a02c620a8ecd022501be05f82870d0a003406287a70f0e01bc3a8875305fa0c3c06e8513098e181c91485a300fe16d4058820108ce3a0a037c01f017e0a1c0068145018a0dcc3d3878725f24bf432b806f161a119c74180b11c0603741598e85045a0662159c0bf001a4bf432b801f028a0314143806f161a1e9c2338e830162380c3c380dd0caa0dcc3eb83830842386a116ce8509f614140e680d680df4bf432b8373064a01bc701813b1cfa0e2c743820100c210aa037d2fd0cb21a143d38787064a128c06e876305660dac85c8021045a0e341a6911500de105a05fc0bf001a03161f185e90c5a18c42d384210fb21f8c3f887ed209e40b4000901d20921dd437880c5060f24bc4988939121a4d843dd9039084617fc7e840c58da21e4205fc00d017e119c3c3814508060c1c3e2837305fa4bf432a80c50707007c0a292f90a12018478a81cd01ae2b8a183c00d017e05141c1929b060d100e13889608707003405f84670f0e46ec32a87a707050c1e23380c58b4e06642018506817f00341b9801f001a051405f842b060e1f6c3eb87c90946142403089452382044c0628f3909b90c1e1f0800d028a1e1c05f842b0d0a142470091bb0caa1e9c01a80d50fea116c23291c1067e13f49798446817f00340a2801f060e10ac21b87c50f0e0bf43ed87d70f9e142403081f503f625140628439079202fc4d5920888730a9405a8b26818b03145784437886e00343c38145237619543d380350fea11945784437801a051434381fd08572aec0cc442189ea1b9427b441f89f60e0a201cb332466100c5964145828a0f8600683738d0a07f2183c68703fb18b43c385ad1da2097417e850f06e505160fe83070cde05141f08c80880b12c463343e18cde051424d890110b223ec348869303f2188c647835316b20a3428484b1214a319a1a9c47918ed07f6143800d03fa4bdc183849b072a0d4c265439587660e461d38d7c86a70c1c00688b510b23b1c85b818106a60d7e6f3818f17550d4e3d38b0d08ce07ac7419077090e031a197c2fd1cf90c1e183801f06a60cbc1af4383806a1fd21afc63111f242ec5e690b5039a0182197c30706a6007c0068905117a07f43188c2918060ecc859832e86a70c1c48288bd001a007c60f83530766133422592330b4e304483f8c1a86a7169c6078c1909ca2f4c232923320590c1e00f8c13003e0c1c348868117990d3e3408690860f0c1c00f86310d26307c311832f969207ac0304307803e304423c8c1e85f70e9c2cb42e7896226fa155c35b105909fe2d6862d28f109e6337814484bb18b42d6867709561e944d98249a7ba072a10ec66f0cd6301a0f2cdc91b16284c60541c990c636a20e2c3a710cd06766e38d8b1382302a0becc7307fe357a059cdc11736362c60586270cd101de33b856b0ada01dc04885e0807301dc401400d801a00e4316868501661424883817c81671a140068039033a18b42d6801f01661e944d986770956200c0da82fa833b18b48eb87c102fb0bf40e240b38c5a16b402340a9816607ac05440b38c5a16b402380a989561122023c7a50cee39ba006c00d0c6a007c02380a901661424852806124c6073497c869101ae23ec5628ad91e8a2b7a06bc6810d22218c47c90c5163102ce0068635008e169c8238b2d0c422cca054c00d0c6a07ac030800d0c6a07ac2638eb5008e1a142d384ab00de02a43e487cf0f820bf44018655233e44045968b330c423f841ca8b1a815312ac31a81eb098e007c34294590c1a13ec30580d50b6600cc17e83290e82200c2ca878912ba2b4458b8b331646067458d406f89561f6c3f284fb0c16200c2d982fc808f003431a80468097095c12e4047808e142400692dd008e018402385090d0a441c28e801f182600340e681e503d60f8403780a9064a12ac05987cf0f8a180c17e849110060c3c32b86590096430421e80d70b4602c41c582b506c9035e192836f071a0d941b493832782035c9e28fff080a40ea06bcdb310c63212059c4ab064a07942848685220e46ec32a8663006a430406a80dd226a02c41c580b30855035625587a3060d02a600681eb008e1424342910703ca0f840f784c3095602a43e787c505fa200c32b86591d4e43043b280d50b4502a625585090d0a441c8dd80d70caa198c1e480352182035419380a90abe41bc7a4414da012140480740d7817a10343988469049219943fa406f8a1214742f48eaf207201bc19290c101ae1f3c3eb904f02174124362850081af1424312922907221662037ceaf03d607bc284868501ae130c35484ab21823a9c06a830f0c49011e2d3904700de131c00f800d0b4e411c03784ab0d0a011c0a684fb0c1616cc17e88030922042a0a6c4ab0fb61f04123824305fa0724248804b061d042e3d1803280df003400f81cd03e207ac609806f0c4207e434888f92176321485a8dc880df31dc4318daa808f011c6e08d631bb2099c60840478c42379c60f8dc904ce35ca006c00d003e) (q (ReplayFast.packedGroup 6 0x28cc2658181117626cc46f8bb10d26184c310806f1741057e2328cc88267357c099814da8de001209fc31f1baa2c8c1d2816082671a1c1788c0b026604e668b8dc7005a3752099c09d173604cc605809d1b1619a430980a9243104ce006812d17361a1c0fe921925221a4c4828855001a0274605868703fa07340fa81fb01021e9c0068dc9031e089c664844b077e0a7206bc4991981031625983a11dd1030624d90b71e6e077c0c089b31bed02d65a48519177502769fe800c808f1d2c02340958932454a03dc47d0b8901e604090e680df169402fc34d0f8a1892028c5a50b31011e1d2876e80834acc6af4019826209b2004c2c100b201541364005800a1424318800d0082002408a833f061e39ec8b4801900e618ac32a894d0386017a004c0050a1218c40048685008e00143188509065e01040048403001a1e9c253809d00a2043c03787310aae0fea037c7f5128a01bc03c840880df444c88a84dc80a324a4a1f8edf2225010600285090c620024342825500de010421880731c0215f432a87cf090e11fc76684d480830024002806f0266095428486310a3a100c00685e9012a1e9c03d858f0b06027402880c50fae1cc42ab804115d2494a028c4a70f4e3b3424687870d0a17a43fa87c51212180c33387ff22ce3d2c02886c115d2053204ec5090a3a17a423287ef15d2403c0a686c5202901ee3d385090c621e1c34282010fae134c8dd90af0caa48ec95c406f84aa0014284863100121a14006806f2186121c23f84890f4e027483b8ecd08260254733856d28661fd4701810f04d21f1430181c880df14243188685008f10c470084330caa1f3c51592b8800b00242018005001a169c805831307a6066c724832f11de04fc76f92351c1900160048403001a440428a85a720160c4c574846501821f840028e5b1f510086354815e80130034004816f0c62008408a819b008e0cfc8b4801900e618ac0e3805f98263f4c1168406808f008400486850266011c05780950b6a10c2023c00d080600240b7802103360954023858305be03242c7810f0c62147402f806f00f6152c05a804f1dba2ba48fc90051f6a3f94987900680f7157c1048a3906362d9a037c00d02de011c20180090042066c08782550b060b7c064805f027218c428e85e908d602d42af8a39062a445c8bb89ff058e0aba023c00d080600840cd831280430034201800902de18c43428307004210c4039862b0b6a43940648c131fa608b41e984e91f690086183816f0c6200342018009065e07348e08047233a50fc0878c1300421fbc2ab80d6804305bc318800d08060024023830723824674a1f8c13021e0734197851d0d0a008406b854b1e0616d417991bb00f60f4c3e78199278a01ba06bc2091e92035c5584021a38218c43ed80210c0e380c2da86a91e0613b2183c16f0c620034004832f0d0a430c948848903ea011c872810f019250cc04a830700bf1cc42ab854927ae017a023c5ad008a011a183c00d0d0a00240b7863108060cbc861847f013a4a440fa848921ca043ca198095063207fc05a830686330c64204cd1507f73d2457843198a9602d457482f2813b1f6c3f280210c0e380c32a86a9013a200a0b7c009080600342d3831304a6066c0b74313821e402c7bd83d3247a039c0748d250766343a157d03b20aa146c829405187f600cc15786eb00a20c52179d0091f26403c9d1900682df19ec342832f0b3a49a41799177039101ce3ed87f10c1900863ed87f124510026201800d2202142400485910812066c16f816f0a15002628485a70a12100c0068021001201cc494402180420f4c80540c186260c6402780c0880700341e340ff8fb61fc4305407b8d0a4404201919e809b0a94705804d062601ec81980ff0539013602686b51de9101e571840709762c42203c15d15c5100e8809214869b1424962834c87f71f1438b4365a25e28941b24307818a18c4183434d8a121a14288834d24d207221f0c70905f901860bb806085bf19dc8ca406f80de0b7a1c6c6b521cd0e2e93f8d3a87070a941fd43738d0a0d342ce92690c221f2c0e4434d8a1223ba197c6850b3a166c914856b0e161d92187c33f21c508261048f4d1ea2087c7ac430786361a14284855f270616b49ff894523750be683d90590b8240ba16fcc4b10c63522159c25722490a761528e6121cd008609f8e4900423c02116cb5907fe2e020ffd101286e502c16f943d1dc1072639f8764833340347ff903b250e3e7203fd19700fe106a0a2c3690dc60d8a09ec2d903fe23b206cc025027a0362085c32705f1031688087ed0fae1c24731860c80df07e434888f921763a2c64240618c66438a01ac66f0c42426200fc5ad0c5a4b02006c3e1003e003425180350f4e0314609806f050e042c3188061039a0724639410b801a01bc3d381450c6a042a0bec677138902fe24384de806b01bc591800d00de007c1b98c13006a18d4085817d0f4e119c74180bf064e18d43c3946728d207ac243841f185e1f141e4832e82174aa40cc4035803e00341b98c1300de05f400683730f4e051400f86310f4e1e1c2518061021600d43e287db05fa02c42468295056230041b540b18f4e02c201ac63100c21424a3786870f4e1e1c25191bb0caa4bf406a803505fa1fd42328ee307921c5c2c790c309123c9c2af8ef525e5) (ReplayFast.packedGroup 6 0x12a4192810502890546192815088130274639407b895a04141dd90db04da1d0c0c0807a85df04cc20487c9046f08dc51a82ef03f1102604e8133000a23fc482881b117a102420d87c927fa31143a583af0ede133461987570896510a20dc09d191d06ee0dd81ab0242049c012409d8cda1a04348841b0d0204cc336800511f2241485d88bd1f4636ec20f84b5216a177c8e98a891a1604540e684a9064a04141dd8151028a1254136805908421e1c06e809c88431a0447c90bb1f46361220fc41b0d0223e485d8fa31b51106e340866d0d22102425a86810266001447c8905217622f485a827d1512073408a840b0f92429c10a8c93260a32ea205c4bd04a612a4192810513a5102600287c922c2332205dc45f077a0b3c05d8d14843f051477e41fd822a2762099c005026607f410f8409179a19b451a8647188a323c19780f30e964f9a204c8fb10b22f3479b90b716520604202c9b31879087e90988eb043d0fae47d8859065d07f63408219146a02ce25a868111f223ec48290bb10b222f47d190b515120734059840503fa0fac203c5df17b507f63e481fd264908663408a3511f6216405a41fd8896116ca4f849917b104ce00281330432087c1e88bcd058e1a1433689bf18be319c0fe8451134a321210fd0a3146908660998219043e0b1c5e68905117a23ec42c849b1e6e42dc264818108a226cc630421f87a2001210cc13318e5055e22d815682670014340866d02661a42109c49b043e084ca4f885704324312099c68111f223ec48290bb10b222f47d18133096a42d413e80b3022a276460141338d0223e485d8fa311f621640a0866d06de101c52a8bff193604cc6bf868503fa3692203c8fb10b20eec60589d91936049c6c5816321bd087e85b849b0426087ca4f4405896a2a24201cbd90bbe2fea1fec325102502d605a8c0a87f704bc03743eb91f242ec7d18dba87a304bc4ec43c599362ca467e438b993636121b9c373111a508a1b9c66d11be22c4a134367965203cc765434b8c4e278c1a5434d8b4a38aa1a4cb590c4e31da194c34916b10ad604082fd06d20d9c1948e91056a00ca1a4cbcd0cd2317a19fcc031652342a19acba109ca2ec2197cc4516522f3218cc68100350c5695e8ad101e62c0a189cd5126163142108c2111c09016e02d838a81b33a4406c430f89520f1201ec46100790c2625c8308842719bc1094041a5560102010d1e500410c1e20583fc80ab01541f542f388d243f2178c6152261027e233809e858f12d420242c1801a0392157c7c30669088619282208477279c11d4159897a0562138c4b512b109a625090ec845b12d48ef41578946055a107c6830691080633583d083f712cc25a8c5083eb12cc25a8c4e839312641bc416189662c420a3c4b11b7504e62598d6a819719bc24d8378816b2ca468b409da4ca505428a8146800b02d404e8005019604e40228d6482732e0425a86810d22241445e8a891a8612d4340869111f242ec7d18905117a12b43d38d511afa116c1eb9305082633c41528cb0819702d400284b50d020274060869111f223ec48290bb10b222f413d8b8101662fca060c66f0cda2fb2002c09d000a314205acd5f013b0274336866f019e011460d40b3893642dc108949e813b02cc2598005016a04e4340869111f242ec13d81cd120a22f454480c51f4623ec42c91d3022a0ffc060809d19fa2c5c9fe8bfc813b1e9c0cc81bd147e1d0c04e8d371a162c0c16383a90f9205842688757019506665ea8be704e2300a09ccc81096604e462f89bf15122f3445d804511be0bbc6424139991e0ea409c8bcd008a32143118693120a22f406290b3188a30cc1388c6682731a141d484b3093600b451981df188a063c0fe81f8816702cc3368dc68197499435d8787094e1e9c22d83d711da4d3476684131292279c2448877055a1fd401980cb22ce1ffc9b540b3800a428c34888ff1036236447d88e5115a23e485d80b518e612ec0ae8fa304f604546d487c9039a38046e086271b8e37540598d1702721d2c0238c0b0eae01149328dc909fe13942998575041e47b2059cdc10c4e09746e484e50332362c05981910b9217143c4864d27de28fa0ccc2711991058628485a5258a0dca05ac005173602d4337866d0cd62d0c0228ba2816b2d6425986810d2223e485d827b039a241445e80c516f200345d58691120a22f40628b7911f623944568bbb016a077c33d8495020a011424b8e0104da2ec45c58ba10302139431092fd0b8a1d0c23e414d908e0052099c6810cda1a4447d885911f242ec4488f3501de11b40ae827b039e000a037c5a50a21007e93384ca800b04cc002814d025a257497b868705e22e045f98d5108a201ba002d46f003e0012054c66d0cd62e8a00fc1330d0e04b4178895d033202a42598be71836300c6148499063e0314336874b03be22cc45a88bb0c8e192432588ad11be22a42ba8693079e138c90d8bfd0cee007a054c13303320584096895d0d0e0bc43438c0318520ea485988bb11be1a4c309921b03fa02a20ccc161025a25740cc84b300de114468591bf1b610666096895d0d0e12cc037845109ae36ec0fe83a91b66063c519406f8936269426488b51176216446f90b70d2606043098627136601bc6ed41618d0e0bc40b08b4882df0e845bb4161825a126c2598bbb0752))))) (q (q (q (ReplayFast.packedGroup 6 0x241445e88fb10b21324433844b08a20e7c3d381ab1989074633f861d0d1e241445e81d10936300c85983a9185107463478905117a12cc264886708a20ea46dd419d8cda05b461283711b6e126c22889fb134a22d445d8df310b222b446f90b7030228d4349861303d905b6242816d0cfe187434788fb10b20674258838b180506763478905117a2a241bc849b17f905b61b8816c830b19b40c2819d0cfe18740ccc41d0662066434788fb10b2023a0cecc250422322c0afc3d7097e0954860832709463a9c0af418582e619b40c2867f0c3a1a3c47d885903a205cc336867f0c3a1a3c47d8859033a23e485d9205065204ac1108a0483a32c5c6768ad0833b350c6768bf2830b19b459a816d1aee001c09589d882e719b4259816d0cfe18743478905117a2a245fe849b09960ea46d1416d9b3e26fc612414f8aca210209fc7a7044a4bf205fc48d09061052047d0b7009306040dd404781b615c4154401d8aca4662005c66d000a011c072946d0c3a2c8c535868d11f623fc44488ad107a206c6ea800b07c602fc09f8d1701d61d2c1d8857b0af21dc42688343029e0d2c87d864d0ace15a4377801d00920a84047886d06ae0d6c0c283d502e504fe33d8253094e0f8c6ea866d01ca1874a36868d11fe206c47d88e511f223a43d392fd0e860ae46d481d719920a9423292a71cc2396420b8e471b92060417e85ab0bee171c2e286ed0e521dd436884e5009a1e441cf8931255e1dc205fc047000a0394a36800b094e19b430e8b230d1a23ec45688591816489c0e889011db6372423681811da21ebc33b91930e8631cc2bd85790376159427186890bc602fc4c1400b808e0014072946d1baa19b430e8b230d1a23f442888ff103623ec456888910b206746c5816d0016345c075874b0762127414c834b0af61dc4268813f0ace1bbc39089350ebd05b62568d8b1b52075c22782072526089c0e587a51b8206043a1863704da178c06d835c801719b4072861d28da2c8c34688f92176002c0b68d5f042633220b6c66d0c3a1a3447f881b11f6239453583ab076e05b46e485ab21fe06443c585c50f121e342728a3f0e861dc426886ef07d21c82005c0e5001631cc65581150442332215cc3d708b630bc66441d19816489c448417383a205ca112ce3108b61cf488e8e60842b3a447184213887e0044110416d897e05b20fbc4bf018506ee3d382b8818719eca3980c3287d02c655f8c84808f19b400280b128da373c6ea861d0d1623ec47f88ad103606ec344812d050e46146af93fd1a2e1d2c0238757125250fc06d9273061a15ea0ddc005016251b46e7861d0cda375434588fd10a223ec44488f92176002c6399193261632ac23b846d1b5204542058d170e96075430e8929287e036c0c08345068e06ec112839f052e112c0469453199106ee30e8dd083570a9414e8419082d057e22d87a71d363b3404b8119269902c600281bb03ee19fc30e8c0b0036345c8438d8b231202c41df8cc88163253c2439185025a1a243d384a302be41dc058841303560d8476841f7800a373a0ddc66d000a4b446e7861d0d1e23e447d8c73001642ec42c8cab261602d408a89d91b5106ae141832302c902960958c1722e5016ea39919d287d006609480a502d1002e6398d5f1b9e12ec8c9400580322eac00582dd042600640028045166237c46f38db108a2016a01bc4b11b610016005800d042600dc002405b8c46222a01bc4ad0cf604f43e484bd04a6066ca1f892914464a8419590e5228e16b431687a503961774a3d805b1dfa3e0c1e5400b8692001410985ed05ba00640058d27093207da005c5ed037204f4177800b1902349c6f880cf1bce1a041d7833a801712b433d84bd04a616b431687a51366072c15781ab22ee51ec3aa898b0e7206ec1ce82d9001600dc0aa84da83ef06e46408db10d020b2a0dcc4b5190104f63e484bd04a6129422d815907ae1e1c10a813d23f600cc0fb80f50dce06e4012841306560c1a1a4d3fd04250bbe24c849719ed084e00c8c1b00320b740028211050e3202108c49b0cde1a0425a82130d1e0de410891de85bb00646e341478992051c26642079b5237246c5844f040d02ce3a583af0165051e1d7814684970ebc4424019800a0a1c00c423788a2289a059c499110a11dc1b34019816600645ac41339cde475a059c681003219b4059800d0d22241445e8b9b1586109c5bc40b38d020064336800517362eec51a91d311f6241408a8859117a177c5bc89d9064a0eec5c8826f171604cc5a48105016504ce94180db0167439c5b3404b8096439204ec193030e000a03dc3ad0932468a00cc07b003200346228ae3191e0ec417a8c7280f71a0400c800d0cda001434888f911fe241485d881b117a3e8c04e807b0166109c6ea8da919921d2c1d887c90336092c3b740b38d023e8c6858d170f9242d40e690a719410276340866d0d22241445e8b391606177c591407b8166086202cc4bd22e900660998005013a006411b87c10d26184c3118349190a0fec28485a501ba1f5c277855a80331024177809d0266001448288bd058e2a2447d88e5115a006402c9305188901666dd80d71885006609784a9020a0eec86d8135083601643c3801901ba0bf416e839680b30eec0a8810504da016424a80450cda31648ce862300f638042728c548837) (ReplayFast.packedGroup 6 0x2e6c5a482671585041e3fc8e3905f901f619284bd00f900de01b8b7d020e2ad201bc3a907562ae2003c007000a37b46f8867f0c3a371c09c8db1006e075c228888b1662032c60d84ad0cf64ff469384cf0932051c0c08d068273001c0028ded1b8e054c0a48c1b0272334c18780aa8273001c0a48c1b000a37b46e38df102a6187433f8d95092e114c4458b310112084c067813906f1052600380051bda371c3379109093623ec42c8261193606041af81491b29054e64081b912f208448c98d9518360ed406741498f5e08f422b8cd2823f2fb40628bde823300146f6409988a6125c2624089858a08d408f8099057a0224240810102aa0464a04413f91f621640f240f58932035e1d793508163054c494404180820f4a047cc4f075e30d200ec01d003501361d48be4803b1d2c9f6400b8726021493790c0800f00140058007028203944a98905117a007402680b108a2342c1d682f51b75013600e80070282023c02680d7094a094c33d8a2300b30cac02c40d7803a002c00380d708a633f41d682f51b45035e0058007000a05040728953120a22f400e80b18c3a222c26683ad1a6d013600e800b000a001c0a080e512a6241445e866d041e023c0b6804d015719ec252813e809b07446a18cf108a60eb4266401d8016001c002814101ca254c48288bd11fe206c30e866d041e023c058801d01ea035c055844b08a233146dd87a707720ecc0bc804c815712a419282530982391c44584cd19be0e7c21f82a521723a1c3a980ab1df9035e0a080e50c3a319c22880d681eb254c48288bd0c3a12144458da304de36ea00ec4a9028203944a98905117a187433f866d041e094c07a814902e6112c2288cc51aa20a9417d847508e619ec3d38e59133a39849538db31c8e16ac2db801d108105ce30e888b072213320a4c31318ce0e9c85940f5a5ee2a242428d43074e1332058c00b000e00140a080e50c3a19b4107808f04a602c486f80f51e8e32f466f8453111503d662f845301af222c64740b1811e002c0038005028203944a988fb11ca19b410780d702be12a461981c90161035e0058005000e0504072866d041e254c48288bd01ae07dc04740d798be07ec5444007811e002c3368005000e03d40a4867f0c3a1a3c47c8905217622f49028173050e311406b8c6682e719fc30e868f120a22f497b818508a205ca0c2cd0b018a35420b9c67f0c3a1a3c47e885106f2126468581d714b105260a48b3506e236dc6988451093205cc26481a9116e4b44428943f157e46140c08df3039a188c113414982920544242866d02e619fc30e8379050e0b1a0b9c3711b6e132445990bb12d60cf20a4c151090a19b497b81490cfe18741bc41518932125c67e4149a5ee36dc6988d9f1aee0f3c24c81a904de0c7c8d340f58cda03d40a493fd01ca2c6c33f861d08a2075c347837911f223f4237889d10a210a41148227058602340c0837715e103d60a4848501e9052625784b125ee0b1c58d8325077604ac08280a507260544176816481eb19b407a867f0c3a0de424b93fd162d03d69fe8b34800f023c0058005030a001c0a483d704a612f425291fb0cf6116c07a92fd1dae190a0a4c1850cda05cc33f861d0d1e23e448290bb117a48140b68149160603145884149858a19ec49480fb029105ce3368b351a6235dc19b817309320672003c0050016023c0c2866d000e19fc30e868f11f2241485d88bd240a07b458b8b0308a613341d78b3883db07b41038213825645cc11a81f321c9081e6228c5f08a613341d78c8e83db46240b641d1896603145448cfc82db31140628c50800f2cd46cf816d2312001a0b6c17302d906a624c866d1aee0cdc0cec3a11f2d061633684a9030a19fc30e868f11f223ec85d88e5240a06740d48abf16662bc40e4c3d708ae0a942088a7f185d06a60cc8c33020a12a4787826b058a06a410a419d830a19b433f861d0d1e23e485d920504a6067425e832527fa2b8c86083dd15e210fc0558220833b0614336867f0c3a1a3c48288bd27fa2c5c0b08a88830b2cd40b9818502da367c66c8199820a0efc22b82a521ce1ad4193813101460b4ca094185866e001c095840a82e74624968416d951222ec46f8a34811f002c002808f028203944a9861d11f62164763817302da300c228888b185105ce5f383ad05ea30a20b6c14101ca254c47d88591d8e19b41078bcd0c3a19fc1438bf3033205ca047c00b0cda00140b6808f030a30946018be70cfe187422884b10391061624d8185221223ec4828859117a330419f418586e236dc11b8d30811f0014005816d0cda061433f861d0d1e23e447d89052176216445e9205065e023c5f380c517e607441eb84a71c620cac0ce84cd08962f543d3830b13bd0746336816d030a19fc30e868f120a22f45f38bfd08a613340cec3af1851023e005800502da0614336867f0c3a1a3c47d8859011e0f120c2c66d184a34c40798b2910ba216446d88fb030a006c32386930af6188c3a18ed11be50616612866d1b3e43541d78dfa82db19b40c2816d033a19fc30e868f11f2241485d889d117a48140e881ed15a22f345f98c03064a130409583bb08a212c40eb839313f60b0ca1441ed8d1e23ec42c84a30936098c79a80db03da12bc25892f7058e2c6c6d9832502560eec12a8ed11c8e087a0f6c49b0d1e)) (q (ReplayFast.packedGroup 6 0x31e02782c1006e031c6a1867f071e057c97b8d7d027a2fca063c2c10cfe12cc063813d03860afc5fe41c3896604f4233838f0f4e3a0c5ea8295185d031e6d1838f1852099c6f8404f806e01040278b11162e512c56892f90966126c26588b510b24a0c18a8b30809f031c0208037009e350c020944b17e619bc6788eb72112457497b404f809e33f417a8d94809f013ca258be705ea306a027c7a7094e119c259813d146619fc0c080e5082e105458681eb0c6a121c02740c7967235f401b80c71b45065646f82f0818f031ca258c2882ff19b460c416389322f9a063c66f04ce217c692404f848a013c063414f896204f6337849b10fd04e63e1879c806f001c5c08163000e04f45c582c10cfe003401b87a717561a243368a350272077c482867b08ea11cc45e84cd08962d9c72c8c2f1762123c30a85ab029d058e09e8007006e2b0c5c587a7000a058c33f80e482c7058c3a18a3f02722eaa0b1c4b316f2126418f895b04d221fc06d8b490cd638ec5d8413d800e2eea090c66f13a1021e3178e0880af18ec23082448067021c101402f99ba0484017820d00660efc3d3846520d630bc14e83d9020a040c0e18ed10f5e0efc02b8c2f01020f6c05182fd05ae504a090cdd31b4200bc09e81950242389c0bf412180660eec19284ab13b20484093816300fa02040128363054e33720a3d139028d06fe3a987ad147d05fe0bf8dee832b374c01780331bde36846bd8dfd09660ea49fe828f184d05fe6138675137d04de58681370142020209bc0fd161a05dc0ff82a901010496a348b0d05c5043608686550ca615f41418487024a0b8c09b817e827b4ff401940f1815a49fa071c56314720c6a058d43f28e646748c240ab816e434a04cc4a1286901d61d293a0806700cc6e9406f9e520a5c953894e80db3a841358ea480cb05c40ca8002806737bc0198dfc80a30c7c062891b1e5100ce69a802f006601447138c2703da36e2028c033005e014449480db0e9636e42288179227501460198e27075e1d2c24c802f00a24c1445988b5217622b433d92fd1c4e32346dc82cb12ae01d4323863f1bf204540de82bb1bea432c6ef86310b4a1424037923b0ab501460a0805106de389c1d78499191a36e46d08485049e074c04c83cf114222cc85d889d1f4609dc21486490dfe01b445482c906422502028c3af1c4e32346dc8da11af6093c04c81731166192464a4033a31200cc1d78051094e0f5c3d3845b08260a5c0df8c2680a346041d7802f184e0a3c6d04033875e1d2c017820d095a00cc25f80890156084c872943f125207cc159828125a602c48084033846a4604256867b04a60ebc3a5802f260a22d444488e500ca0f5c1da87a725fa06ec22d8787027a104c8bb81810c860a5c15691ab1e5200cc18f873b00a235ba032cc8d046a1f24032916119b901968c093051172206c1d7874b1b4201943ab876e80cb35ec0179181260a22d43a58235008a22dc42888e50f9217a433d8253083a0ebc18f837501c603c45508df519ba064422f80510cc215ac15780650f461f8c019851324510196229824f093228fc11b869d12761d5418187f50c26214c1138065039e0d52028c6710d0a014433385a91bbd08de7858989213908d68c09305116642ec0178c8d12ae37e20f6c45103d905e624c8178801312b433d9425001105960d480ad02c90856243848d07b63bf2017c02f1bdd08461de823480ab0eec192805483c704a40124015914e00520e4c7a71d0606a64a79185091207840f3810d010250520b2d185025a07840f3808102c9044623480b703c60b4c1239071088902963c384ab098e0ad417e83010caa4bf203cc1811a9900a63d3839b00f241ac01481a4805f00bc6e94055a2e61384260812b03c2079c0528081054900be6fe805527fa2ee4613802f02220a1c646411187760f446dc8215042237e411b8da0805f00bc6469185025a07840f38081040e04440568165077e3372017cd7b27fa309c0d48db9005e08546fc402fa7fa309c1d481c9005e37d46d0929b0c76119c05c90d0835335ec23081a91bf207c44b08635016e091a0d4d3fd184e12cc34181a880f30eec1928078857306044e342a98252444202ac0551bf90a9605b83bd02c901561528bb900aa02cc69a4055984e19ec494943f21b208cc02a8cdd01425142152c2a51af600b469a42a59772309c6bd8d35125250fca1082bb0e96036c1198df5288e028444688b10342377c14cc5a50c7a385a135c469078506960d281b30049059e2d28166846f119c25581c91bea06dc1c18cdc8423113418482111bf101e61cd8078846b117462042258142091210fcc091b41083e1df820e842b08446d087870f4e119c66e83bf016e0a94487831b07c2504a108c26f116a21644aa8a13030226cc6fa420f854a118c1c64207864e50520f6c3af14510746319834c8393226c8c688651b4221643d38955030241ac66e41a99ba637f40598d35093606a426583a919ba0ff46bd41a988c2374c6fe80b31a6a22cc45a90bb10b209ec4aa81cd030206ec6d08a131bea19dc3d2863b04a2035412285e3015a13e20cec2b1004905e60bc942282df06740b78b98833b0ea41d28b6c82f3246c04a4173896611341e789f3012905b62d28e2282ab0ef449f4153889a0c220a4c6752505051e9c1836a8273) (q (ReplayFast.packedGroup 6 0x2cc5b94131894219bc13041298cf61df451f412387c60a1c00c41058e620c6a00cc02d0182012409180070032011e0ca8b9a80332afc33d84a316b212ec5cd8047175e19ac17886150b56477c8d488fb120a077456088e5117a36ec08282ff07ae06645d482070302057c09885c70b8a13343c484e5089628fc2098b9f06b2169400c4047957e2d645cd867b25fa1d0c5d883a90976093c33d867f0cd60bc430a85ab146246d48d488fb022a11d45618bab115a2394420810505fe011c103857909a204c419a875702d9048e024867f018200b425381230f4e04a425d800702de05241eb845b0376104c0c08297026e18545d88b9b1da228cc3a18051167904de0b78137169105260b784bb16922e6c24d84cb116642ec09ec89b172104de0908b9a825303bc5ac867f0c3a31cc25981211799048e02480c1024604a41da8007176205bc25d82f1120a22f45cd8ee916f104a60608123097601240038129157e2ec2094c66b0c2a04a2091c049157e00b406080ef000e19fc091861516a104a633f868f23be24140ee88bd1b762e342ef8b6a82472d3c5a58b5109660802063c4bb0d020f4c06340a58cde19ac5e34049809237ec02480c1005a02940918dcf047e3092091d44b000e2eda052cc6d18f6029433683a90966512c5e492d1259102960038b52810342ec71790b48093030401681231baa323c002863508ce2c3425987a7009204a41608e83185204dc1cf80a503de05dc0408206826f126c3d384671d06079c31a8a3309960604459906b138e42ec09b90b5040e07341128e56825304a41d08d368253323c024909b1851048e060802d0292076c02480050c6a119c3d3817d18260ffc09e812324660ea484d8c1f182204a460d41638752426c0b19350827b12cc006813c8093012400241db800a18d423387a7009200140be8435075212cc64281db024607b4265849b1799076e00681da80931e9c2538049071e027c33d81af147e1b8c13991770eaa39ec8d5856b1c0507b645d88df06a5076e5718bcd10be31120a4c0c1005a31cc00281490c6a119c3d3817d024648cc6e38dc91b8204a62728621205d048e28485a500be02e42ae812902464e0c0d28416829300140be927507fe2c8a030c5ad0d0a14242d280b90aba13c4030856d0246166a077c0ef07520e8462140ef98e20e9461c4015893619bc25a8681146a23e447d890523a642ec42c88bd216a226c0a484c900d6076c22a80cd01de00520dec1cd0302112c19c40c19a8600de0d4802d006e03040de41ab8cde12d434088f911f642ec42c81ec81ef0aac07b40c188ce25b406087a718a2357c0d58bf283db42d413e81ed216d06ae3408d6b146a426c47d839f10b206ac65841e18cde1a420dec1bd03c107b6032928283c3357c5f981e11af9079e31a87a7094e119c1eb90a50f9226f4766841304761fd20f0ccf1016635aa0ded44b0351012631a82f6806f06a4233802d006e128c0068049036e18ec3d58797248a0f64121838121a1012601b81a9005a06f40f684670f4e0784160867f009212d40f38b0b15921854178812111f60e7c42c81ab15cd079e024827917e501260f082c1160e355c5f58d5505e203a447c88fb217621640f3804904bd07b61608c4715ae312c5df8615093631247d68900837b00dc1c781a8806f06a401b8d291c4a2adc34a929a80bb1eac2338e6907b638ec0de83b51a52389402e863b1da249c48bb8e670f9900de0168c51006e01040f0868103da07fc6728bd7096a4b220ffc6810d22241445e85df160e51745f54037805a31440d48cf1008206bc3d3809f04da06ec51f829701b61d0c1a18889116a00dc25c8ee91abd07b66ae8bf104f22c3a0f3c2c1113600345f48b0504f235120f0c66f0cd62fba01bc0371a89074e0ee8862839f12641d7866b236907265eb83af17e100de6a785df19c500b601680371abd00b601680371b1504060db84a308c607841c1402d806e073c016810108ce302c6ea866f129e072468b84871b8e128404c80f3111a207415c8264805b073c01b8b231baa074c337802d1a2e0034a36869111f621643d38dc71db606048358cc8805b00b46e341e18f5e3b441ac8ca683a7512c60541cf806e070e0038b9a80df187430a8bb0806f00dc0378d42824b0e7c0b24037806e070c03781cf0cde12cc8c58da3024a367a0e7d18503c2079c1828bfc838701bc086c007171501be0378037021a06a40808bf308ce07246bb867f1ad6006c67841a9800e2e02086c10d0009057e1d48b64809b0e84026406f806e01bc9fe815f032b12cc003800517562edc5a48bbb0cda049633f849b07523e5a037c1a9289606546148be707520c7c3d38467021a04946128c1f0cfe18543358c1b0e961a2c47d888900dd065624d866f021a04940ca8d371a6219fc0ef4195a37e03146f38ded032a22ea0d9c49907423ae20d4c1a9000e00145d58b7916922eec5db8499157e1d2c4948bb101b618541b941a9800e2eac8df8b7882bf128c4a781a9090e06cc1588467082104962338e251a5218ec86880b7156d043631a812482034364a18810101f60432092c125036604940f580ad048104f659c8b311606092c56840c7a5f204844338499158d013e30a945e806f031c5888037009e031c58b838f25f204f424d8ad0827b0b0433f81df1671) (ReplayFast.packedGroup 6 0x10741438d6b19e219b4a108d5f17e64bdc22680f325a9008e2608255287e19ec07c84ad14460cac0118492813f027c063819b28d224a4256867b1446034c76f943f034651cc143825500821a24084877d02524f04118822f22ee46ac3c0865b258e45143fa40c785d6027a056c3ad2111027e0568dc9018e19bc05680e7013e34b442f8d7281cf031c056809f0cde34b475b84b11ce236ca04fc0ad013e2cca063cc1f015b027c056810f0082031c42e8859107a23ec178828702b203944ae8d5f1646345c08a83a301ce052a0acc041018e216447d8d8b093e215c126866b1abe345c6d4831f079e12dc45486490d21043e056809f050e00b4509885911f60bc407288b504de065c24d866b030a257408a810f05f64aac41d8cf0821f05841e98a32818f284c58b896f19f902b660586891ff60a1c01680ad0c92192c5f38c0302e62fca056c287005a02ac24b809f15a248f43358f96815712cc5f94081897e020204fd189015a0a1c04f802d01563722056c09f183d02ae6968db31bce12c42268a26813f19ac143802d013e284c24f8859116a23ec05682f1005a19ac0878337018e13247fd81e9089619f434786130c4202aa087d46f005a09bc0c240ab8156091c05c8ccc818f09bc6a580c51a09027e143866b2316462404f8c24815b02b48c58dce815b185433f80411b8e345c6c5945f27d1027e02886150cfe2f9c6018c0b17e6113404a88bb11be1a2a040c1e90156091c49180ad07ba0b9202ecdc91a46373a026c04d03910146143802c80830144335866f00820f8c040802d006e028c0638bcd035e09b404f805d01b60a5c0d98c6a818f2ef402e8c3c80a30f8c0408049021e185405180c7008200b401b80ef190a34a476882970e860144639410f87c6031c0208081009219fc01680370d1e241445e80c518e5031e02083e3010200b462240a785e62bea020c0a328960104053866f0cd62f9c0518c1f0c760562053c10f07c602040248037014e031c30a8613008205661f18081006e12ec024867f0146307c21281b7039a09ec85d88b3018a302a087c3e30102012401b80a7018e1854051810f0bde06ec0c092c310b222d40628dc8821f029c25083e30102012401b80c70c2a184c18f80410976028c33f810f1a52109476881b7052e1d0c0e6827b10ca42ec44488b3068203141d28dd4821f043c8df8de6821f06646d240c7897619fc8ef868f03ba23ec4828859117a031460592c3030206ec6d440a787c6020401b80a717ca058c5ee40a787c6020402480a70bd2028c06385ef02dd031e1f18081009217a40ca80a70c260f8c04080490cfe05b434840a797ce0f8c04080490cfe1a3c47d8859006e12ec8ef81dd1a1606ec0c090b71a2d01061f18081009219fc01680370146029c020866f0cd607fc5f0404187c6020402485e9014600b405380c70c2a056401b8041078e043c7b98c1f03da03cc597415982b22bfc13c8be0818f0f8c04080490cfe00dc8d4868f040223ec0dd8859018e060457c92c31599080625d867f23521a3c8ef890503ba22f48cd80c515ed06ce062891b036507fe335821d14022b3a0f6c37b1c6506de05b947c82fb4c145e940818146020414380a782fa17bc33b81b708ce18ec3e984250b62434412180a70415079e58d945d1805076e6d48199897207744a88dc88103028ca25808082af126425a91df236a07740ab419599fe074c6894157875e36ea05fd44b0145020605f82870102311205fc08117ce02fc040815702df34b430a8d3082db12d405184670d0223e447d90bb10b209ec93e90b682b3344430a8d1282af1a040408d1702ae28d46934157896a028c34088f911f642ec42c827b216e07340c08400817f02045f3868101020a1c051866f0d1e23e447d89052176216445e84670f4e05640ab849b08e242d485b8123022a07340c0839f20ee105c05f848707320e4c685870f2516226c12286351a61055e0408d1681db48346404081810203b41438bcc81db02040ab80ec82bf02cc6404157850e320408dc0b3191d03b604082872146006c634408182ae020460f80a3185219ac25a84990d020ebc982887f236a22cc30a8621217642d413e81cd022a2b4461281d1182102060ab836f07c6028c106808101be37da040c0a308ce12d404080ed0c2a046a0acc467094e02d40dd411b8f4e028c21d8dfb1be222141cf8cdf0e5e221c27e840c81db19bc340868f11f621645948df0810312d434083af260a048451988b30c26060404040df84f219bc25a8681075e4c1451988b3116a42ec42c90b504fa4b94035817101da037c0cf811b106a210a0abc13d1815053e26987f4827b1a0400d8dc682470b1c265411383ba09c205ac3d71e5e069402cc25900b102a605a8dc6814705b41f1801901520eec0ab83e3000e048c0518abf02262ec409e82f08147057c0898b5901462e6c0e9816e822700145db40a982da0f8c00c80a921be05643318659055e044a054c00702460f8c0b682c10cfe053c55f80a90d2204f647c90bb027a2d620a7c67f02be053c34880a3173623e485d889b02df261c00a8b3e829f2d5c5a78ab1169a053c59d406f80de0fca0b6c123000e2eec00292d1000e2d640038b9b014628d448288bd0bbe2de2051c0071755022e05182d10115057e337866d168505263cc88fa826f)))) (q (q (ReplayFast.packedGroup 6 0x4a485d80bb1136360a026cc29001f00e400f8065009a01e42dc80b30d02349c698800f146901e62dc80b30c36347405c85a51a4e19bc3408a35213623ec1cf8078816719bc1b784b50d02050410680df075e02cc2ef8a33116622d40c981872176216485a827d25062a0c001404d8d02010405b8bdf17b2013451a40b78d02177c45d88df00d728d460d403980ca014401c808f00d6310c0898bca80d704b40208051018e125c09880f7186a12cc0ef8a330cfe06044d98c3e80730194028804100d631746218bcb18fe2ca442c8677116a09bc6188c65016e0ef4167815528fe0b6c1cb8483065a48ec01c406b80ca014402080c70262125c096806b013f0144622407990b24a240b4406b80a202cc0dc80b3075e0144519818100d626cc63d406b8cfe3e5a00fc06501e6007c03580790cde05fa03cc4b50d0203d434791df019623ec48281cd0896216445e90b7013e039a035c10f096a1a042dc80f50d1e477c0358121019623ec0e680b30752112c42c8c91216e02dc03c401f80a2023c00f411383ea221463f401f808201440638497022630d4259801e82270144096926702b103ce03280f3021f19bc07cc66d183503ce08984b50d021a3c8ef88fb120a073442c88bd01e603d4073826f01f234241088c9e81cf01040738cfa81eb043c07a40f382261a043478905117a23ec42c84b523be073423885b9041a4c14079826f06de059a089c051025a044c621811b18fd04c6337866d1789044e02880f718760fac34940f7825a01440af40cd8c5e018204fc1810c76091404f80b7193d01ae340820d08e208b4347806b11f6241442c88bd0bbe03cc24b810f236a42dc94183a90326061c06689f501ed013624b84b511f2241485d88bd216a09bc02684ca81f318ec04f40f380d6010420189fd216e4a0c01f8171033e03340a6406580ca01440798c6b180e344418c8dc281e70874020811301f2217442c88db11f600743408a351b8d007661c8c7118d203cc00e41139786086460240f981f204c2077c04119f9027e24d866f096a1a0412780410242032c8ef868f0896073447c88fb10b20984131818107ce0fb41998245115202dc9788ece813b11340894065813e1a040328c1301de05ac0b1809d1a56284c42b8859217623ec85a82f110320734697834d1a35027624d8681028205bc68f8a0d146a23e447d91d3047e42ec42c809d216905be25a86811426065c42b8859146642ec45a88fb075242d41378a3519d232640e682111a05058e032809f01de05b46fb8c1301de05ac25a86811426065c42b8859146642ec47d83a1216a1a3c17881cd0c42058c6b081d11ae9058e0778c1302d6284c42c88b504de1a0447d81630d1d05b61d7909a82d7126c3408041027e33dc51a88f911f624149a890bb10b222f409490b504c206f4a4f413f8d0204fc34840ef98261a0407a849701de2f7c51a88f9120a4d4485d88bd216a09bc02640ef982603d40778c13069d03d60208bfb01ea2f620b3cca11a160844678409d84c202741314163887636ec0b0c0bb19bd038e39880e2827f126c33784b5008223e447d89052176216445e90b504c2527c77481cd0302112c19c812999260ebc65d40ef896a23e448290bb117a42d41378ee9009b0734026409f80a2010404f80c7025a03bc0fc8c3d003631e2077ca130c42216445a8c4502b209bc0778c3118ca02ec63a40ef816606e498240c798ba30dc62b80b31781027e02880c7013e04b404780a583f628cc0cb8c84811f03bc047409f80a202945e68c851426216445a88fb04de257c3478c8b25b6319c1de92a280cb0144020861318260194094809f0d021a3c47d8859027d027e3098c53013e216447d863512be31b2094c0651826184c028804117861a04094413f81f23444098ca1319e503e659481311b86065c6c340658c2604fc6098681096a11c48ef8065021e1a3c47d8859142634b442c8b291bcd01963098c130d1e241445e88fb10b20504028804101f2039c09090b7250633e44fe8cfb075201920acc0c5189202cc627413f8c2601440638bcd0d2601de03b88fa825b01445e64129827e1a3a087c4b50d02125c8da868f23be0de448281cd089a22f402640f980822fec5fb8bd9039e2f02063c04118bd027e5e18a1318d5013625a804d013e08442038dba813f05f45e7407790b2284c642406d81b60e1a028c255013e01b402880e50c5e16b434381eb0c12476438883010b5a18bc03b82de813308e4348408196522cc2036c09f2842020433f8287005a01b4337945d0d2208e4693406d850e00b43448ffb010219fc0288be71852306c5f9806d093a19b425b887f18150206028867f15a201d6598801b160501b60f38d0a80a301b404f863b02d601441b780811b62300c6d491bf1a1501b603a806d231634c2036c09f00ea03e4036804100ea031c04c40f982d6462c6124099805a17b46cf407580a20dbc016867f00ea349c3368d1704de025645d88df0d2101d604f8051012a01b61b7802d093a0f3c25b806d0cde09346e38dd501e61d2c04c8075111a193c1e6406d849a0dbc22683a100da05ca04ac36f005a05ac60d8c0b089a025445a88bb1112237c614866d0cfe1d2ca23868b01b6186c09681671821039e9828b291b25014604f863b00a2031c1438d510103118404040c7813e) (ReplayFast.packedGroup 6 0x22c18e83511db222a2045c4ab0f4a0d949da40778cde01dc34840138776169409783d102d20b1c009408782ee0742036c6810cde28d40ae88fb022a21640368168807300e462f407d99160334642407b8cee09242f0407980a2078a02ac00927fa302c614807900aa03e4340849700f6077c5f9407b80121a041e88c1b146a241445e826f1805015607c807900aa125c055807b0cfe30948c58bcc80f700240ef8f97024a2efa02ac00900aa2f3203ccc2917fa01e43408c1b146a241445e807b01820ea4266844b11f242ec47d88e50012015c44d866d0f4e300c741823d00a20f5c2f78181034a3a6c27e8c1f007a18542d59321182101ee5fe800900522f5203cc00900722f3203ac459016901ce33890ca80cf4e2c0a34063824e022a026c4b5009901262f4804880c3095c03e401987c6006202bc3e3009100de1f1803680a303f41034007841a001a01cc055005900ae2b68e02803f19ac0cb868102921a3a007c5a70055002601c8d17001e018400480e50c8200e46e4803900ae007c3a58dd4803f014401c800f00c2428c02b800901ca507c15d83e51b82103466440098cfe003c2568057001206c431d87a5039609b42f1874301b6138c1ef8a34801300e46e4801f05e223fc41e88fb115a1854007803900ae01840338041001219b410680790e9606842bc857b00e6139c2b4863d00ea2c8c6c58a6b0762062c23d814b00c60db203cc0391ba901d617888fb11ca18542d5866d0b8e1e2417888f92176226c30a8da91b1611847d3407380723702033c0eb1645007e01c801e80c3015c007943f125208cc0c094210576036c01c8dc9007a0182032c1db1b9d018603a8dc080af371c01cc0570d0201cc3368691120a22f4033849700ca015c01c8061160501ce01c8d2680cf00e40774065801e015c3408039284250fc49481810466036c07d80a100ce18d40f7824708960194693866d00e6125c03c4073808233e403a8cf480cf003c494943f0466508415d803d001e00e4033892901b650fc0c094211a5a01d468e4067801e24a4a1f82330082002402b868100720bbc67b8d21013a340c0888c9880af00e404f403d81420a6201cc039007a01cc02b804100f619b424c80d7162a01ec336849901ae1a0404a80c504de2c3c57783f71b7500f6039803900a200f40338ae2810311346164079812a527a039c00f287e24a411980a100ae03ec03940758cda1394310807511f61a2c3238645053501d645688e523dd01cea3981770c6a091c28a807280cb50fc0d19473081d00e602b800f0c82003c02b803900ca37c424c80cf096a1a0443f8b3080cb18d424c9421287e51cc49480fb046605dc0508247089611a4a4f88bb11be50fc0d1947319a2103c23c8cca807b0eb401e405780ca0104028800f25a2050407280790102109c45990bb216a073445d88df237a12641d691a3036201d46ec8057017a334a03cc065028203941d680510932020421391a31176237c03c4081875a3204033c2f5191d019604080670932019491b80d71671019e0338081a842003a03acdb1013a3652033c067001e12640208009287e24a4119807505c2035c6fd4075893201d433680d71bee18540ab811119bd01d603a807985e2379a03ac905117a177c6f8406780a2322c020800f00a24b44033843525a2323c64280751469019e21a8499037231fc63c83af00cd01d6a1f892901b6060464583af120a22f447d88e5111212642d586150b8e1e2451f8743068a0d0c23b821b07de317a030c4b509960ecc69b403d875e2b82007c00f00790076340866f02ba1a4425d88fb10b20072026c4bb1abd00760608a131aad006e33683fe801f003c08a801b003a018434084b504f209f443288590102006c0308681001e045425a827d217622cc8a8844b10ca216485b818111f209e400e804115ea284c1378aff15ee2b94043804d014d0186028801d0036003c08a804100c230ec61b8ad501d2270442e883d02960ecc621406180a2006c00e800f022a02b4571404d8882039200ec01b0cde003c08a91d30036126c337800f00a20104063812f011e00746218c350966077c519867f0302065c2028c3e803b0144007801b025e056407688b48037003c08a8051009a018434084b504fa42ec459801b003a2f7a030c061158901360078115025a1a0425a827d217622cc097811f003b19b48e9401b884e2b42007c051001e013403a8041003630e457c8d0f19e61a044f289c080370074340945d00362c7a00ec66f003a2b6c4718861215101d6605804d809a01d4028807904f2311203cc66f1d6e09e40fd82c71866517416789bd25a101d603c804d001e1a0403a4079801e01960288ae2809b0144026806117ce12641d691a3183501865e28bbd075a0bd45e5404d801e2b4201ecc0b0cde0144851945b015100e60288c80801f00e4007803d18150086963802124d100f609e8d168073003c00fc05118e5003e00f8d37001e007c6148d7d237e37c200fc00f0072007c01e823f19e100f601c816d003f02dc5f3400f8072007c032800f009a34dc03c8613016602ec6dd8dfb03e2084401e80611bc100f628e803c817712d42268a271be102ce337813e80f3010430d80791bc202e42d28153096a184c0b08daf110a289c1cf844b01c6330a03cc4b51b26363c594888510ae)) (q (ReplayFast.packedGroup 6 0xe40d4401d800e007400d802d07c6002c087800500120b0433f80210092002c160867f021e011a01ecb3300322b42010c01b005a007401e8005821e002c0028b4917562b0c0108098807b002c00482c10cfe006c01680298016302c913866f28b60e1a00ec01b005200f4016800b000a039433f8bab158619b400e804989660702014c00b000a039433f80cf003600b400e8497007212cc561806f0389007601c8b9a8037002c00d8c8f005200149688007003a006c5ac804900120404619404998be3204336804d18e500de4e08bcc8053006c00e8435000a4b443488905117a012401b8c85190202fc014826718e501260248c5e809b07ec504404998a231cc24b82fa803b2b8c00dc049006e0074026801b1be1013659c801d809200dc00e80370146512c568823f16450126024801d1ad635f433680c10d0201345048d5e803b3a2c434883d022e006c0038df117560ffc1d580090cde033c0a584ab003a306a024cb1116462cc4340866d008f2c5c59c849703bd00fe251845900b201d41eb92cf1e5e067200ec0db003900f6887800880730afc0044005800a0034004403583460954344810905d20a44069877c805319ac5f98bcd183646a44e1861505822f9a010c67f176d007633c8b8e80270f8c00940198c2a19bc33f90988027302c337867f1b92013c0f2400b80161a040018005000e028c0098bab176e2e6c5c5866d096a125c04e8b911776035c0ae81fd16f1004e005800301461a040038bab17022e6c5c5866d092e077c5dd400b8006002c0038b5880170a1c005801d0031002e005800700062d62005c0130006001c5cd8003000a001c0058021168a2ed409b81188043000c005801f000e2eac33f8003000e28d447d885916522de2005c3bb098204ac12a8003000a002c14440138006001c0098b80803f001c5a4401980060064058401d9252036c25680031596070c0448019000e072c3a18bbb17022de426b81788027001c023400b864a27640054003801200741dd812f00a2007c001801300aa19bc1e88021017218f42d28169020601940bb8e2a8043002400e83d10956007c19280030026015433780671b8237249548dc700ca139431a902e803f002400e812f003e02e41dd85a502d2000c009805509560f440e583611a52371c6c58da9097201b200fc009003e007601480210b4a0024028863d0006004c34080550cde096c6e38a35003a23ec08a885900be079403284670f4e06ec1eb8e83034a3a6c27e803c8053008400485a500a218f405c84ab03961d4401c81b5034e024403c850d0b3a2c842b040218042000c009868100aa19bc00484ab1b9237046e392a909ca00d423c8d8b11f601243d388e500ca00a402e40218006004c02a929b0c761a0433780090956072c3d2825d00f60134348815d11f223ec08a90bb10b2008413d81cd1b9e362c44d8f3b1b52060423085e3124a0912014c1812489000e0098003007e00241b7868100aa19bc0a080570d2223ec0d5885913da284c0148a4c80af00241e8868100aa19bc6d98691120a335445e802904de366201fc003002600241dd812f00a20154340866f007e02e42d2816900ee036c040928310ae42ec85a81cd04a202442868063146a334a01fc009003f0eec03940038026002402a849b0d0219bc0a091d30d2223e447d890500ae42ec42c88bd216a4a0c85b9151039a05c406d803f0302112c03e8003003e083c66f4003a17642d434081df147a000a00fc49b0876368c00f8df6810323e447d90bb10b242d485b81cd030201f605c8ec280ef12d402a849b0d0219bc22591af28ae4b5202bc0090956072c3d2863b00aa23e447d89052176216445e90b5216e45440e681810896178c122825101e1004e03b801318e500e625581cb0f4a19dc2f185e109e216c403c802080270154009839f00120eec03b81fb1466060433792c90cfe4b4402b89b3014a00e203bd18b00aa004c1cf8009077e253c2578cc90cde4b2433f8cd88027004c0474073825e014431d83250956022c3d2867703960d94048807b020e145c3b1865a802701dc097800902ca014400980b90b4a05a40818073010e4b42039c0550cde02e409785a502d2036c941885911f60252009c01300aa002403b81650cde01f432381f9190231dc23c88fb10b222b49418a1300e6036c7558c5e80fb01dc00980550cde00240b2869111f6216485b81812506036c097832509560f440a2836900fa08544e3407d98be241445e88fb10b2284c1378c60802700240b285b9002619fc968807d04b9004e03b809f00aa19bc05c812f0b4a05a4004816509560f4400981cb08960d8469481050102317a04fc05500120c94337869111f6216485b8181011501de03b808f801205946394077811e0154004816500ee19fc02b8c51191e00e41d480a480ef00240b2808f00ee02560f0805480ef015400488fb00ee216433f81f900ae284c01c407783f6015424d8905117a132c47d8859001202541d480770181025685b81810cde4a0c06d8c83142630cc1078038811f015400481650cde1e9433b808f019a4b44a2d85a5017218ec3379283216e036c0c08169276a178427885b100f1023e004816503f60154337929b04ba00e49688691001212ac0e587a50936093447c88fb120a216445e90b7099206041f683e707e2) (q (ReplayFast.packedGroup 6 0x260a08008808f0f048d9403980320f2201bc093003d00ae1d8802a805b3e1c81f4015802a114c016402f804e00bc01c8197008d009e02c8037004d01a639482a7062d01767a7805d1f69019e00e800c8037006c80d4037831e00da032c0190015018e00c8061803a002a02fc5ad0b6a071a02ec11d131d000e001821e80b3000c60e405780062ee202ac003056d014e001918080a3000c713404f800632b2026c0031b4d01260018db8808f000c5d64043800637d2020c00318f900fe0018c6e807b000c5cb403b8006371201cc003171100de0018d96806b000c6c4402f80062d1a016c003197100ae0018c9c8053000c613402780062fe2012c0031ab5008e0018dfc8043000c6f7401f8006377a00ec00301a1006e7a88fe700763a8c7fb8311062e1c0400e901900423e5400f901d22be15249b2852700363dd480f913906fe172c2e890250b024fca010d01d0a92056c2d3401f828640749b28f74803b1c04291801d27222c2200ec01f1f2a1c049c485230daa01a401d882110da2304521809b03b20a8427580eb066206447ba801d1f6d007e29186d500d200ec00f84eb004220844368a43013649640ec82a1028208347ba833103224a847db80531199008629192b4803f1c049c8401d80a64dea00dcfe720461b3c3808f5100764d947ba920b053e325c436887310ea10748a089331052006c813801d203e03842938fcd030645ec92c820d041217a48a18f94803b1b3c8fa8fb707ea1f7400087750f21006e9b28f751ea2006c29387e7203d006e984829e8033000c017401380063232007c00b0013000c6e9801302a2000c00480e5033651a48c084ad0cf6003c45c8a23103600ac3ab80031a6a37f46f783ad0711003e00184cb004e003a00ac003198d004e00480e5092a0024072801306fa04d4657817702f60092009c00901ca125400480e50106004c31a807f1251004e00480e506fa18d4254810b02ee3c64a2c84fb099e14540d681a301b10026a2580090019003e1d98d3280130014004800f0086008a007c0030012125c8c08c8d0d06003c04e8db8801f000c59b8497001e34d41d68dfd217e177c08a88b3117242ec40d827b039a337416789df214e06243e787571cfe28fa007c67b00990026004944b001b000c6d04009801217a40068929095a19ec51180d31c9a51ac76f943f034651cca1082530d1200d40848667147e480411887810b6e45dc3fa91e51c2a003a006c2bf0011002e0018b36801300240018d7a8013000c0028c8d0006125c3418e6d166d001e0018cdc800b374c001c01b050e002c33780050146007433f8003000e32045718c73070a1a42003c00b0cde0014051801d0082006c0048049000a028c00e8003000e0f8c13c8973002a2cc2005c0050146007433f8041001a006c5e680091806226c85d88f900d50026030803e800b002c002810d003a19fc004866f000a516c58b8d8b1d8e3652004c00d17fa00160058007000a004c3378009003a0b045cd8ac309ae007a004c0050026002400c401f9c962de200cc67f000a004c337801b050e00da004c67f001a09d400c8009005a00a2009c00d18062b4460584b1003e003400e867f1852043c5044005800e0084002801d176e51bc5ac40058042006c33f8005050e2d62002c005002619bc00d8e71006f0034571869111d600da010c005002609d4340801900120074010802d84f200b2010c00d005100665cd82791585004e006801f001a002400e84ab0c2a186c60f8c1108c21e940e587530ea2025c9658020800b002c01c8005002619bc01e801909ae011c7258b7905ce342a023c66f15860b9c58d4013803a19fc4af88fb120a216445e800d005209bc6d88ec7163500160098007001a001201ec00d058227e400240138072004c00d80090cde00744af88fb10b23cec33f800d005200f44e08df10766222c1f88cd30f4a18ec1dc9090807b0074004801b1ce200b201cc013001a007c006803d120a00e445e8c0304de302a01ec01d0cfe0034087868e807300e400484ab001a2b4433b88ff10361e940e584610c76035461487430ea200c404b9280807300346054019801a302c5918d1728c2006c14390a2802700346098007000a007433f868f120a22f4009826f0072003460180191b6500e60068007000a007401e8c130cfe1a3c47d8859002600e401b8e71003500e625a8279141230a201bc03719010036003800d00722d64143801a807300340238bab014619b43408b8b173612d45048bba801b003400d800900863204006801b0012010c00e866d0cfe011c3488c73120a22f464783b3017e317c24b804f02450036023800d0cda002400e801b019e06fc6e380391b62226c85d88b3071e09bc6ca403980720022006c00d003a002400d804f00a20e3c0e98d8480a312d433f8497141202746dd404f8cf60024026c0d50071003600e80090282006c00681bf007201260e98da8801b19ec004800d0036035401c8064808f002c5618009008e0e3c58b404780360024021802d003900e609a867b064a12a412984bd00c2451c86082a301ba0b6409d8188805b19fc00d8b2315c62cc424b866d013a474c58d811504422bc2010c637029d007600480030581006e00e81a9003a006c0108bf30cde00b4004800305822c4433f869111f621644e08d6a8043) (ReplayFast.packedGroup 5 0x3280050002015c0a08063001e00a401183b3000e00240288002800f004c003800100ad001e0a084b500460ecc031800f0052000e76a802080030504005800101ca00144bc8066800300040038009287e00740014007800250fc00a80288003000400e820d00210006011800110a222dc9f58004800300340c08141001603940008007044500060a0800b01ca060400c800d003e0004113800783aa004a000c08d042e050400580e50c32184c106800d002e0074256892928e600048ce8175234a072c0198085100e009400d8006804b117c003400180d61f6c3f787e50001007e0a0800b01ca060400c820d001a01541028fcd044e1f6c3f787e50c3200060008fd51fae1bc43ba8024803300dc00f822a801b083400e8009006a005c0c0814100160394011800507664fac45a88b9116e226440d8851001a00640eb828b07f2089c3d887b30f12186451f8743007a008c01880258d8a461c77640198012012200bc00b003a08340a080030012011c033802901ca00b400a897903aa00ec0748f6c802b008c01f80530081002e005841d003a17a4106802302821a1400b804d0f92000400c80c9004e1fc43f787e508be3f047e386f10eea1b143dd893b128624c4441878f002a3ed4015876d00b2009425583251f861b847934015841a0324735841d00720f2c1b784bd09560c94860842d085e3ecc00a80710599006633b8018804f0074033804d041a032402140198b5a1e943168132802f0a4c342801d02821f24256867b287e51cc02d90f300be10c430582af0a261f8c2218a2280171a1400e820d006a000c33d943f28e601148ce805f009610c407f857f2039002600c800b00121e94030827f01ca12fc54f868901860a1c2be90c3004a07cc0578017004e117c3f887db00ae00e48068001009a405400f877500ba13c43b440278016009433b8061027240141e384ab00ae200c02682fd1f6e263c0278038802f00640308011800a00bc02b4009897e006454f80270012018c02d943f125251cc140801700220a12027c45f05aa01a2017c4530019009e54f946f00320184064802f01ca015c0138fbf0032002c03387f100873edc2298004804f015c30c8042802b03240138fae8013005400482eb001500560318057002a019402781f708d640141438038809b00a40c68066807b007c01b8228806b135c01a803c8007001400c8003001500d626b804d089e00d2027c287009d002600e8008804b0e5401183ab0049000e02880290042000c90b405380a60a32035cf51203e085c7e64059a78a0be200fc61f003d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36681 : (runProg 6 (evenMask 217) (s36681,get4 s36681 0) p36681).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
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
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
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
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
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
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  intro h16 h20 h40 h63 h80 h102 h103 h124 h126 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u64 := (R u128 Z3264 128)
  have u120 := (R u128 (R u126 (R u124 Z3301 124) 126) 128)
  have u112 := (R u128 (R u126 (R u124 Z3302 124) 126) 128)
  have u96 := (R u128 (R u126 (R u124 Z3303 124) 126) 128)
  have good : Claims4 f s36681 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 (R u126 Z3200 126) 128),(R (R Z7418 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z559,Z4322,Z559,Z559⟩,⟨Z1343,(R Z5133 u112 112),Z1343,Z1343⟩,⟨Z2230,Z5915,Z2230,Z2230⟩⟩,⟨⟨(R u65 Z126 65),Z3505,Z7590,(R u65 Z126 65)⟩,⟨(R Z771 u80 80),(R (R Z4606 u102 102) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1485 93),(R (R (R Z5284 u63 63) u102 102) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2386 45),Z6218,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z284,Z3762,Z284,Z284⟩,⟨Z1028,(R Z4809 u120 120),Z1028,Z1028⟩,⟨(R Z1786 u39 39),Z5444,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2591 49),Z6494,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z459,Z4062,Z459,Z459⟩,⟨Z1175,(R (R Z4978 u63 63) u127 127),Z1175,Z1175⟩,⟨(R u103 Z2006 103),Z5588,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u113 Z2933 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3351,(R (R Z7438 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z585,(R Z4380 u96 96),Z585,Z585⟩,⟨Z1369,(R Z5178 u112 112),Z1369,Z1369⟩,⟨Z2253,Z6014,Z2253,Z2253⟩⟩,⟨⟨Z172,Z3575,(R Z7741 u40 40),Z172⟩,⟨(R Z907 u20 20),(R (R (R Z4705 u63 63) u112 112) u127 127),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1508 29),(R (R (R Z5326 u20 20) u63 63) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2498 49),(R (R Z6303 u16 16) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z329,Z3821,Z329,Z329⟩,⟨(R u29 Z1050 29),(R (R Z4855 u96 96) u120 120),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1821,(R Z5475 u102 102),Z1821,Z1821⟩,⟨(R (R Z2652 u20 20) u60 60),Z6582,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z485,Z4134,Z485,Z485⟩,⟨Z1203,(R (R Z5020 u63 63) u127 127),Z1203,Z1203⟩,⟨(R u103 Z2028 103),(R (R (R Z5646 u63 63) u112 112) u127 127),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u126 Z2978 126),(R (R Z7077 u16 16) u80 80),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3403,(R (R Z7457 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R Z613 u80 80),(R (R Z4419 u63 63) u127 127),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1408,(R Z5217 u112 112),Z1408,Z1408⟩,⟨(R u45 Z2299 45),Z6078,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z189,Z3632,Z189,Z189⟩,⟨Z934,(R Z4747 u120 120),Z934,Z934⟩,⟨(R u93 Z1593 93),(R (R Z5358 u20 20) u112 112),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2522,(R (R Z6343 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z353,Z3856,Z353,Z353⟩,⟨Z1117,Z4911,Z1117,Z1117⟩,⟨Z1851,(R Z5517 u120 120),Z1851,Z1851⟩,⟨(R Z2731 u125 125),Z6666,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z506,Z4206,Z506,Z506⟩,⟨(R Z1248 u96 96),Z5060,(R Z1248 u96 96),(R Z1248 u96 96)⟩,⟨Z2156,(R (R (R Z5716 u63 63) u96 96) u127 127),Z2156,Z2156⟩,⟨(R u124 Z3028 124),(R (R Z7196 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨Z88,Z3458,(R (R Z7477 u16 16) u80 80),Z88⟩,⟨(R Z694 u16 16),(R Z4516 u96 96),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u124 Z1449 124),Z5251,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2322 109),Z6146,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z256,Z3677,Z256,Z256⟩,⟨Z984,(R Z4780 u120 120),Z984,Z984⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5418,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2554 113),Z6410,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z395,Z3998,Z395,Z395⟩,⟨Z1140,(R Z4945 u20 20),Z1140,Z1140⟩,⟨Z1869,(R Z5547 u120 120),Z1869,Z1869⟩,⟨(R u103 Z2829 103),(R Z6840 u40 40),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z539,(R (R Z4278 u20 20) u102 102),Z539,Z539⟩,⟨Z1304,Z5095,Z1304,Z1304⟩,⟨Z2185,(R (R (R Z5785 u63 63) u120 120) u127 127),Z2185,Z2185⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z7370 u40 40),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3319,(R (R Z7425 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z563,(R Z4334 u102 102),Z563,Z563⟩,⟨Z1349,(R (R Z5143 u96 96) u112 112),Z1349,Z1349⟩,⟨Z2237,Z5966,Z2237,Z2237⟩⟩,⟨⟨(R u65 Z130 65),Z3528,Z7616,(R u65 Z130 65)⟩,⟨Z776,(R (R (R Z4620 u63 63) u102 102) u127 127),Z776,Z776⟩,⟨(R u93 Z1490 93),(R Z5299 u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6254,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z294,Z3774,Z294,Z294⟩,⟨Z1032,Z4816,Z1032,Z1032⟩,⟨(R u103 Z1796 103),(R Z5450 u120 120),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2605 113),Z6518,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z466,Z4074,Z466,Z466⟩,⟨Z1181,(R Z4986 u112 112),Z1181,Z1181⟩,⟨(R u103 Z2010 103),(R (R Z5603 u96 96) u112 112),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2946,(R Z6984 u40 40),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3357,(R (R Z7442 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z590 u16 16),Z4384,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1381,(R (R (R Z5189 u63 63) u120 120) u127 127),Z1381,Z1381⟩,⟨(R Z2266 u60 60),Z6034,(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨Z176,Z3589,(R Z7770 u40 40),Z176⟩,⟨Z922,(R (R (R Z4718 u63 63) u120 120) u127 127),Z922,Z922⟩,⟨(R u93 Z1534 93),(R Z5333 u20 20),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2507 113),(R (R Z6311 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3829,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u93 Z1077 93),Z4862,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1828,(R Z5489 u112 112),Z1828,Z1828⟩,⟨(R u124 Z2663 124),(R Z6602 u40 40),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z491,(R Z4146 u96 96),Z491,Z491⟩,⟨Z1210,(R (R Z5025 u102 102) u120 120),Z1210,Z1210⟩,⟨Z2083,(R (R (R Z5662 u63 63) u96 96) u127 127),Z2083,Z2083⟩,⟨(R u124 Z2987 124),(R Z7120 u40 40),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3422,(R (R (R Z7462 u16 16) u40 40) u80 80),(R u1 Z45 1)⟩,⟨(R Z617 u80 80),Z4442,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1412,(R Z5226 u102 102),Z1412,Z1412⟩,⟨(R u45 Z2304 45),Z6094,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z193,Z3639,Z193,Z193⟩,⟨(R Z959 u20 20),Z4754,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R (R Z5372 u20 20) u63 63) u96 96) u127 127),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),Z6362,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z365,Z3868,Z365,Z365⟩,⟨Z1121,(R (R Z4920 u63 63) u127 127),Z1121,Z1121⟩,⟨Z1856,Z5525,Z1856,Z1856⟩,⟨Z2747,(R (R Z6716 u16 16) u80 80),Z2747,Z2747⟩⟩,⟨⟨Z510,(R (R Z4251 u63 63) u127 127),Z510,Z510⟩,⟨(R (R Z1252 u96 96) u120 120),Z5067,(R (R Z1252 u96 96) u120 120),(R (R Z1252 u96 96) u120 120)⟩,⟨Z2162,(R (R (R Z5737 u63 63) u96 96) u127 127),Z2162,Z2162⟩,⟨(R u124 Z3035 124),(R (R Z7200 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3464,Z7494,(R u1 Z92 1)⟩,⟨Z715,(R (R Z4538 u96 96) u120 120),Z715,Z715⟩,⟨(R u124 Z1459 124),(R (R Z5259 u96 96) u102 102),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2329,Z6170,Z2329,Z2329⟩⟩,⟨⟨Z262,Z3716,Z262,Z262⟩,⟨Z1016,(R (R Z4788 u20 20) u96 96),Z1016,Z1016⟩,⟨Z1735,(R Z5422 u102 102),Z1735,Z1735⟩,⟨(R u113 Z2558 113),Z6426,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z402,(R Z4016 u102 102),Z402,Z402⟩,⟨Z1145,Z4953,Z1145,Z1145⟩,⟨(R u45 Z1880 45),(R (R Z5555 u102 102) u120 120),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2844,(R (R Z6886 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨Z544,(R (R Z4298 u20 20) u120 120),Z544,Z544⟩,⟨Z1316,Z5103,Z1316,Z1316⟩,⟨Z2189,(R (R Z5802 u102 102) u112 112),Z2189,Z2189⟩,⟨(R u124 Z3093 124),(R (R Z7402 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3324,(R (R Z7429 u16 16) u80 80),(R u1 Z12 1)⟩,⟨Z568,(R Z4354 u120 120),Z568,Z568⟩,⟨Z1354,(R (R Z5156 u63 63) u127 127),Z1354,Z1354⟩,⟨Z2241,Z5982,Z2241,Z2241⟩⟩,⟨⟨Z148,Z3545,Z7670,Z148⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4671 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1496 93),(R Z5313 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6270,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R Z298 u102 102),Z3797,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1036,(R (R Z4825 u63 63) u127 127),Z1036,Z1036⟩,⟨Z1800,(R Z5457 u96 96),Z1800,Z1800⟩,⟨(R u113 Z2615 113),Z6542,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z475,(R Z4106 u120 120),Z475,Z475⟩,⟨Z1194,(R (R Z5001 u63 63) u127 127),Z1194,Z1194⟩,⟨(R u103 Z2016 103),(R Z5618 u102 102),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z7069 u16 16) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3375,(R (R Z7447 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z595,(R Z4388 u102 102),Z595,Z595⟩,⟨Z1391,(R (R Z5204 u20 20) u120 120),Z1391,Z1391⟩,⟨(R u124 Z2276 124),Z6050,(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨Z181,Z3613,Z181,Z181⟩,⟨Z926,Z4734,Z926,Z926⟩,⟨(R u29 Z1554 29),(R (R (R Z5339 u20 20) u63 63) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2511 113),(R (R Z6322 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z340,Z3843,Z340,Z340⟩,⟨Z1095,(R (R (R Z4875 u63 63) u102 102) u127 127),Z1095,Z1095⟩,⟨Z1838,(R (R Z5498 u63 63) u127 127),Z1838,Z1838⟩,⟨(R u124 Z2674 124),(R Z6618 u40 40),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z498,Z4164,Z498,Z498⟩,⟨Z1217,(R (R Z5041 u63 63) u127 127),Z1217,Z1217⟩,⟨(R u109 Z2116 109),(R (R (R Z5679 u63 63) u102 102) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3015,(R (R Z7188 u16 16) u80 80),Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3434,(R (R (R Z7466 u16 16) u40 40) u80 80),(R u65 Z65 65)⟩,⟨(R u45 (R u29 Z637 29) 45),(R (R Z4467 u63 63) u127 127),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1419,(R (R Z5234 u63 63) u127 127),Z1419,Z1419⟩,⟨(R u45 Z2312 45),Z6114,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3645,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z968,(R (R Z4767 u63 63) u127 127),Z968,Z968⟩,⟨Z1659,(R (R Z5383 u20 20) u102 102),Z1659,Z1659⟩,⟨(R u49 Z2530 49),Z6378,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z380,Z3974,Z380,Z380⟩,⟨Z1128,Z4930,Z1128,Z1128⟩,⟨Z1860,(R (R Z5531 u63 63) u127 127),Z1860,Z1860⟩,⟨(R u126 Z2769 126),(R (R Z6782 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z516,(R Z4258 u20 20),Z516,Z516⟩,⟨(R u29 Z1261 29),(R (R Z5083 u20 20) u112 112),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2173,(R (R (R Z5743 u96 96) u112 112) u120 120),Z2173,Z2173⟩,⟨(R u124 Z3080 124),(R (R (R Z7299 u16 16) u40 40) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3491,Z7547,(R u1 Z102 1)⟩,⟨(R Z721 u80 80),(R (R (R Z4552 u63 63) u96 96) u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1470 29),(R (R Z5264 u96 96) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2334 45),Z6186,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z266,Z3730,Z266,Z266⟩,⟨Z1020,(R (R (R Z4798 u20 20) u63 63) u127 127),Z1020,Z1020⟩,⟨Z1753,(R (R Z5430 u63 63) u127 127),Z1753,Z1753⟩,⟨(R u49 Z2577 49),Z6442,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4034 u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1154,Z4959,Z1154,Z1154⟩,⟨Z1931,(R Z5568 u120 120),Z1931,Z1931⟩,⟨(R (R Z2866 u40 40) u64 64),(R (R Z6933 u16 16) u80 80),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z548,(R (R (R Z4311 u20 20) u63 63) u127 127),Z548,Z548⟩,⟨Z1323,(R Z5111 u120 120),Z1323,Z1323⟩,⟨Z2209,(R (R (R (R Z5813 u63 63) u102 102) u120 120) u127 127),Z2209,Z2209⟩,⟨(R u128 (R u124 Z3097 124) 128),(R (R Z7408 u16 16) u80 80),(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3333,(R (R Z7434 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z575,(R (R Z4368 u63 63) u127 127),Z575,Z575⟩,⟨Z1358,(R (R Z5161 u102 102) u120 120),Z1358,Z1358⟩,⟨Z2246,(R Z5998 u40 40),Z2246,Z2246⟩⟩,⟨⟨(R Z164 u20 20),Z3564,Z7713,(R Z164 u20 20)⟩,⟨Z901,(R (R Z4690 u63 63) u127 127),Z901,Z901⟩,⟨(R u29 Z1502 29),(R (R Z5318 u20 20) u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2492 49),(R (R Z6295 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z321,Z3811,Z321,Z321⟩,⟨Z1040,(R Z4838 u96 96),Z1040,Z1040⟩,⟨Z1811,(R Z5464 u102 102),Z1811,Z1811⟩,⟨Z2628,Z6558,Z2628,Z2628⟩⟩,⟨⟨Z480,Z4122,Z480,Z480⟩,⟨Z1198,(R (R Z5008 u96 96) u120 120),Z1198,Z1198⟩,⟨(R u103 Z2024 103),(R (R Z5637 u63 63) u127 127),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R Z7073 u16 16) u80 80),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3385,(R (R (R Z7453 u16 16) u40 40) u80 80),(R u1 Z37 1)⟩,⟨Z606,(R Z4407 u120 120),Z606,Z606⟩,⟨Z1402,(R Z5211 u96 96),Z1402,Z1402⟩,⟨Z2283,Z6062,Z2283,Z2283⟩⟩,⟨⟨Z185,Z3617,Z185,Z185⟩,⟨Z930,(R Z4740 u96 96),Z930,Z930⟩,⟨(R u29 Z1565 29),(R (R Z5347 u20 20) u112 112),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2515 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3850,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1108,(R (R (R Z4900 u63 63) u120 120) u127 127),Z1108,Z1108⟩,⟨Z1847,(R Z5510 u96 96),Z1847,Z1847⟩,⟨(R u113 Z2708 113),Z6646,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z502,(R (R Z4188 u63 63) u127 127),Z502,Z502⟩,⟨Z1228,(R (R (R Z5050 u63 63) u112 112) u127 127),Z1228,Z1228⟩,⟨Z2136,(R (R (R Z5701 u63 63) u112 112) u127 127),Z2136,Z2136⟩,⟨(R (R Z3022 u60 60) u63 63),(R (R Z7192 u16 16) u80 80),(R (R Z3022 u60 60) u63 63),(R (R Z3022 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3452,(R (R Z7471 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4496 u112 112),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1442,Z5240,Z1442,Z1442⟩,⟨(R u109 Z2317 109),Z6130,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z244,Z3656,Z244,Z244⟩,⟨Z979,Z4771,Z979,Z979⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5407 u20 20) u63 63) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2550 113),Z6391,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z386,(R Z3988 u20 20),Z386,Z386⟩,⟨Z1134,(R (R Z4936 u63 63) u127 127),Z1134,Z1134⟩,⟨Z1864,(R Z5536 u96 96),Z1864,Z1864⟩,⟨Z2791,(R (R Z6786 u16 16) u80 80),Z2791,Z2791⟩⟩,⟨⟨Z524,(R (R Z4270 u20 20) u96 96),Z524,Z524⟩,⟨(R u93 Z1286 93),Z5089,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2180,(R (R (R Z5760 u63 63) u102 102) u127 127),Z2180,Z2180⟩,⟨(R u128 (R u124 Z3084 124) 128),(R (R Z7305 u16 16) u80 80),(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3498,Z7567,(R u65 Z116 65)⟩,⟨(R Z746 u16 16),(R (R Z4588 u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1475 29),(R Z5278 u102 102),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2362 109),(R Z6202 u40 40),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z272,Z3758,Z272,Z272⟩,⟨Z1024,(R Z4802 u96 96),Z1024,Z1024⟩,⟨(R Z1761 u102 102),Z5436,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2587 49),Z6466,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4048 u63 63) u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1161,(R (R Z4965 u63 63) u127 127),Z1161,Z1161⟩,⟨(R Z1947 u40 40),(R (R Z5577 u112 112) u120 120),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2916,(R (R Z6937 u16 16) u80 80),Z2916,Z2916⟩⟩,⟨⟨Z555,Z4315,Z555,Z555⟩,⟨Z1330,(R Z5122 u112 112),Z1330,Z1330⟩,⟨Z2217,(R (R (R Z5856 u63 63) u112 112) u127 127),Z2217,Z2217⟩,⟨(R u128 (R u126 Z3195 126) 128),(R (R Z7413 u16 16) u80 80),(R u128 (R u126 Z3195 126) 128),(R u128 (R u126 Z3195 126) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u126 (R Z3209 u125 125) 126),(R (R Z7421 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z560,(R Z4326 u96 96),Z560,Z560⟩,⟨Z1344,(R (R Z5137 u63 63) u127 127),Z1344,Z1344⟩,⟨Z2231,Z5954,Z2231,Z2231⟩⟩,⟨⟨(R u65 Z127 65),Z3506,(R Z7605 u40 40),(R u65 Z127 65)⟩,⟨(R Z772 u80 80),(R (R (R Z4617 u63 63) u102 102) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1486 93),(R Z5294 u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2395 45),Z6238,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z285,Z3763,Z285,Z285⟩,⟨Z1029,(R (R Z4812 u63 63) u127 127),Z1029,Z1029⟩,⟨(R Z1787 u39 39),(R Z5445 u102 102),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2602 113),Z6498,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z460,Z4066,Z460,Z460⟩,⟨Z1178,Z4981,Z1178,Z1178⟩,⟨(R u103 Z2007 103),(R Z5594 u120 120),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u113 Z2934 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3352,(R (R Z7439 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z586 u16 16),Z4381,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1370,(R Z5179 u120 120),Z1370,Z1370⟩,⟨Z2255,Z6018,Z2255,Z2255⟩⟩,⟨⟨Z173,Z3581,(R Z7742 u40 40),Z173⟩,⟨Z908,(R (R (R Z4706 u63 63) u112 112) u127 127),Z908,Z908⟩,⟨(R u93 Z1531 93),(R Z5328 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2502 49),(R (R Z6306 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3823,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1065,(R (R (R Z4858 u63 63) u96 96) u127 127),Z1065,Z1065⟩,⟨Z1822,(R (R Z5476 u102 102) u112 112),Z1822,Z1822⟩,⟨(R (R Z2653 u20 20) u60 60),Z6586,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z486,Z4136,Z486,Z486⟩,⟨Z1204,(R Z5022 u102 102),Z1204,Z1204⟩,⟨(R u103 Z2029 103),(R (R (R Z5649 u63 63) u120 120) u127 127),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u126 (R u124 Z2983 124) 126),(R (R Z7078 u16 16) u80 80),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3412,(R (R Z7458 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R Z614 u80 80),(R (R Z4420 u63 63) u127 127),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1409,(R Z5218 u120 120),Z1409,Z1409⟩,⟨(R u45 Z2300 45),Z6082,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z190,Z3633,Z190,Z190⟩,⟨Z936,(R (R Z4750 u63 63) u127 127),Z936,Z936⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5359 u20 20) u120 120),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u49 Z2523 49),Z6350,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z354,Z3857,Z354,Z354⟩,⟨Z1118,(R Z4912 u102 102),Z1118,Z1118⟩,⟨Z1852,(R (R Z5520 u63 63) u127 127),Z1852,Z1852⟩,⟨Z2734,Z6674,Z2734,Z2734⟩⟩,⟨⟨Z507,(R Z4210 u96 96),Z507,Z507⟩,⟨(R (R Z1249 u96 96) u120 120),(R Z5062 u96 96),(R (R Z1249 u96 96) u120 120),(R (R Z1249 u96 96) u120 120)⟩,⟨Z2157,(R (R Z5718 u96 96) u102 102),Z2157,Z2157⟩,⟨(R u124 Z3029 124),(R (R Z7197 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3460,(R (R Z7481 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R Z695 u16 16),(R (R Z4518 u96 96) u102 102),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1453,(R Z5253 u112 112),Z1453,Z1453⟩,⟨(R u109 Z2324 109),Z6150,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z257,Z3679,Z257,Z257⟩,⟨Z985,(R (R Z4783 u63 63) u127 127),Z985,Z985⟩,⟨Z1712,Z5419,Z1712,Z1712⟩,⟨(R u113 Z2555 113),Z6414,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z398,Z4002,Z398,Z398⟩,⟨Z1142,(R (R Z4947 u20 20) u112 112),Z1142,Z1142⟩,⟨Z1870,(R (R Z5550 u63 63) u127 127),Z1870,Z1870⟩,⟨(R u103 Z2832 103),(R Z6848 u40 40),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z541,(R Z4288 u20 20),Z541,Z541⟩,⟨Z1307,(R Z5097 u112 112),Z1307,Z1307⟩,⟨Z2186,(R Z5796 u102 102),Z2186,Z2186⟩,⟨(R u128 (R u124 Z3090 124) 128),(R (R Z7398 u16 16) u80 80),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3320,(R (R (R Z7426 u16 16) u40 40) u80 80),(R u1 Z9 1)⟩,⟨Z564,(R Z4336 u102 102),Z564,Z564⟩,⟨Z1350,(R (R (R Z5147 u63 63) u96 96) u127 127),Z1350,Z1350⟩,⟨Z2238,(R (R Z5970 u16 16) u80 80),Z2238,Z2238⟩⟩,⟨⟨Z139,Z3531,Z7636,Z139⟩,⟨(R u49 (R u1 Z840 1) 49),Z4652,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1491 93),(R (R Z5302 u63 63) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6258,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨(R Z295 u102 102),Z3793,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1033,Z4819,Z1033,Z1033⟩,⟨(R u103 Z1797 103),(R (R Z5453 u63 63) u127 127),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2612 113),Z6527,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z469,(R Z4078 u96 96),Z469,Z469⟩,⟨Z1182,(R (R Z4990 u63 63) u127 127),Z1182,Z1182⟩,⟨(R u103 Z2011 103),(R (R (R Z5607 u63 63) u96 96) u127 127),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2956,(R (R Z7038 u16 16) u80 80),Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3359,(R (R Z7444 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z591 u16 16),(R Z4385 u102 102),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1383,(R Z5193 u20 20),Z1383,Z1383⟩,⟨Z2270,Z6038,Z2270,Z2270⟩⟩,⟨⟨Z177,Z3591,Z7824,Z177⟩,⟨Z923,(R (R (R Z4719 u63 63) u120 120) u127 127),Z923,Z923⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5334 u20 20),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u113 Z2508 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z334,Z3830,Z334,Z334⟩,⟨(R u93 Z1082 93),(R Z4864 u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1832,(R Z5490 u120 120),Z1832,Z1832⟩,⟨(R u124 Z2668 124),(R Z6606 u40 40),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z492,(R Z4154 u102 102),Z492,Z492⟩,⟨Z1211,(R (R (R Z5028 u63 63) u102 102) u127 127),Z1211,Z1211⟩,⟨(R u45 Z2084 45),(R (R Z5671 u63 63) u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2988 124),Z7121,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3424,(R (R (R Z7463 u16 16) u40 40) u80 80),(R u65 Z62 65)⟩,⟨Z618,(R Z4454 u120 120),Z618,Z618⟩,⟨Z1413,Z5228,Z1413,Z1413⟩,⟨(R u45 Z2305 45),Z6102,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z194,Z3641,Z194,Z194⟩,⟨(R Z960 u20 20),Z4755,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5373 u20 20) u102 102),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2527 49),Z6366,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z3875,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1122,Z4922,Z1122,Z1122⟩,⟨Z1857,Z5526,Z1857,Z1857⟩,⟨Z2750,(R (R Z6733 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨Z511,(R (R Z4252 u63 63) u127 127),Z511,Z511⟩,⟨(R (R Z1253 u96 96) u120 120),(R Z5069 u120 120),(R (R Z1253 u96 96) u120 120),(R (R Z1253 u96 96) u120 120)⟩,⟨Z2164,(R (R Z5738 u96 96) u112 112),Z2164,Z2164⟩,⟨Z3045,(R (R Z7295 u16 16) u80 80),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3467,Z7505,(R u1 Z99 1)⟩,⟨(R Z718 u80 80),(R (R (R Z4549 u63 63) u96 96) u127 127),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1460 u96 96),(R Z5261 u96 96),(R Z1460 u96 96),(R Z1460 u96 96)⟩,⟨(R u45 Z2330 45),(R (R Z6174 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z263,Z3719,Z263,Z263⟩,⟨Z1017,(R Z4789 u20 20),Z1017,Z1017⟩,⟨Z1736,Z5424,Z1736,Z1736⟩,⟨Z2574,Z6430,Z2574,Z2574⟩⟩,⟨⟨(R Z403 u80 80),Z4024,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1146,Z4954,Z1146,Z1146⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R (R Z5558 u63 63) u102 102) u127 127),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2847,(R (R Z6902 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨Z545,(R (R Z4300 u20 20) u120 120),Z545,Z545⟩,⟨Z1318,(R Z5104 u96 96),Z1318,Z1318⟩,⟨Z2197,(R (R Z5803 u102 102) u120 120),Z2197,Z2197⟩,⟨(R u124 Z3094 124),(R (R (R Z7403 u16 16) u40 40) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3326,(R (R Z7430 u16 16) u80 80),(R u1 Z16 1)⟩,⟨Z569,(R Z4356 u120 120),Z569,Z569⟩,⟨Z1355,(R Z5158 u102 102),Z1355,Z1355⟩,⟨Z2242,Z5986,Z2242,Z2242⟩⟩,⟨⟨Z159,Z3546,Z7671,Z159⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4672 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5314 u20 20),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6278,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R Z299 u102 102),Z3799,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1037,Z4831,Z1037,Z1037⟩,⟨(R u103 Z1808 103),(R Z5458 u96 96),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2616 113),Z6546,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z476,(R (R Z4118 u63 63) u127 127),Z476,Z476⟩,⟨Z1195,(R Z5002 u96 96),Z1195,Z1195⟩,⟨(R u103 Z2021 103),(R (R Z5621 u102 102) u120 120),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R Z7070 u16 16) u80 80),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3378,(R (R Z7448 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z599,(R Z4402 u112 112),Z599,Z599⟩,⟨Z1394,(R (R (R Z5207 u20 20) u63 63) u127 127),Z1394,Z1394⟩,⟨Z2277,Z6054,Z2277,Z2277⟩⟩,⟨⟨Z182,Z3614,Z182,Z182⟩,⟨Z927,(R Z4735 u20 20),Z927,Z927⟩,⟨(R u29 Z1555 29),(R Z5342 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2512 113),(R (R Z6323 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3847,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1098,(R (R Z4888 u63 63) u127 127),Z1098,Z1098⟩,⟨(R Z1840 u40 40),(R (R Z5499 u112 112) u120 120),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R Z2677 u120 120),(R Z6622 u40 40),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z499,(R Z4174 u120 120),Z499,Z499⟩,⟨Z1221,(R Z5042 u112 112),Z1221,Z1221⟩,⟨(R u109 Z2121 109),(R (R Z5692 u63 63) u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3019,(R (R Z7189 u16 16) u80 80),Z3019,Z3019⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3437,(R (R Z7468 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4468 u63 63) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1425,(R Z5236 u96 96),Z1425,Z1425⟩,⟨(R u109 Z2313 109),Z6118,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3647,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z970,(R Z4768 u20 20),Z970,Z970⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R (R Z5389 u20 20) u63 63) u102 102) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2531 49),Z6382,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z382,Z3976,Z382,Z382⟩,⟨Z1131,Z4931,Z1131,Z1131⟩,⟨Z1861,(R Z5532 u96 96),Z1861,Z1861⟩,⟨(R u126 Z2778 126),(R (R Z6783 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z518,(R Z4262 u20 20),Z518,Z518⟩,⟨(R u29 Z1267 29),(R (R Z5084 u20 20) u120 120),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2175,(R (R (R (R Z5746 u63 63) u96 96) u112 112) u127 127),Z2175,Z2175⟩,⟨(R u124 Z3081 124),(R (R Z7300 u16 16) u80 80),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3493,Z7548,(R u1 Z103 1)⟩,⟨Z722,(R Z4556 u102 102),Z722,Z722⟩,⟨(R u29 Z1471 29),(R (R (R Z5267 u63 63) u96 96) u127 127),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2336 45),Z6190,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z267,Z3733,Z267,Z267⟩,⟨Z1021,Z4799,Z1021,Z1021⟩,⟨Z1754,(R Z5432 u96 96),Z1754,Z1754⟩,⟨(R u49 Z2578 49),Z6454,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z429,(R (R Z4045 u63 63) u127 127),Z429,Z429⟩,⟨Z1155,Z4960,Z1155,Z1155⟩,⟨Z1943,(R (R Z5571 u63 63) u127 127),Z1943,Z1943⟩,⟨Z2893,(R (R Z6934 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z550,(R (R (R Z4312 u20 20) u63 63) u127 127),Z550,Z550⟩,⟨Z1325,(R (R Z5114 u63 63) u127 127),Z1325,Z1325⟩,⟨Z2210,(R (R Z5842 u63 63) u127 127),Z2210,Z2210⟩,⟨(R u124 Z3098 124),(R (R Z7409 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3335,(R (R Z7435 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z579,Z4370,Z579,Z579⟩,⟨Z1359,(R (R (R Z5164 u63 63) u102 102) u127 127),Z1359,Z1359⟩,⟨Z2247,Z6002,Z2247,Z2247⟩⟩,⟨⟨(R Z165 u20 20),Z3566,Z7714,(R Z165 u20 20)⟩,⟨(R Z904 u20 20),(R (R Z4691 u63 63) u127 127),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1503 29),(R Z5321 u20 20),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2493 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3813,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1041,(R (R Z4848 u63 63) u127 127),Z1041,Z1041⟩,⟨Z1815,(R Z5469 u120 120),Z1815,Z1815⟩,⟨(R Z2649 u60 60),(R Z6570 u40 40),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z481,(R Z4126 u20 20),Z481,Z481⟩,⟨Z1199,(R (R (R Z5011 u63 63) u96 96) u127 127),Z1199,Z1199⟩,⟨(R u103 Z2025 103),(R Z5638 u112 112),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u126 (R u124 Z2973 124) 126),(R (R (R Z7074 u16 16) u40 40) u80 80),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3393,(R (R Z7454 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z607,(R Z4408 u120 120),Z607,Z607⟩,⟨Z1403,(R Z5213 u102 102),Z1403,Z1403⟩,⟨(R u124 Z2284 124),Z6066,(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨Z186,Z3618,Z186,Z186⟩,⟨Z931,Z4741,Z931,Z931⟩,⟨(R u29 Z1567 29),(R (R Z5348 u20 20) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2516 113),(R (R Z6339 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3852,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1111,Z4904,Z1111,Z1111⟩,⟨Z1848,(R Z5512 u102 102),Z1848,Z1848⟩,⟨(R u113 Z2713 113),Z6654,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z503,(R Z4190 u20 20),Z503,Z503⟩,⟨Z1230,(R (R (R Z5053 u63 63) u120 120) u127 127),Z1230,Z1230⟩,⟨Z2150,(R (R (R Z5704 u63 63) u120 120) u127 127),Z2150,Z2150⟩,⟨(R Z3023 u60 60),(R (R Z7193 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3454,(R (R Z7472 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z671,(R (R Z4510 u63 63) u127 127),Z671,Z671⟩,⟨(R u124 Z1443 124),Z5241,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2318 109),Z6134,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z247,Z3672,Z247,Z247⟩,⟨Z980,(R Z4773 u96 96),Z980,Z980⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5408 u20 20) u112 112) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2551 113),Z6394,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z389,Z3990,Z389,Z389⟩,⟨Z1135,(R Z4939 u20 20),Z1135,Z1135⟩,⟨Z1865,(R (R Z5537 u96 96) u112 112),Z1865,Z1865⟩,⟨Z2794,(R (R Z6787 u16 16) u80 80),Z2794,Z2794⟩⟩,⟨⟨Z525,(R (R Z4272 u20 20) u96 96),Z525,Z525⟩,⟨(R u93 Z1287 93),Z5090,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2182,(R (R Z5773 u63 63) u127 127),Z2182,Z2182⟩,⟨(R u128 (R u124 Z3085 124) 128),Z7320,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3500,Z7571,(R u65 Z117 65)⟩,⟨(R Z747 u16 16),(R Z4596 u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1476 29),(R Z5279 u102 102),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6206,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z275,Z3759,Z275,Z275⟩,⟨Z1025,Z4803,Z1025,Z1025⟩,⟨Z1762,(R Z5439 u120 120),Z1762,Z1762⟩,⟨(R u49 Z2588 49),Z6470,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4050,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1165,Z4966,Z1165,Z1165⟩,⟨(R Z1948 u40 40),(R (R (R Z5580 u63 63) u112 112) u127 127),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2921 113),(R (R (R Z6938 u16 16) u40 40) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z556,Z4316,Z556,Z556⟩,⟨Z1335,(R Z5123 u120 120),Z1335,Z1335⟩,⟨Z2220,(R (R (R Z5859 u63 63) u120 120) u127 127),Z2220,Z2220⟩,⟨(R u128 (R u126 Z3196 126) 128),(R (R Z7414 u16 16) u80 80),(R u128 (R u126 Z3196 126) 128),(R u128 (R u126 Z3196 126) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3317,(R (R Z7423 u16 16) u80 80),(R u1 Z5 1)⟩,⟨Z561,Z4330,Z561,Z561⟩,⟨Z1347,(R (R Z5139 u96 96) u102 102),Z1347,Z1347⟩,⟨Z2235,Z5958,Z2235,Z2235⟩⟩,⟨⟨(R u65 Z128 65),Z3517,Z7613,(R u65 Z128 65)⟩,⟨(R Z773 u80 80),(R (R (R Z4618 u63 63) u102 102) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1487 93),(R (R Z5297 u63 63) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6242,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z287,Z3764,Z287,Z287⟩,⟨Z1030,Z4814,Z1030,Z1030⟩,⟨(R Z1788 u39 39),Z5448,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2603 113),(R Z6502 u40 40),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z463,Z4070,Z463,Z463⟩,⟨Z1179,Z4984,Z1179,Z1179⟩,⟨(R u103 Z2008 103),(R (R Z5597 u63 63) u127 127),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u113 Z2939 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3353,(R (R Z7440 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z587 u16 16),Z4382,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1374,(R (R Z5182 u63 63) u127 127),Z1374,Z1374⟩,⟨Z2257,Z6022,Z2257,Z2257⟩⟩,⟨⟨Z174,Z3582,Z7749,Z174⟩,⟨Z920,(R (R (R Z4707 u63 63) u112 112) u127 127),Z920,Z920⟩,⟨(R u93 Z1532 93),(R (R Z5329 u20 20) u96 96),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2505 49),(R (R Z6307 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z331,Z3824,Z331,Z331⟩,⟨(R u93 Z1070 93),(R Z4859 u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1826,(R (R Z5477 u102 102) u120 120),Z1826,Z1826⟩,⟨(R (R Z2654 u20 20) u60 60),Z6590,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z488,Z4138,Z488,Z488⟩,⟨Z1205,(R Z5023 u102 102),Z1205,Z1205⟩,⟨(R u103 Z2063 103),(R Z5656 u96 96),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u126 (R u124 Z2984 124) 126),(R (R Z7080 u16 16) u80 80),(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3413,(R (R Z7459 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z615,Z4422,Z615,Z615⟩,⟨Z1410,(R (R Z5221 u63 63) u127 127),Z1410,Z1410⟩,⟨(R u45 Z2302 45),Z6086,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z191,Z3635,Z191,Z191⟩,⟨(R Z957 u20 20),Z4751,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1627 u16 16),(R (R (R Z5362 u20 20) u63 63) u127 127),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2524 49),Z6354,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z356,Z3861,Z356,Z356⟩,⟨Z1119,Z4915,Z1119,Z1119⟩,⟨Z1854,(R Z5521 u96 96),Z1854,Z1854⟩,⟨Z2737,Z6678,Z2737,Z2737⟩⟩,⟨⟨Z508,(R Z4218 u102 102),Z508,Z508⟩,⟨(R Z1250 u120 120),(R Z5064 u102 102),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2158,(R (R (R Z5720 u96 96) u102 102) u112 112),Z2158,Z2158⟩,⟨(R u124 Z3033 124),(R (R Z7198 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3462,(R (R Z7484 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z696,(R (R Z4534 u96 96) u112 112),Z696,Z696⟩,⟨(R u124 Z1454 124),(R Z5254 u120 120),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2326 109),Z6154,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z260,Z3708,Z260,Z260⟩,⟨Z986,(R Z4784 u20 20),Z986,Z986⟩,⟨Z1723,(R Z5420 u96 96),Z1723,Z1723⟩,⟨(R u113 Z2556 113),(R Z6418 u40 40),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4006 u96 96),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1143,(R (R Z4948 u20 20) u120 120),Z1143,Z1143⟩,⟨Z1871,(R Z5552 u102 102),Z1871,Z1871⟩,⟨(R (R Z2835 u120 120) u127 127),Z6850,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z542,(R (R Z4294 u20 20) u112 112),Z542,Z542⟩,⟨Z1309,(R Z5098 u120 120),Z1309,Z1309⟩,⟨Z2187,(R (R Z5797 u102 102) u112 112),Z2187,Z2187⟩,⟨(R u128 (R u124 Z3091 124) 128),(R (R Z7399 u16 16) u80 80),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3321,(R (R Z7427 u16 16) u80 80),(R u1 Z10 1)⟩,⟨Z565,Z4341,Z565,Z565⟩,⟨Z1352,Z5150,Z1352,Z1352⟩,⟨Z2239,Z5974,Z2239,Z2239⟩⟩,⟨⟨Z141,Z3533,Z7641,Z141⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4656 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1493 93),(R (R (R Z5306 u63 63) u112 112) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z6262 u40 40),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨(R Z296 u102 102),Z3794,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1034,Z4820,Z1034,Z1034⟩,⟨(R u103 Z1798 103),(R Z5454 u96 96),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2613 113),Z6534,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z471,Z4094,Z471,Z471⟩,⟨Z1183,(R Z4991 u96 96),Z1183,Z1183⟩,⟨(R u103 Z2012 103),Z5610,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2966,(R (R Z7053 u16 16) u80 80),Z2966,Z2966⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3372,(R (R (R Z7445 u16 16) u40 40) u80 80),(R u65 Z30 65)⟩,⟨Z593,(R Z4386 u102 102),Z593,Z593⟩,⟨Z1388,(R Z5196 u20 20),Z1388,Z1388⟩,⟨(R u124 Z2271 124),(R (R Z6042 u16 16) u80 80),(R u124 Z2271 124),(R u124 Z2271 124)⟩⟩,⟨⟨Z178,Z3594,Z7828,Z178⟩,⟨Z924,(R (R (R Z4720 u63 63) u120 120) u127 127),Z924,Z924⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5335 u20 20) u112 112),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u113 Z2509 113),(R (R Z6315 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3841,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u93 Z1083 93),(R (R Z4867 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1833,(R (R Z5493 u63 63) u127 127),Z1833,Z1833⟩,⟨(R u124 Z2669 124),(R Z6610 u40 40),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z496,(R Z4156 u102 102),Z496,Z496⟩,⟨Z1215,(R Z5037 u112 112),Z1215,Z1215⟩,⟨(R u109 Z2110 109),(R (R Z5675 u102 102) u112 112),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u126 Z2989 126),Z7156,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3427,(R (R (R Z7464 u16 16) u40 40) u80 80),(R u65 Z63 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z4465 u63 63) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1414,Z5229,Z1414,Z1414⟩,⟨(R u45 Z2306 45),Z6106,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3642,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z962,(R Z4757 u96 96),Z962,Z962⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5376 u20 20),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2528 49),Z6374,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z3881,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1124,Z4925,Z1124,Z1124⟩,⟨Z1858,(R Z5527 u112 112),Z1858,Z1858⟩,⟨(R Z2756 u62 62),(R (R Z6749 u16 16) u80 80),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z512,(R Z4254 u20 20),Z512,Z512⟩,⟨Z1254,(R (R Z5072 u63 63) u127 127),Z1254,Z1254⟩,⟨Z2166,(R (R Z5739 u96 96) u120 120),Z2166,Z2166⟩,⟨(R Z3051 u127 127),(R (R Z7296 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3488,Z7515,(R u1 Z100 1)⟩,⟨(R Z719 u80 80),(R (R (R Z4550 u63 63) u96 96) u127 127),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1468 29),(R Z5262 u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2331 45),Z6178,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z264,Z3726,Z264,Z264⟩,⟨Z1018,(R Z4793 u20 20),Z1018,Z1018⟩,⟨Z1737,(R Z5426 u112 112),Z1737,Z1737⟩,⟨Z2575,Z6434,Z2575,Z2575⟩⟩,⟨⟨(R Z404 u80 80),Z4028,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1147,(R Z4955 u96 96),Z1147,Z1147⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5566,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2853,(R (R Z6917 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨Z546,(R (R (R Z4309 u20 20) u63 63) u127 127),Z546,Z546⟩,⟨Z1321,(R Z5106 u102 102),Z1321,Z1321⟩,⟨Z2198,(R (R (R Z5806 u63 63) u102 102) u127 127),Z2198,Z2198⟩,⟨(R u128 (R u124 Z3095 124) 128),(R (R Z7404 u16 16) u80 80),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3327,(R (R Z7431 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z573,(R (R Z4366 u63 63) u127 127),Z573,Z573⟩,⟨Z1356,(R Z5159 u102 102),Z1356,Z1356⟩,⟨Z2243,Z5990,Z2243,Z2243⟩⟩,⟨⟨(R Z162 u20 20),Z3547,Z7690,(R Z162 u20 20)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4676 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1500,(R (R Z5316 u20 20) u96 96),Z1500,Z1500⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z6282,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z300,Z3800,Z300,Z300⟩,⟨Z1038,(R Z4834 u120 120),Z1038,Z1038⟩,⟨(R u103 Z1809 103),(R (R Z5459 u96 96) u112 112),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2617 113),Z6550,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z477,(R (R Z4119 u63 63) u127 127),Z477,Z477⟩,⟨Z1196,(R Z5005 u96 96),Z1196,Z1196⟩,⟨(R u103 Z2022 103),(R (R (R Z5624 u63 63) u102 102) u127 127),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2970 u60 60),(R (R Z7071 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨Z35,Z3382,(R (R Z7450 u16 16) u80 80),Z35⟩,⟨Z600,(R Z4405 u120 120),Z600,Z600⟩,⟨Z1395,Z5208,Z1395,Z1395⟩,⟨(R u124 Z2278 124),Z6055,(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨Z183,Z3615,Z183,Z183⟩,⟨Z928,Z4737,Z928,Z928⟩,⟨(R u29 Z1556 29),(R Z5345 u20 20),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2513 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3848,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1102,(R (R Z4893 u63 63) u127 127),Z1102,Z1102⟩,⟨Z1845,(R (R (R Z5502 u63 63) u112 112) u127 127),Z1845,Z1845⟩,⟨Z2681,Z6630,Z2681,Z2681⟩⟩,⟨⟨Z500,(R (R Z4186 u63 63) u127 127),Z500,Z500⟩,⟨(R Z1222 u20 20),(R Z5043 u120 120),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u109 Z2122 109),(R Z5693 u112 112),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3020 u60 60) u63 63),(R (R Z7190 u16 16) u80 80),(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3439,(R (R Z7469 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z4469 u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1437 u20 20) u60 60),Z5237,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2314 109),Z6122,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3649,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z971,Z4769,Z971,Z971⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5402 u20 20) u63 63) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2532 49),Z6386,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z383,Z3978,Z383,Z383⟩,⟨Z1132,(R Z4932 u112 112),Z1132,Z1132⟩,⟨Z1862,(R (R Z5533 u96 96) u102 102),Z1862,Z1862⟩,⟨(R (R Z2783 u102 102) u120 120),(R (R Z6784 u16 16) u80 80),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z519,(R Z4265 u20 20),Z519,Z519⟩,⟨(R u29 Z1273 29),(R (R (R Z5087 u20 20) u63 63) u127 127),(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨Z2176,(R (R (R (R Z5749 u63 63) u96 96) u120 120) u127 127),Z2176,Z2176⟩,⟨(R u124 Z3082 124),(R (R Z7301 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3495,Z7549,(R u1 Z104 1)⟩,⟨Z724,(R Z4576 u120 120),Z724,Z724⟩,⟨(R u29 Z1472 29),(R Z5273 u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2338 45),Z6194,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z268,Z3735,Z268,Z268⟩,⟨Z1022,Z4800,Z1022,Z1022⟩,⟨(R Z1759 u102 102),Z5433,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2579 49),Z6458,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4046 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1158,(R Z4961 u112 112),Z1158,Z1158⟩,⟨(R Z1945 u40 40),(R Z5573 u120 120),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u49 Z2895 49),(R (R Z6935 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z551,Z4313,Z551,Z551⟩,⟨Z1327,Z5117,Z1327,Z1327⟩,⟨Z2211,(R (R (R Z5846 u63 63) u112 112) u127 127),Z2211,Z2211⟩,⟨(R u124 Z3102 124),(R (R Z7411 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3337,(R (R (R Z7436 u16 16) u40 40) u80 80),(R u65 Z22 65)⟩,⟨Z580,Z4374,Z580,Z580⟩,⟨Z1360,(R Z5173 u112 112),Z1360,Z1360⟩,⟨Z2249,Z6006,Z2249,Z2249⟩⟩,⟨⟨(R Z166 u20 20),Z3572,Z7730,(R Z166 u20 20)⟩,⟨(R Z905 u20 20),(R (R Z4692 u63 63) u127 127),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1505 29),(R (R Z5322 u20 20) u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2496 49),(R (R Z6301 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z326 u39 39),Z3816,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1042,(R Z4849 u96 96),Z1042,Z1042⟩,⟨Z1818,(R (R Z5472 u63 63) u127 127),Z1818,Z1818⟩,⟨(R (R Z2650 u20 20) u60 60),Z6574,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z482,Z4130,Z482,Z482⟩,⟨Z1200,Z5014,Z1200,Z1200⟩,⟨(R u103 Z2026 103),(R Z5639 u120 120),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u124 Z2975 124),(R (R Z7075 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3395,(R (R Z7455 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z611,(R (R Z4417 u63 63) u127 127),Z611,Z611⟩,⟨Z1406,Z5215,Z1406,Z1406⟩,⟨(R u124 Z2288 124),(R Z6070 u40 40),(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨Z187,Z3619,Z187,Z187⟩,⟨Z932,Z4744,Z932,Z932⟩,⟨(R u93 Z1590 93),(R (R (R Z5351 u20 20) u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2517 113),(R (R Z6341 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3854,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1114,Z4906,Z1114,Z1114⟩,⟨Z1849,Z5514,Z1849,Z1849⟩,⟨(R u113 Z2714 113),Z6658,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z504,Z4198,Z504,Z504⟩,⟨Z1233,Z5058,Z1233,Z1233⟩,⟨Z2151,(R Z5710 u96 96),Z2151,Z2151⟩,⟨(R (R Z3024 u60 60) u63 63),(R (R (R Z7194 u16 16) u40 40) u80 80),(R (R Z3024 u60 60) u63 63),(R (R Z3024 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3455,(R (R Z7475 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R Z692 u16 16),(R (R Z4512 u63 63) u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1447,(R Z5243 u120 120),Z1447,Z1447⟩,⟨(R u109 Z2319 109),(R Z6138 u40 40),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z249,Z3674,Z249,Z249⟩,⟨Z981,Z4774,Z981,Z981⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R (R Z5411 u20 20) u63 63) u112 112) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2552 113),Z6402,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z391,Z3991,Z391,Z391⟩,⟨Z1137,(R Z4942 u20 20),Z1137,Z1137⟩,⟨Z1866,(R (R Z5538 u96 96) u120 120),Z1866,Z1866⟩,⟨(R Z2810 u39 39),(R (R Z6791 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z531,(R Z4275 u20 20),Z531,Z531⟩,⟨(R u93 Z1292 93),(R Z5091 u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2183,(R (R Z5778 u63 63) u127 127),Z2183,Z2183⟩,⟨(R u124 Z3086 124),Z7332,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3501,Z7576,(R u65 Z118 65)⟩,⟨(R Z748 u16 16),(R (R Z4602 u102 102) u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1483 29),(R (R Z5280 u102 102) u112 112),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2382,Z6210,Z2382,Z2382⟩⟩,⟨⟨Z276,Z3760,Z276,Z276⟩,⟨Z1026,(R Z4804 u102 102),Z1026,Z1026⟩,⟨(R Z1763 u102 102),(R (R Z5442 u63 63) u127 127),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2589 49),Z6474,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4052,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1166,(R Z4968 u96 96),Z1166,Z1166⟩,⟨(R Z1950 u40 40),(R (R (R Z5583 u63 63) u120 120) u127 127),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2927 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z557,Z4317,Z557,Z557⟩,⟨Z1341,(R (R Z5126 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2223,(R (R (R (R Z5865 u63 63) u112 112) u120 120) u127 127),Z2223,Z2223⟩,⟨(R u128 (R u126 Z3197 126) 128),(R (R (R Z7415 u16 16) u40 40) u80 80),(R u128 (R u126 Z3197 126) 128),(R u128 (R u126 Z3197 126) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3318,(R (R Z7424 u16 16) u80 80),(R u1 Z7 1)⟩,⟨Z562,Z4332,Z562,Z562⟩,⟨Z1348,(R Z5141 u96 96),Z1348,Z1348⟩,⟨Z2236,Z5962,Z2236,Z2236⟩⟩,⟨⟨(R u65 Z129 65),Z3527,Z7615,(R u65 Z129 65)⟩,⟨(R Z774 u80 80),(R (R (R Z4619 u63 63) u102 102) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1489 93),(R Z5298 u112 112),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2421 109),Z6246,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z290,Z3765,Z290,Z290⟩,⟨Z1031,(R Z4815 u96 96),Z1031,Z1031⟩,⟨Z1789,(R Z5449 u112 112),Z1789,Z1789⟩,⟨(R u113 Z2604 113),Z6506,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z465,Z4073,Z465,Z465⟩,⟨Z1180,Z4985,Z1180,Z1180⟩,⟨(R u103 Z2009 103),(R (R Z5599 u96 96) u102 102),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2942 u125 125),(R Z6951 u40 40),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3355,(R (R Z7441 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z588 u16 16),Z4383,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1380,(R (R (R Z5186 u63 63) u112 112) u127 127),Z1380,Z1380⟩,⟨Z2260,Z6030,Z2260,Z2260⟩⟩,⟨⟨Z175,Z3585,Z7751,Z175⟩,⟨Z921,(R (R (R Z4708 u63 63) u112 112) u127 127),Z921,Z921⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5330 u20 20),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u113 Z2506 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z332,Z3825,Z332,Z332⟩,⟨(R u93 Z1076 93),Z4861,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1827,(R (R (R Z5480 u63 63) u102 102) u127 127),Z1827,Z1827⟩,⟨(R u124 Z2662 124),Z6594,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z489,Z4142,Z489,Z489⟩,⟨Z1209,(R (R Z5024 u102 102) u112 112),Z1209,Z1209⟩,⟨(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R Z5658 u96 96) u112 112),(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R (R Z2082 u102 102) u112 112) u120 120)⟩,⟨(R u126 (R u124 Z2985 124) 126),Z7088,(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3417,(R (R (R Z7461 u16 16) u40 40) u80 80),(R u1 Z44 1)⟩,⟨(R Z616 u80 80),(R Z4426 u96 96),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1411,(R Z5224 u96 96),Z1411,Z1411⟩,⟨(R u45 Z2303 45),Z6090,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z192,Z3637,Z192,Z192⟩,⟨(R Z958 u20 20),Z4753,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1628 u64 64),(R (R (R Z5368 u20 20) u96 96) u112 112),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2525 49),Z6358,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z359,Z3866,Z359,Z359⟩,⟨Z1120,(R Z4916 u112 112),Z1120,Z1120⟩,⟨Z1855,Z5522,Z1855,Z1855⟩,⟨Z2744,Z6690,Z2744,Z2744⟩⟩,⟨⟨Z509,(R (R Z4250 u63 63) u127 127),Z509,Z509⟩,⟨(R (R Z1251 u96 96) u120 120),Z5066,(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,⟨Z2159,(R (R (R (R Z5724 u63 63) u96 96) u102 102) u127 127),Z2159,Z2159⟩,⟨(R u124 Z3034 124),(R (R Z7199 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3463,(R (R Z7486 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z714,(R (R Z4536 u96 96) u112 112),Z714,Z714⟩,⟨(R u124 Z1455 124),(R (R Z5257 u63 63) u127 127),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6158,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z261,Z3710,Z261,Z261⟩,⟨Z988,(R Z4785 u20 20),Z988,Z988⟩,⟨Z1730,Z5421,Z1730,Z1730⟩,⟨(R u113 Z2557 113),Z6422,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4008 u96 96),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1144,(R (R (R Z4951 u20 20) u63 63) u127 127),Z1144,Z1144⟩,⟨(R u45 Z1879 45),(R Z5553 u102 102),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2841,(R Z6857 u40 40),Z2841,Z2841⟩⟩,⟨⟨Z543,(R (R Z4296 u20 20) u112 112),Z543,Z543⟩,⟨Z1310,(R (R Z5101 u63 63) u127 127),Z1310,Z1310⟩,⟨Z2188,(R (R (R Z5801 u63 63) u102 102) u127 127),Z2188,Z2188⟩,⟨(R u124 Z3092 124),(R (R Z7400 u16 16) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3323,(R (R Z7428 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z567,(R Z4350 u112 112),Z567,Z567⟩,⟨Z1353,(R Z5153 u120 120),Z1353,Z1353⟩,⟨Z2240,Z5978,Z2240,Z2240⟩⟩,⟨⟨Z146,Z3534,Z7645,Z146⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4670 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1494 93),(R (R (R Z5309 u63 63) u120 120) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6266,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R Z297 u102 102),Z3795,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1035,(R Z4822 u120 120),Z1035,Z1035⟩,⟨Z1799,(R (R Z5455 u96 96) u102 102),Z1799,Z1799⟩,⟨(R u113 Z2614 113),(R Z6538 u40 40),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z472,(R Z4104 u112 112),Z472,Z472⟩,⟨Z1193,(R Z4997 u112 112),Z1193,Z1193⟩,⟨(R u103 Z2013 103),(R Z5613 u120 120),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R (R Z2967 u60 60) u62 62),(R (R Z7068 u16 16) u80 80),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3373,(R (R Z7446 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z594,(R Z4387 u102 102),Z594,Z594⟩,⟨Z1389,(R Z5198 u20 20),Z1389,Z1389⟩,⟨Z2272,Z6046,Z2272,Z2272⟩⟩,⟨⟨Z179,Z3596,Z179,Z179⟩,⟨Z925,Z4733,Z925,Z925⟩,⟨Z1553,(R (R Z5336 u20 20) u120 120),Z1553,Z1553⟩,⟨(R u113 Z2510 113),(R (R (R Z6318 u16 16) u40 40) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3842,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1091,(R Z4869 u102 102),Z1091,Z1091⟩,⟨Z1834,(R Z5495 u120 120),Z1834,Z1834⟩,⟨Z2670,(R Z6614 u40 40),Z2670,Z2670⟩⟩,⟨⟨Z497,Z4162,Z497,Z497⟩,⟨Z1216,(R Z5038 u120 120),Z1216,Z1216⟩,⟨(R u109 Z2115 109),(R (R Z5676 u102 102) u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u126 Z2991 126),(R (R Z7173 u16 16) u80 80),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3430,(R (R (R Z7465 u16 16) u40 40) u80 80),(R u65 Z64 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z4466 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1416,(R Z5231 u120 120),Z1416,Z1416⟩,⟨(R u45 Z2309 45),(R (R Z6110 u16 16) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3644,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z967,Z4761,Z967,Z967⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z5378 u20 20) u120 120),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2529 49),Z6375,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z3922,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1125,(R Z4926 u96 96),Z1125,Z1125⟩,⟨Z1859,(R Z5528 u120 120),Z1859,Z1859⟩,⟨Z2757,(R (R Z6781 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨Z513,(R Z4256 u20 20),Z513,Z513⟩,⟨(R u29 Z1255 29),(R Z5073 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2171,(R (R (R Z5742 u63 63) u96 96) u127 127),Z2171,Z2171⟩,⟨(R u128 (R u124 Z3079 124) 128),(R (R Z7298 u16 16) u80 80),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3489,Z7524,(R u1 Z101 1)⟩,⟨(R Z720 u80 80),(R (R (R Z4551 u63 63) u96 96) u127 127),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1469 29),(R (R Z5263 u96 96) u112 112),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2333 45),Z6182,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z265,Z3729,Z265,Z265⟩,⟨Z1019,(R (R Z4795 u20 20) u120 120),Z1019,Z1019⟩,⟨Z1752,(R Z5427 u120 120),Z1752,Z1752⟩,⟨(R u49 Z2576 49),Z6438,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4032 u112 112),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1148,(R Z4957 u102 102),Z1148,Z1148⟩,⟨(R u109 Z1917 109),(R Z5567 u112 112),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2864 u40 40) u64 64),(R (R Z6932 u16 16) u80 80),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z547,(R (R (R Z4310 u20 20) u63 63) u127 127),Z547,Z547⟩,⟨Z1322,Z5108,Z1322,Z1322⟩,⟨Z2199,(R (R (R (R Z5810 u63 63) u102 102) u112 112) u127 127),Z2199,Z2199⟩,⟨(R u128 (R u124 Z3096 124) 128),(R (R Z7406 u16 16) u80 80),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3328,(R (R Z7432 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z574,(R (R Z4367 u63 63) u127 127),Z574,Z574⟩,⟨Z1357,(R (R Z5160 u102 102) u112 112),Z1357,Z1357⟩,⟨Z2244,Z5994,Z2244,Z2244⟩⟩,⟨⟨Z163,Z3550,(R Z7705 u40 40),Z163⟩,⟨Z883,(R (R Z4689 u63 63) u127 127),Z883,Z883⟩,⟨(R u29 Z1501 29),(R Z5317 u20 20),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2490 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z308,Z3810,Z308,Z308⟩,⟨Z1039,(R (R Z4837 u63 63) u127 127),Z1039,Z1039⟩,⟨(R u103 Z1810 103),(R (R (R Z5463 u63 63) u96 96) u127 127),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2626,Z6554,Z2626,Z2626⟩⟩,⟨⟨Z478,(R (R Z4120 u63 63) u127 127),Z478,Z478⟩,⟨Z1197,(R (R Z5007 u96 96) u112 112),Z1197,Z1197⟩,⟨(R u103 Z2023 103),(R Z5633 u112 112),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2971 u62 62),(R (R Z7072 u16 16) u80 80),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3384,(R (R Z7451 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z605,(R Z4406 u120 120),Z605,Z605⟩,⟨Z1400,Z5209,Z1400,Z1400⟩,⟨(R u124 Z2282 124),Z6058,(R u124 Z2282 124),(R u124 Z2282 124)⟩⟩,⟨⟨Z184,Z3616,Z184,Z184⟩,⟨Z929,Z4738,Z929,Z929⟩,⟨(R u29 Z1564 29),(R Z5346 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2514 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z343,Z3849,Z343,Z343⟩,⟨Z1107,(R (R (R Z4897 u63 63) u112 112) u127 127),Z1107,Z1107⟩,⟨Z1846,(R (R (R Z5505 u63 63) u120 120) u127 127),Z1846,Z1846⟩,⟨(R u49 Z2682 49),Z6638,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z501,(R (R Z4187 u63 63) u127 127),Z501,Z501⟩,⟨(R Z1224 u20 20),(R (R Z5046 u63 63) u127 127),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2133,(R (R Z5697 u63 63) u127 127),Z2133,Z2133⟩,⟨(R (R Z3021 u60 60) u63 63),(R (R Z7191 u16 16) u80 80),(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3451,(R (R Z7470 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4470 u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1441,(R Z5238 u102 102),Z1441,Z1441⟩,⟨(R u109 Z2315 109),Z6126,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3651,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z972,Z4770,Z972,Z972⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5403 u20 20) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2549 113),Z6390,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z385,Z3980,Z385,Z385⟩,⟨Z1133,(R Z4933 u120 120),Z1133,Z1133⟩,⟨Z1863,(R Z5535 u96 96),Z1863,Z1863⟩,⟨Z2787,(R (R (R Z6785 u16 16) u40 40) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z522,(R Z4266 u20 20),Z522,Z522⟩,⟨(R u93 Z1281 93),Z5088,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2177,(R (R Z5757 u102 102) u120 120),Z2177,Z2177⟩,⟨(R u128 (R u124 Z3083 124) 128),(R (R Z7304 u16 16) u80 80),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3496,Z7550,(R u65 Z115 65)⟩,⟨(R Z745 u16 16),(R (R Z4587 u63 63) u127 127),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1474 29),(R (R Z5276 u63 63) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6198,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z270,Z3756,Z270,Z270⟩,⟨Z1023,Z4801,Z1023,Z1023⟩,⟨(R Z1760 u102 102),(R Z5434 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2586 49),(R Z6462 u40 40),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4047 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1160,(R Z4962 u120 120),Z1160,Z1160⟩,⟨(R Z1946 u40 40),(R (R Z5576 u63 63) u127 127),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u49 Z2902 49),(R (R Z6936 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z554,Z4314,Z554,Z554⟩,⟨Z1329,Z5120,Z1329,Z1329⟩,⟨Z2212,(R (R (R Z5849 u63 63) u120 120) u127 127),Z2212,Z2212⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7412 u16 16) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3339,(R (R Z7437 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z581,(R Z4378 u96 96),Z581,Z581⟩,⟨Z1368,(R (R Z5177 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2251,Z6010,Z2251,Z2251⟩⟩,⟨⟨(R Z167 u20 20),Z3574,(R Z7733 u40 40),(R Z167 u20 20)⟩,⟨(R Z906 u20 20),(R (R Z4696 u112 112) u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1506 29),(R (R Z5323 u20 20) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2497 49),(R (R Z6302 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z328,Z3818,Z328,Z328⟩,⟨(R u29 Z1044 29),(R (R Z4850 u96 96) u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1820,(R Z5474 u102 102),Z1820,Z1820⟩,⟨(R Z2651 u20 20),Z6578,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z483,Z4132,Z483,Z483⟩,⟨Z1201,(R Z5017 u120 120),Z1201,Z1201⟩,⟨(R u103 Z2027 103),(R (R Z5642 u63 63) u127 127),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u124 Z2976 124),(R (R Z7076 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3399,(R (R Z7456 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z612 u80 80),(R (R Z4418 u63 63) u127 127),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1407,Z5216,Z1407,Z1407⟩,⟨(R u45 Z2297 45),Z6074,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z188,Z3620,Z188,Z188⟩,⟨Z933,Z4745,Z933,Z933⟩,⟨(R u93 Z1591 93),(R Z5353 u20 20),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2521 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z347,Z3855,Z347,Z347⟩,⟨Z1116,Z4909,Z1116,Z1116⟩,⟨Z1850,Z5515,Z1850,Z1850⟩,⟨(R u113 Z2719 113),Z6662,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z505,Z4202,Z505,Z505⟩,⟨Z1239,Z5059,Z1239,Z1239⟩,⟨Z2152,(R (R Z5713 u96 96) u120 120),Z2152,Z2152⟩,⟨(R Z3025 u63 63),(R (R Z7195 u16 16) u80 80),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨Z87,Z3456,(R (R Z7476 u16 16) u80 80),Z87⟩,⟨(R Z693 u16 16),(R Z4514 u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u124 Z1448 124),(R (R Z5246 u63 63) u127 127),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 Z2321 109),Z6142,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z255,Z3675,Z255,Z255⟩,⟨Z983,Z4777,Z983,Z983⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R (R Z5414 u20 20) u63 63) u120 120) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2553 113),Z6406,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z392,Z3992,Z392,Z392⟩,⟨Z1139,(R (R Z4943 u20 20) u102 102),Z1139,Z1139⟩,⟨Z1868,(R (R (R Z5541 u63 63) u96 96) u127 127),Z1868,Z1868⟩,⟨(R (R Z2813 u39 39) u63 63),(R Z6831 u40 40),(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨Z536,(R Z4276 u20 20),Z536,Z536⟩,⟨(R u93 Z1293 93),(R Z5093 u102 102),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2184,(R (R (R Z5782 u63 63) u112 112) u127 127),Z2184,Z2184⟩,⟨(R u124 Z3087 124),Z7341,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3503,Z7581,(R u65 Z125 65)⟩,⟨Z767,(R (R Z4604 u102 102) u112 112),Z767,Z767⟩,⟨(R u93 Z1484 93),(R (R Z5281 u102 102) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2383 45),Z6214,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z281,Z3761,Z281,Z281⟩,⟨Z1027,Z4806,Z1027,Z1027⟩,⟨Z1765,(R Z5443 u96 96),Z1765,Z1765⟩,⟨(R u49 Z2590 49),Z6478,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z455,(R Z4060 u20 20),Z455,Z455⟩,⟨Z1167,(R Z4975 u120 120),Z1167,Z1167⟩,⟨(R u103 Z2004 103),(R Z5587 u96 96),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u113 Z2928 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z558,Z4318,Z558,Z558⟩,⟨Z1342,(R Z5127 u96 96),Z1342,Z1342⟩,⟨Z2224,Z5875,Z2224,Z2224⟩,⟨(R u128 (R u126 Z3198 126) 128),(R (R Z7416 u16 16) u80 80),(R u128 (R u126 Z3198 126) 128),(R u128 (R u126 Z3198 126) 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36681 ok36681)
