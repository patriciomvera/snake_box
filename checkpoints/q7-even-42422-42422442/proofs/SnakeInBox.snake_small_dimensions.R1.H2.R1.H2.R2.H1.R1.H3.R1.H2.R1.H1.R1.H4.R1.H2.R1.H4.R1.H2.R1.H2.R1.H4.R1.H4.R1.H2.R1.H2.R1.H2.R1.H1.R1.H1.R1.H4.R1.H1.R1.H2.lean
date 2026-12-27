import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s38129 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17248919741) (lf 135253084520516) (lf 57349)) (node (lf 319523) (lf 900812295390167080) (lf 319523) (lf 319523)) (node (lf 35737953558569) (lf 100066161770526) (lf 35737953558569) (lf 35737953558569)) (node (lf 5973385289) (lf 10403086356) (lf 5973385289) (lf 5973385289))) (node (node (lf 1140924423) (lf 3473695) (lf 7969885242734605287460) (lf 1140924423)) (node (lf 97318121824393) (lf 13423370312) (lf 97318121824393) (lf 97318121824393)) (node (lf 8523341871) (lf 11275321384) (lf 8523341871) (lf 8523341871)) (node (lf 106994141370981130044981282) (lf 108860778528776) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9731956871) (lf 3260747) (lf 9731956871) (lf 9731956871)) (node (lf 61027123585063) (lf 8855247882485865283600) (lf 61027123585063) (lf 61027123585063)) (node (lf 48933166964805) (lf 8855446057362144362542) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282160193960214593576) (lf 8781388846397831544844) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 3691175955) (lf 3506559) (lf 3691175955) (lf 3691175955)) (node (lf 64324987412517) (lf 8264952078723155656732) (lf 64324987412517) (lf 64324987412517)) (node (lf 16309215443) (lf 954868682575216704) (lf 16309215443) (lf 16309215443)) (node (lf 62129856913489) (lf 6789140491931134230550) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 1335435) (lf 70927023611969) (lf 130856380121176) (lf 1335435)) (node (lf 95119098552453) (lf 963864889196724268) (lf 95119098552453) (lf 95119098552453)) (node (lf 105565532897448) (lf 116558836432926) (lf 105565532897448) (lf 105565532897448)) (node (lf 761883) (lf 12349300792) (lf 761883) (lf 761883))) (node (node (lf 900812293645844612) (lf 3457321) (lf 972878686393663544) (lf 900812293645844612)) (node (lf 8560118009301034123428) (lf 15033720928) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 106115691389105) (lf 7896071249239915102252) (lf 106115691389105) (lf 106115691389105)) (node (lf 7315726437) (lf 8560036922513145774088) (lf 7315726437) (lf 7315726437))) (node (node (lf 44531361882121) (lf 3391835) (lf 44531361882121) (lf 44531361882121)) (node (lf 131403384938639) (lf 8855391997673941401616) (lf 131403384938639) (lf 131403384938639)) (node (lf 48933703852041) (lf 8265042163909842763828) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726059) (lf 108861181181966) (lf 15906726059) (lf 15906726059))) (node (node (lf 963870385950048390) (lf 107212048416784) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 103916265447589) (lf 7822320292945868685340) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311307530389) (lf 131954818023496) (lf 119311307530389) (lf 119311307530389)) (node (lf 141303419363505) (lf 91270471270436) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 9463472261) (lf 3482023) (lf 140753998184566) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 864790095440904244) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1564843) (lf 7822203205952626606120) (lf 1564843) (lf 1564843)) (node (lf 6376054815) (lf 16510050422) (lf 6376054815) (lf 6376054815))) (node (node (lf 9887580933094851559428) (lf 3408183) (lf 8560262135479863541828) (lf 9887580933094851559428)) (node (lf 24741897609229) (lf 6641530507245635469328) (lf 24741897609229) (lf 24741897609229)) (node (lf 680003) (lf 8855446056262632734764) (lf 680003) (lf 680003)) (node (lf 15906676901) (lf 972852292208951304) (lf 15906676901) (lf 15906676901))) (node (node (lf 1204243) (lf 3228009) (lf 1204243) (lf 1204243)) (node (lf 132503030849681) (lf 7895918118056491204636) (lf 132503030849681) (lf 132503030849681)) (node (lf 1044945627757707400) (lf 1080962875072053300) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726061) (lf 1071953477867782158) (lf 15906726061) (lf 15906726061))) (node (node (lf 1261056277933637640) (lf 13087506460) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 31339772698647) (lf 1008892086894460956) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254295) (lf 1080981566769725526) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880275) (lf 108862791794726) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 2617368583) (lf 3457297) (lf 1098975077108449316) (lf 2617368583)) (node (lf 22542605918217) (lf 954868685058244672) (lf 22542605918217) (lf 22542605918217)) (node (lf 1581245) (lf 8855337967672552390696) (lf 1581245) (lf 1581245)) (node (lf 12987084341976450662480) (lf 1071964473856475204) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 11610988677) (lf 3178821) (lf 11610988677) (lf 11610988677)) (node (lf 103915728511141) (lf 7822176171160722800656) (lf 103915728511141) (lf 103915728511141)) (node (lf 8412670170696942895236) (lf 8855301942174068244526) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257863) (lf 107761535320076) (lf 15638257863) (lf 15638257863))) (node (node (lf 46732801187861) (lf 3178869) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691421747) (lf 8264916049926136627228) (lf 3691421747) (lf 3691421747)) (node (lf 14899789966) (lf 8855401025763917086774) (lf 14899789966) (lf 14899789966)) (node (lf 69826438291503) (lf 792723704303091732) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 103364630364308) (lf 1008895937332641822) (lf 103364630364308) (lf 103364630364308)) (node (lf 135802102669463) (lf 94568603549726) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068439) (lf 891797947497889800) (lf 135804653068439) (lf 135804653068439)) (node (lf 1103514964915290292) (lf 16510222454) (lf 1103514964915290292) (lf 1103514964915290292))))) (node (node (node (node (lf 155659) (lf 17181868220) (lf 127556637229126) (lf 155659)) (node (lf 1368227) (lf 1080956280485314600) (lf 1368227) (lf 1368227)) (node (lf 4362543157) (lf 7896071241543333707806) (lf 4362543157) (lf 4362543157)) (node (lf 119311441764553) (lf 738675561106538518) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 4899282953) (lf 3195173) (lf 9445624768634053771300) (lf 4899282953)) (node (lf 128104447402121) (lf 14228414548) (lf 128104447402121) (lf 128104447402121)) (node (lf 12953575583) (lf 95669054717996) (lf 12953575583) (lf 12953575583)) (node (lf 1876131) (lf 129751499767816) (lf 1876131) (lf 1876131))) (node (node (lf 96217938911371) (lf 3244369) (lf 96217938911371) (lf 96217938911371)) (node (lf 11142328850567594852366) (lf 8264961079325340647440) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 57729796874311) (lf 11677974574) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789388457) (lf 81373390077966) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5838725143) (lf 711647910458277904) (lf 5838725143) (lf 5838725143)) (node (lf 64325524299813) (lf 7379517370382741323804) (lf 64325524299813) (lf 64325524299813)) (node (lf 1744981) (lf 963875881829974080) (lf 1744981) (lf 1744981)) (node (lf 70926084186193) (lf 8560027923010472411158) (lf 70926084186193) (lf 70926084186193)))) (node (node (node (lf 7158066364012550996100) (lf 17248821441) (lf 129757942218856) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 13087637548) (lf 125906229502117) (lf 125906229502117)) (node (lf 499755) (lf 117658348077086) (lf 499755) (lf 499755)) (node (lf 1827027) (lf 13288128539) (lf 1827027) (lf 1827027))) (node (node (lf 1006739467) (lf 3457325) (lf 118759067680848) (lf 1006739467)) (node (lf 8560118009301034107016) (lf 123153758814275) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 141300197728441) (lf 864785694911365164) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852630117) (lf 7305739390291907379208) (lf 7852630117) (lf 7852630117))) (node (node (lf 1225023080250851336) (lf 3375457) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 8781505959783715651726) (lf 123154966773776) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119310502125765) (lf 8265096207105371308084) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129722712109) (lf 129751902421006) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 3825393685) (lf 756694358065217564) (lf 3825393685) (lf 3825393685)) (node (lf 134702591025301) (lf 900805695837372444) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704738771141) (lf 8855401042256591503444) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303419314353) (lf 108862657576996) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 10000375941) (lf 3211529) (lf 7305658340891777351716) (lf 10000375941)) (node (lf 100616656707719) (lf 1080962874132160564) (lf 100616656707719) (lf 100616656707719)) (node (lf 1400987) (lf 98967321215016) (lf 1400987) (lf 1400987)) (node (lf 15101321375) (lf 17180917883) (lf 15101321375) (lf 15101321375))) (node (node (lf 9731940491) (lf 3391803) (lf 1153030364848586822) (lf 9731940491)) (node (lf 59926403915789) (lf 8855139796094808195088) (lf 59926403915789) (lf 59926403915789)) (node (lf 1613893) (lf 1080958477025542188) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 8707836055084459556872) (lf 1892455) (lf 1892455))) (node (node (lf 12013707411) (lf 3195245) (lf 12013707411) (lf 12013707411)) (node (lf 132504104607917) (lf 711654511487467548) (lf 132504104607917) (lf 132504104607917)) (node (lf 1486246156182241290) (lf 7896071254737473241142) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 1974509) (lf 91269397528596) (lf 1974509) (lf 1974509))) (node (node (lf 253979) (lf 756694358199435294) (lf 253979) (lf 253979)) (node (lf 65424633258023) (lf 7379454321087469649950) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215151126) (lf 15033417824) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007157) (lf 130853024677926) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4765048839) (lf 3424537) (lf 7305739405685070168100) (lf 4765048839)) (node (lf 57727112241161) (lf 1080969474624847936) (lf 57727112241161) (lf 57727112241161)) (node (lf 12684992669) (lf 8855392010868080934952) (lf 12684992669) (lf 12684992669)) (node (lf 15101313240) (lf 1108016360619688046) (lf 15101313240) (lf 15101313240))) (node (node (lf 17043571204107) (lf 3293509) (lf 17043571204107) (lf 17043571204107)) (node (lf 130304007577741) (lf 6641602564839673528336) (lf 130304007577741) (lf 130304007577741)) (node (lf 12027736542807803314182) (lf 7896107279136445759534) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040911015) (lf 127552744914956) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516339626117) (lf 3309941) (lf 99516339626117) (lf 99516339626117)) (node (lf 92487031301390908245950482) (lf 6715398554930970476572) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62128917192777) (lf 1008906380545622070) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194347) (lf 972858889278717972) (lf 16175194347) (lf 16175194347))) (node (node (lf 10551816850382935736334) (lf 1080971123556745246) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 105015642742935) (lf 95668115193886) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571222) (lf 1071941932593037320) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826975031351) (lf 12348686392) (lf 69826975031351) (lf 69826975031351))))) (node (node (node (node (lf 1204357) (lf 115457138711704186634747998) (lf 14496235600) (lf 1204357)) (node (lf 29140078370853) (lf 783720904101576748) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115288719541) (lf 864777998329970718) (lf 106115288719541) (lf 106115288719541)) (node (lf 1008925627905638600) (lf 1098963531296833558) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 110512261111943) (lf 3326245) (lf 8781713118765142343716) (lf 110512261111943)) (node (lf 101716168319113) (lf 1080981571400237142) (lf 101716168319113) (lf 101716168319113)) (node (lf 864796144030826654) (lf 8855247897879028072492) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1892515) (lf 6125057697579801018376) (lf 1892515) (lf 1892515))) (node (node (lf 10671480967) (lf 3539285) (lf 10671480967) (lf 10671480967)) (node (lf 105015240155303) (lf 8855301925681393827856) (lf 105015240155303) (lf 105015240155303)) (node (lf 57729259986953) (lf 819754096684089396) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080992019110461608) (lf 792716007318929422) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 118208171532435) (lf 900827137522073616) (lf 118208171532435) (lf 118208171532435)) (node (lf 93091568025198314593337364) (lf 100066027552796) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 1080969472141819968) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488510992464) (lf 9076536757075279380502) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 2483101701) (lf 3195139) (lf 130857722298476) (lf 2483101701)) (node (lf 8412526037914533249156) (lf 819750800632234030) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1007679) (lf 1008893186406088734) (lf 1007679) (lf 1007679)) (node (lf 6510321749) (lf 14496784472) (lf 6510321749) (lf 6510321749))) (node (node (lf 11476770955) (lf 3457327) (lf 8560181064089500958776) (lf 11476770955)) (node (lf 11745468587) (lf 131952335110256) (lf 11745468587) (lf 11745468587)) (node (lf 9445602264933595545776) (lf 900814491930394668) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7852564517) (lf 7305793433487435923464) (lf 7852564517) (lf 7852564517))) (node (node (lf 97316511015049) (lf 3490145) (lf 97316511015049) (lf 97316511015049)) (node (lf 106114751783085) (lf 6198817663272125448220) (lf 106114751783085) (lf 106114751783085)) (node (lf 119310502125705) (lf 8265105214304626065460) (lf 119310502125705) (lf 119310502125705)) (node (lf 13429734148749317144620) (lf 140747018862606) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5973155863) (lf 819740898585133084) (lf 5973155863) (lf 5973155863)) (node (lf 6936804533563976614036) (lf 116558702215196) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098997070630109380) (lf 1008922873220038740) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1153054011731804336) (lf 129753378816036) (lf 1153054011731804336) (lf 1153054011731804336)))) (node (node (node (lf 13221666949) (lf 3195149) (lf 9002758795676143108132) (lf 13221666949)) (node (lf 127005875298439) (lf 864791194952532022) (lf 127005875298439) (lf 127005875298439)) (node (lf 4362575917) (lf 100066832859176) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 972867689868099620) (lf 1843297) (lf 1843297))) (node (node (lf 86321394720901) (lf 3350935) (lf 1044953867785797712) (lf 86321394720901)) (node (lf 11068532865973856059404) (lf 6420178585559972954128) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 97926681115941660810297348) (lf 8855247898978539700270) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274535) (lf 81373255860236) (lf 7047274535) (lf 7047274535))) (node (node (lf 7748434236364146507923) (lf 3211631) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607889) (lf 7822176177757792567324) (lf 132504104607889) (lf 132504104607889)) (node (lf 15839297676) (lf 7822320307239519846454) (lf 15839297676) (lf 15839297676)) (node (lf 15906676909) (lf 9932767252) (lf 15906676909) (lf 15906676909))) (node (node (lf 1269899) (lf 810737553727979550) (lf 1269899) (lf 1269899)) (node (lf 93696104730989123407855654) (lf 92369580261406) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610110881943) (lf 698136016694919176) (lf 122610110881943) (lf 122610110881943)) (node (lf 13724904574675183108148) (lf 13154779204) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 13355786375) (lf 3391773) (lf 8781478931584518651940) (lf 13355786375)) (node (lf 57728185999369) (lf 105564056043584) (lf 57728185999369) (lf 57728185999369)) (node (lf 4362592311) (lf 8855401018067335692328) (lf 4362592311) (lf 4362592311)) (node (lf 876645) (lf 81372987424776) (lf 876645) (lf 876645))) (node (node (lf 9961376916589078724614) (lf 3227975) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 8707709976289488486564) (lf 774698309201002512) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13490512007) (lf 8265096203806836424750) (lf 13490512007) (lf 13490512007)) (node (lf 1908841) (lf 140746884644876) (lf 1908841) (lf 1908841))) (node (node (lf 810733704834072708) (lf 3187075) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12282388627) (lf 7895990175650529263644) (lf 12282388627) (lf 12282388627)) (node (lf 1513262256791027728) (lf 7896107289032050409536) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16175194287) (lf 101165136543766) (lf 16175194287) (lf 16175194287))) (node (node (lf 105014031999119) (lf 89620801896478) (lf 105014031999119) (lf 105014031999119)) (node (lf 9076653869361651925142) (lf 7379508364282998194206) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 698136016963354636) (lf 1777753) (lf 1777753)) (node (lf 135805928259798) (lf 130854232637496) (lf 135805928259798) (lf 135805928259798))))) (node (node (node (node (lf 1204359) (lf 115457101795695841518534718) (lf 16509747280) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 878307491996762156) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 864792845495992488) (lf 900806795349000222) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 123159866671304) (lf 1441819) (lf 123159866671304) (lf 123159866671304))) (node (node (lf 110512261177481) (lf 3260711) (lf 1107982276497424422) (lf 110512261177481)) (node (lf 128105521225897) (lf 117660831432790) (lf 128105521225897) (lf 128105521225897)) (node (lf 11806492703664705601592) (lf 8264961094718503436332) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990851) (lf 8560027915313891016712) (lf 1990851) (lf 1990851))) (node (node (lf 1187857) (lf 3490135) (lf 1187857) (lf 1187857)) (node (lf 131404458762415) (lf 8265042144118633463824) (lf 131404458762415) (lf 131404458762415)) (node (lf 57730333745221) (lf 8855301945472603127860) (lf 57730333745221) (lf 57730333745221)) (node (lf 1080992018976014504) (lf 91268994875406) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 118209782210711) (lf 10939924496) (lf 118209782210711) (lf 118209782210711)) (node (lf 101716973740181) (lf 8265006121918684200988) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974708232082422267924) (lf 954873080621727816) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 141303419363565) (lf 96767090229270) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 135255903092846) (lf 4630618117)) (node (lf 88858040197222780681601030) (lf 11678277678) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1548467) (lf 7822194198753371848744) (lf 1548467) (lf 1548467)) (node (lf 6510338135) (lf 15973179502) (lf 6510338135) (lf 6510338135))) (node (node (lf 15944059559947) (lf 3391797) (lf 9445624786226239815748) (lf 15944059559947)) (node (lf 15772016811) (lf 1032259) (lf 15772016811) (lf 15772016811)) (node (lf 1153027620096901296) (lf 954857687458938924) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15638241477) (lf 891787498379329544) (lf 15638241477) (lf 15638241477))) (node (node (lf 792713258540826760) (lf 3195235) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 97318524493969) (lf 6715326497336932417564) (lf 97318524493969) (lf 97318524493969)) (node (lf 128106595131529) (lf 8855446060660679245876) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175177963) (lf 7231862345302922264590) (lf 16175177963) (lf 16175177963))) (node (node (lf 5973155849) (lf 1008892084880957468) (lf 5973155849) (lf 5973155849)) (node (lf 9002857884217955877012) (lf 117658213859356) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098997070629994644) (lf 8855446079352376918102) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 7986896947) (lf 140748495257636) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 1006706695) (lf 3244303) (lf 891809494249029668) (lf 1006706695)) (node (lf 8486322021408760414342) (lf 12215148598) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4094009373) (lf 105564391079976) (lf 4094009373) (lf 4094009373)) (node (lf 70925010280529) (lf 1044926383417786406) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 10537279629) (lf 3473729) (lf 10537279629) (lf 10537279629)) (node (lf 130304007577771) (lf 86871082516496) (lf 130304007577771) (lf 130304007577771)) (node (lf 13490495621) (lf 7379562416274619760686) (lf 13490495621) (lf 13490495621)) (node (lf 7986798631) (lf 90169349013516) (lf 7986798631) (lf 7986798631))) (node (node (lf 3557007381) (lf 3375473) (lf 3557007381) (lf 3557007381)) (node (lf 8855301943827497320592) (lf 92369446043676) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14966907023) (lf 8265096208204882935862) (lf 14966907023) (lf 14966907023)) (node (lf 62129856929839) (lf 130851816718356) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10478164998020038606868) (lf 900806791724818462) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 105015777091751) (lf 7379472335485979164702) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116164807) (lf 738675560167014408) (lf 135804116164807) (lf 135804116164807)) (node (lf 134706483601589) (lf 15570698344) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 11208417415) (lf 3522845) (lf 7969876235535350530084) (lf 11208417415)) (node (lf 101716168335525) (lf 963880277192015939) (lf 101716168335525) (lf 101716168335525)) (node (lf 4228309039) (lf 123156577386536) (lf 4228309039) (lf 4228309039)) (node (lf 942183) (lf 91268592222216) (lf 942183) (lf 942183))) (node (node (lf 96216999387275) (lf 3424585) (lf 96216999387275) (lf 96216999387275)) (node (lf 8707709976289488437388) (lf 95667175669776) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15503777927) (lf 8265105211006091182126) (lf 15503777927) (lf 15503777927)) (node (lf 13282160193960349040680) (lf 7305649320498383061004) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 7822230220957683957892) (lf 3383707) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1482805) (lf 783712105525526556) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 7896161332227578953792) (lf 5839167571) (lf 5839167571)) (node (lf 1974385) (lf 135249997512726) (lf 1974385) (lf 1974385))) (node (node (lf 999903581552459918) (lf 783718705078321192) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1515577) (lf 8855247890182446678046) (lf 1515577) (lf 1515577)) (node (lf 6510288983) (lf 85221547048972) (lf 6510288983) (lf 6510288983)) (node (lf 135805122822326) (lf 13153992772) (lf 135805122822326) (lf 135805122822326)))))) (node (node (node (node (node (lf 90117) (lf 16443613373) (lf 140750642741316) (lf 90117)) (node (lf 352291) (lf 900812289283219496) (lf 352291) (lf 352291)) (node (lf 4362543159) (lf 819742002056183838) (lf 4362543159) (lf 4362543159)) (node (lf 6510288969) (lf 972862741596012564) (lf 6510288969) (lf 6510288969))) (node (node (lf 2751602697) (lf 3490079) (lf 8560181053094384680996) (lf 2751602697)) (node (lf 128104984289447) (lf 109964250038344) (lf 128104984289447) (lf 128104984289447)) (node (lf 8523341855) (lf 7084333445201925619756) (lf 8523341855) (lf 8523341855)) (node (lf 1892581) (lf 9127460872) (lf 1892581) (lf 1892581))) (node (node (lf 96217938927759) (lf 3293515) (lf 96217938927759) (lf 96217938927759)) (node (lf 61026049777679) (lf 98965710602256) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729259987013) (lf 123156980039726) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789404873) (lf 9076536751577721241612) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5838659603) (lf 3539327) (lf 5838659603) (lf 5838659603)) (node (lf 31339638464533) (lf 98966515908636) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 8265105220901695832128) (lf 14430134419) (lf 14430134419)) (node (lf 70926084202577) (lf 7231862349700968775702) (lf 70926084202577) (lf 70926084202577)))) (node (node (node (lf 1597579) (lf 70926084087873) (lf 134154915053656) (lf 1597579)) (node (lf 125905692598437) (lf 1080958476085461027) (lf 125905692598437) (lf 125905692598437)) (node (lf 105565532881064) (lf 954849990877544478) (lf 105565532881064) (lf 105565532881064)) (node (lf 1007711) (lf 12349038648) (lf 1007711) (lf 1007711))) (node (node (lf 900812294115631238) (lf 3375405) (lf 1044936280431722552) (lf 900812294115631238)) (node (lf 8560081976655523119240) (lf 15033172035) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 141300197744825) (lf 8265006130714777223212) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852597349) (lf 828759097586679816) (lf 7852597349) (lf 7852597349))) (node (node (lf 1224988445433233416) (lf 3440987) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 7010555477762724118670) (lf 116557896908816) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 57729796874249) (lf 109963242962996) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943787) (lf 9530114062) (lf 16040943787) (lf 16040943787))) (node (node (lf 963870386419851398) (lf 734173611149213724) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 103916265447573) (lf 8265042150715703230492) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704470319301) (lf 1080973870188331080) (lf 134704470319301) (lf 134704470319301)) (node (lf 141303419347177) (lf 11812503588) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 792724804888477732) (lf 10000343173)) (node (lf 100617059377319) (lf 878307492533633076) (lf 100617059377319) (lf 100617059377319)) (node (lf 1564827) (lf 8264925063722461151272) (lf 1564827) (lf 1564827)) (node (lf 8523603999) (lf 16509788278) (lf 8523603999) (lf 8523603999))) (node (node (lf 9887652990688889487364) (lf 3424567) (lf 8781623064364780814404) (lf 9887652990688889487364)) (node (lf 59926403964965) (lf 6715317483540607893520) (lf 59926403964965) (lf 59926403964965)) (node (lf 1614019) (lf 123156845821996) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 1044909887320621064) (lf 16443547845) (lf 16443547845))) (node (node (lf 1543675923) (lf 3309929) (lf 1543675923) (lf 1543675923)) (node (lf 106114751766697) (lf 8264852999531353325596) (lf 106114751766697) (lf 106114751766697)) (node (lf 8560262138234951729288) (lf 12080627764) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175177957) (lf 82473304375316) (lf 16175177957) (lf 16175177957))) (node (node (lf 1261056277933621256) (lf 89620667678748) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 65424767508519) (lf 131951865233436) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426780905495) (lf 14362329174) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880243) (lf 11140726822) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4764852231) (lf 3490065) (lf 1107982276363206692) (lf 4764852231)) (node (lf 57727112241189) (lf 954868679756505152) (lf 57727112241189) (lf 57727112241189)) (node (lf 12685058221) (lf 109962437656616) (lf 12685058221) (lf 12685058221)) (node (lf 12987084341976316444752) (lf 1044953871208480856) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 11611119757) (lf 3195205) (lf 11611119757) (lf 11611119757)) (node (lf 97318390243469) (lf 8855193839290336739344) (lf 97318390243469) (lf 97318390243469)) (node (lf 1630279) (lf 105564793733166) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 108861046964236) (lf 15638257831) (lf 15638257831))) (node (node (lf 99516339626131) (lf 3195253) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557187603) (lf 8855211860285916020764) (lf 3557187603) (lf 3557187603)) (node (lf 15973531790) (lf 117659958689846) (lf 15973531790) (lf 15973531790)) (node (lf 13503584177088541573222) (lf 6789140490831622602772) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 103364630364300) (lf 1008893184392585246) (lf 103364630364300) (lf 103364630364300)) (node (lf 100617327796375) (lf 774706005782396958) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 85221278613512) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 17181311104) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17181802684) (lf 130855172161606) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 11275624488) (lf 1400995) (lf 1400995)) (node (lf 3825639465) (lf 8265006123018195828766) (lf 3825639465) (lf 3825639465)) (node (lf 123709622509769) (lf 882790749182656534) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 79791760605864921497911300) (lf 3227941) (lf 8560262117887677497380) (lf 79791760605864921497911300)) (node (lf 101716705222821) (lf 14227767363) (lf 101716705222821) (lf 101716705222821)) (node (lf 12819292335) (lf 783720901618548780) (lf 12819292335) (lf 12819292335)) (node (lf 1925351) (lf 130851011411976) (lf 1925351) (lf 1925351))) (node (node (lf 10671480971) (lf 3375445) (lf 10671480971) (lf 10671480971)) (node (lf 97318524510375) (lf 100065222246416) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535120453641) (lf 7084369478396991160372) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108474212521) (lf 6051198666989325418510) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 5838921751) (lf 878288798419763216) (lf 5838921751) (lf 5838921751)) (node (lf 64324987297813) (lf 7822239228152575868956) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610181) (lf 123158187999296) (lf 64327403610181) (lf 64327403610181)) (node (lf 70926084153425) (lf 8707601875600417259542) (lf 70926084153425) (lf 70926084153425)))) (node (node (node (lf 1089541) (lf 141303352131776) (lf 130857453863016) (lf 1089541)) (node (lf 6641602578041397330052) (lf 94566456066083) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1007677) (lf 963857190132301854) (lf 1007677) (lf 1007677)) (node (lf 1826971) (lf 13288824902) (lf 1826971) (lf 1826971))) (node (node (lf 2885787659) (lf 3506477) (lf 1044953872617767000) (lf 2885787659)) (node (lf 1400875) (lf 16107462768) (lf 1400875) (lf 1400875)) (node (lf 141300197728433) (lf 8265042159511796252716) (lf 141300197728433) (lf 141300197728433)) (node (lf 7315693637) (lf 828737103596027912) (lf 7315693637) (lf 7315693637))) (node (node (lf 1225023080250834952) (lf 3408225) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 8781505959783715618958) (lf 131951059927056) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128106595147973) (lf 8855392017465150701620) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129722662957) (lf 130851414065166) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 5972877333) (lf 774708756574732316) (lf 5972877333) (lf 5972877333)) (node (lf 103915996881045) (lf 7896161312436369653788) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311307415701) (lf 117661971955796) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153054011731837160) (lf 11006509092) (lf 1153054011731837160) (lf 1153054011731837160)))) (node (node (node (lf 11074117765) (lf 3227913) (lf 7969741127546529169444) (lf 11074117765)) (node (lf 100617059360903) (lf 12080930868) (lf 100617059360903) (lf 100617059360903)) (node (lf 855787295240175770) (lf 7379517376979811090472) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1827031) (lf 747687708499165220) (lf 1827031) (lf 1827031))) (node (node (lf 95118293049483) (lf 3440955) (lf 8560262136579375169606) (lf 95118293049483)) (node (lf 11068316684945203691532) (lf 85771570872336) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 11953940565910847266882) (lf 11543756844) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7449944167) (lf 8781623031379431981064) (lf 7449944167) (lf 7449944167))) (node (node (lf 14161191059) (lf 3244397) (lf 14161191059) (lf 14161191059)) (node (lf 132503030833297) (lf 6715371533333206204444) (lf 132503030833297) (lf 132503030833297)) (node (lf 15906414733) (lf 8265006136212335362102) (lf 15906414733) (lf 15906414733)) (node (lf 16175177901) (lf 11812372500) (lf 16175177901) (lf 16175177901))) (node (node (lf 1286299) (lf 774708756708950046) (lf 1286299) (lf 1286299)) (node (lf 65424633258007) (lf 7822176178857304195102) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441748167) (lf 16107159664) (lf 119311441748167) (lf 119311441748167)) (node (lf 64329148440629) (lf 135251071254566) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 9597689991) (lf 3490073) (lf 7969822192339821985828) (lf 9597689991)) (node (lf 31338833158153) (lf 12886237248) (lf 31338833158153) (lf 31338833158153)) (node (lf 1548461) (lf 116559507521576) (lf 1548461) (lf 1548461)) (node (lf 17181712606) (lf 76974940848136) (lf 17181712606) (lf 17181712606))) (node (node (lf 25839664226311) (lf 3342661) (lf 25839664226311) (lf 25839664226311)) (node (lf 103915460010125) (lf 7822194185559232315408) (lf 103915460010125) (lf 103915460010125)) (node (lf 98531217821732469624815622) (lf 8265042160611307880494) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 130851279847436) (lf 16577781959) (lf 16577781959))) (node (node (lf 117108525670533) (lf 3162487) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282405043) (lf 7084333436405832597532) (lf 12282405043) (lf 12282405043)) (node (lf 53331750363153) (lf 131953610063926) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192090799) (lf 9445705824631253565460) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10551960965571011592206) (lf 10940039198) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 135801968320663) (lf 783713205037154334) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076770979996205891734) (lf 1098963530357309448) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13798700558169410289718) (lf 118759604551736) (lf 13798700558169410289718) (lf 13798700558169410289718))))) (node (node (node (node (lf 1335429) (lf 115457138711704186634747966) (lf 15570108496) (lf 1335429)) (node (lf 29140078338053) (lf 810742501865848876) (lf 29140078338053) (lf 29140078338053)) (node (lf 101717107974313) (lf 7822320294045380313118) (lf 101717107974313) (lf 101717107974313)) (node (lf 123159866687700) (lf 1107970730551590934) (lf 123159866687700) (lf 123159866687700))) (node (node (lf 92918464454789) (lf 3162407) (lf 9076861023945032040484) (lf 92918464454789)) (node (lf 128105521160357) (lf 14362632278) (lf 128105521160357) (lf 128105521160357)) (node (lf 1581121) (lf 98967589650476) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 792723703497785352) (lf 1990891) (lf 1990891))) (node (node (lf 11745222791) (lf 3359063) (lf 11745222791) (lf 11745222791)) (node (lf 97318524477583) (lf 105562780467216) (lf 97318524477583) (lf 97318524477583)) (node (lf 48933703852101) (lf 7822284277342989189172) (lf 48933703852101) (lf 48933703852101)) (node (lf 8855486620552901755048) (lf 6789077437138304417806) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 118209782145171) (lf 954842291477438480) (lf 118209782145171) (lf 118209782145171)) (node (lf 93091568025196665124454420) (lf 819740902544556060) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762974726248130400632900) (lf 12885934144) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577380161132323242064) (lf 9445471638550141501462) (lf 13577380161132323242064) (lf 13577380161132323242064)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 135255768875116) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 864786796906020910) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 417835) (lf 131951999451166) (lf 417835) (lf 417835)) (node (lf 6510321693) (lf 15570526312) (lf 6510321693) (lf 6510321693))) (node (node (lf 11476787339) (lf 3506479) (lf 1044936275599687736) (lf 11476787339)) (node (lf 11611234443) (lf 131949851967555) (lf 11611234443) (lf 11611234443)) (node (lf 1153027620231151800) (lf 7896161321232462676012) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6778560549) (lf 882780299124572168) (lf 6778560549) (lf 6778560549))) (node (node (lf 97316510998665) (lf 3514795) (lf 97316510998665) (lf 97316510998665)) (node (lf 97318524526737) (lf 6346391615862070296604) (lf 97318524526737) (lf 97318524526737)) (node (lf 128106595147913) (lf 8855401024664405458996) (lf 128106595147913) (lf 128106595147913)) (node (lf 1639371844329750572) (lf 6125057700878335901710) (lf 1639371844329750572) (lf 1639371844329750572))) (node (node (lf 3825377289) (lf 864780749122306076) (lf 3825377289) (lf 3825377289)) (node (lf 9002857885867424759972) (lf 954848891365916700) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 972894631594852500) (lf 131955623329876) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1990771) (lf 130852890460196) (lf 1990771) (lf 1990771)))) (node (node (node (lf 13221798021) (lf 3244301) (lf 9445480653445977653284) (lf 13221798021)) (node (lf 6715398561535624495238) (lf 1008906383028650038) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4362575901) (lf 7822284270745919422504) (lf 4362575901) (lf 4362575901)) (node (lf 53332690018385) (lf 1044925283906158628) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 95117487743109) (lf 3375425) (lf 1153040260453302352) (lf 95117487743109)) (node (lf 11068532865973856010252) (lf 6641539514444890226704) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 11953940565910645915652) (lf 98967723868206) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449927751) (lf 6051198665889813790732) (lf 7449927751) (lf 7449927751))) (node (node (lf 1220629) (lf 3244399) (lf 1220629) (lf 1220629)) (node (lf 7084346957107568115856) (lf 7895963154052764991516) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1933452) (lf 8265042165009354391606) (lf 1933452) (lf 1933452)) (node (lf 15906676909) (lf 118757188632596) (lf 15906676909) (lf 15906676909))) (node (node (lf 1286173) (lf 819744752982736926) (lf 1286173) (lf 1286173)) (node (lf 93696104730989123407855638) (lf 6420241643651337650206) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415303) (lf 698139315229851656) (lf 135804250415303) (lf 135804250415303)) (node (lf 13724904574675183108148) (lf 13288996934) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 10134610055) (lf 3440925) (lf 9002839860469435924516) (lf 10134610055)) (node (lf 10920724715757726105608) (lf 105561572532288) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 4362592303) (lf 117659019165736) (lf 4362592303) (lf 4362592303)) (node (lf 827459) (lf 792716006916276232) (lf 827459) (lf 827459))) (node (node (lf 9961448974183116652550) (lf 3260743) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8707655931444491223180) (lf 7084333429808762830864) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 127008023060679) (lf 8855392014166615818286) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454243881) (lf 6125057699778824273932) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 954848892909928580) (lf 3219847) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16308953267) (lf 8264925057125391384604) (lf 16308953267) (lf 16308953267)) (node (lf 1513271052884049936) (lf 8265042170506912530496) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 16040943791) (lf 108861718052886) (lf 16040943791) (lf 16040943791))) (node (node (lf 855771350710796430) (lf 86869874860062) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9076626847213796245654) (lf 7822230222052832739358) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348821) (lf 10403020812) (lf 53332287348821) (lf 53332287348821)) (node (lf 135805928259766) (lf 135252279214136) (lf 135805928259766) (lf 135805928259766))))) (node (node (node (node (lf 1335431) (lf 2105473) (lf 17180917840) (lf 1335431)) (node (lf 88255274414891845003001860) (lf 900827139401121836) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 864792845495992488) (lf 7896161313535881281566) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 778333) (lf 1441947) (lf 778333) (lf 778333))) (node (node (lf 756683911430455428) (lf 3309863) (lf 8560118003799113007142) (lf 756683911430455428)) (node (lf 128104984289417) (lf 1080987066810892384) (lf 128104984289417) (lf 128104984289417)) (node (lf 1441222253865320508) (lf 100067101294636) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 1990819) (lf 792724803009429512) (lf 1990819) (lf 1990819))) (node (node (lf 9346855575561) (lf 3539287) (lf 9346855575561) (lf 9346855575561)) (node (lf 131403519221903) (lf 8855337954478412857360) (lf 131403519221903) (lf 131403519221903)) (node (lf 48933166948361) (lf 105565196386356) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449976939) (lf 11812323342) (lf 7449976939) (lf 7449976939))) (node (node (lf 819742003734659206) (lf 9664225296) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 134702591025331) (lf 8855301932278463594524) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974726248130400518164) (lf 117661166649416) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507192107185) (lf 972874286602321942) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 2483200005) (lf 3326211) (lf 140753461313646) (lf 2483200005)) (node (lf 88859811120685952419553314) (lf 13087653934) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1548459) (lf 8264916056523206393896) (lf 1548459) (lf 1548459)) (node (lf 8523620447) (lf 15972917358) (lf 8523620447) (lf 8523620447))) (node (node (lf 24740152582155) (lf 3424565) (lf 972885277557784644) (lf 24740152582155)) (node (lf 15771984011) (lf 1597566) (lf 15771984011) (lf 15771984011)) (node (lf 565315) (lf 8855401020266358947884) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 7969885227341442498568) (lf 15638241445) (lf 15638241445))) (node (node (lf 96766755192972) (lf 3309923) (lf 96766755192972) (lf 96766755192972)) (node (lf 132503030849705) (lf 7084261378811794538524) (lf 132503030849705) (lf 132503030849705)) (node (lf 128107668906121) (lf 123157382692916) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507057873069) (lf 7305649321597894688782) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1261038683465875464) (lf 1080953531236483100) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 9002857885867424645268) (lf 963856090620674076) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 123159664394326) (lf 1761367) (lf 1761367)) (node (lf 16577896691) (lf 11812519974) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 2617319431) (lf 3375377) (lf 972874287541846052) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 12214362166) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953559221) (lf 7822320299542938452008) (lf 12953559221) (lf 12953559221)) (node (lf 12986944728738600517712) (lf 1071947981182058534) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11611021453) (lf 3506497) (lf 11611021453) (lf 11611021453)) (node (lf 95119232770189) (lf 711647914417700880) (lf 95119232770189) (lf 95119232770189)) (node (lf 125907571875973) (lf 7822284274044454305838) (lf 125907571875973) (lf 125907571875973)) (node (lf 6912794663) (lf 91268860657676) (lf 6912794663) (lf 6912794663))) (node (node (lf 5704491029) (lf 3408241) (lf 5704491029) (lf 5704491029)) (node (lf 8855301943827497287824) (lf 7084324429206577840156) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16040648847) (lf 8855392018564662329398) (lf 16040648847) (lf 16040648847)) (node (lf 62129856897071) (lf 135249863294996) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10478164998020038606860) (lf 900806791725080606) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 105015777091735) (lf 7822194193255813709854) (lf 105015777091735) (lf 105015777091735)) (node (lf 118211661586583) (lf 747682759421771784) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443547861) (lf 15839133804) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 13355901063) (lf 3359007) (lf 8707745998485074772004) (lf 13355901063)) (node (lf 92919941079177) (lf 1080973874818842696) (lf 92919941079177) (lf 92919941079177)) (node (lf 4228309023) (lf 1008898683964227624) (lf 4228309023) (lf 4228309023)) (node (lf 843843) (lf 11812274184) (lf 843843) (lf 843843))) (node (node (lf 9731956875) (lf 3539273) (lf 9731956875) (lf 9731956875)) (node (lf 1433647) (lf 783705508455759888) (lf 1433647) (lf 1433647)) (node (lf 8486466154191170060422) (lf 8855401021365870575662) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807456308923179341512744) (lf 7969732107153134878732) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 954862087519248516) (lf 3408255) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 31339638579237) (lf 7084360458003596869660) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430150867) (lf 8265096213702441074752) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946281) (lf 140747555733526) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 8191210140077751713934) (lf 810740302842593320) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35737953558581) (lf 98966650126366) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973401673) (lf 10403037198) (lf 5973401673) (lf 5973401673)) (node (lf 1040507) (lf 118760409858116) (lf 1040507) (lf 1040507)))))) (node (node (node (node (node (lf 286727) (lf 17181868268) (lf 13288210502) (lf 286727)) (node (lf 417827) (lf 954855490918711336) (lf 417827) (lf 417827)) (node (lf 3825655849) (lf 7379562407478526738462) (lf 3825655849) (lf 3825655849)) (node (lf 12691792317210438565960) (lf 1071941933398343700) (lf 12691792317210438565960) (lf 12691792317210438565960))) (node (node (lf 4899086345) (lf 3522847) (lf 8707755005684329529380) (lf 4899086345)) (node (lf 101716168335497) (lf 1008922875703066708) (lf 101716168335497) (lf 101716168335497)) (node (lf 12953575607) (lf 7895990184446622285868) (lf 12953575607) (lf 12953575607)) (node (lf 1925349) (lf 118756383326216) (lf 1925349) (lf 1925349))) (node (node (lf 10671497359) (lf 3178833) (lf 10671497359) (lf 10671497359)) (node (lf 11142112669538808283150) (lf 810727106220032016) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 40136939708425) (lf 1008901982499110958) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789404841) (lf 9445471633052583362572) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 2080563207) (lf 98966985793588) (lf 2080563207) (lf 2080563207)) (node (lf 64325255864357) (lf 810733703289798684) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309182611) (lf 8855401031261475225664) (lf 16309182611) (lf 16309182611)) (node (lf 70926084186217) (lf 7305649325995941199894) (lf 70926084186217) (lf 70926084186217)))) (node (node (node (lf 1335443) (lf 17248952545) (lf 135254426697816) (lf 1335443)) (node (lf 99517145063557) (lf 1080958479508570156) (lf 99517145063557) (lf 99517145063557)) (node (lf 516157) (lf 8265105202209998159902) (lf 516157) (lf 516157)) (node (lf 778267) (lf 13153894427) (lf 778267) (lf 778267))) (node (node (lf 900812294115631236) (lf 3391789) (lf 1107986675215024184) (lf 900812294115631236)) (node (lf 8560118005452542083208) (lf 15033983072) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 141300197744817) (lf 8855301941074556616748) (lf 141300197744817) (lf 141300197744817)) (node (lf 7047258181) (lf 972874285662797832) (lf 7047258181) (lf 7047258181))) (node (node (lf 10035389073414974177288) (lf 3539291) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8781505959783715651750) (lf 954842294296150032) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 57730333745161) (lf 900818889976905780) (lf 57730333745161) (lf 57730333745161)) (node (lf 130857723322538) (lf 118756785979406) (lf 130857723322538) (lf 130857723322538))) (node (node (lf 7896026205551422750854) (lf 711654507528044572) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101716973625493) (lf 8855337961075482624028) (lf 101716973625493) (lf 101716973625493)) (node (lf 117112149942421) (lf 13422805064) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507057856689) (lf 101166076067876) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 6789149506826970382372) (lf 11074084997)) (node (lf 96218610196615) (lf 1008905283517022260) (lf 96218610196615) (lf 96218610196615)) (node (lf 1466539) (lf 8264952085320225423400) (lf 1466539) (lf 1466539)) (node (lf 15101321431) (lf 17180917787) (lf 15101321431) (lf 15101321431))) (node (node (lf 86321394720907) (lf 3277113) (lf 9445705851019532632132) (lf 86321394720907)) (node (lf 33538124849165) (lf 7084252365015470014480) (lf 33538124849165) (lf 33538124849165)) (node (lf 1630403) (lf 1008900882987483180) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 1152996279988125704) (lf 16443547813) (lf 16443547813))) (node (node (lf 3422724115) (lf 3342697) (lf 3422724115) (lf 3422724115)) (node (lf 132503030833321) (lf 8855148809891132719132) (lf 132503030833321) (lf 132503030833321)) (node (lf 1044953874296258696) (lf 7379562420672666271798) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16175177957) (lf 6051207677487115059220) (lf 16175177957) (lf 16175177957))) (node (node (lf 1269787) (lf 85770363232284) (lf 1269787) (lf 1269787)) (node (lf 65424767508503) (lf 1080949680932519964) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215151174) (lf 131956428636256) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16309182643) (lf 118758396592166) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 2617434119) (lf 3522833) (lf 1153018272636993572) (lf 2617434119)) (node (lf 31338833174537) (lf 1008911880586788928) (lf 31338833174537) (lf 31338833174537)) (node (lf 12685058205) (lf 7896161319033439420456) (lf 12685058205) (lf 12685058205)) (node (lf 141302345490649) (lf 1071975468972752984) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 6346382602072256233604) (lf 3227973) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577765) (lf 92368640737296) (lf 130304007577765) (lf 130304007577765)) (node (lf 12027736550504451858498) (lf 864786794422992942) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16577847527) (lf 9395896332) (lf 16577847527) (lf 16577847527))) (node (node (lf 117108525670547) (lf 3228021) (lf 117108525670547) (lf 117108525670547)) (node (lf 7717953587) (lf 94568469331996) (lf 7717953587) (lf 7717953587)) (node (lf 15973728398) (lf 8855446061760190873654) (lf 15973728398) (lf 15973728398)) (node (lf 13503521126143666995246) (lf 7231862348601457147924) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 846763051944411276) (lf 1080953531370700830) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 135801968418983) (lf 7084333437505344225310) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061571270) (lf 972862740790706184) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69826975260759) (lf 107764488110136) (lf 69826975260759) (lf 69826975260759))))) (node (node (node (node (lf 1106053) (lf 16376496316) (lf 135253218738246) (lf 1106053)) (node (lf 1466531) (lf 11274838056) (lf 1466531) (lf 1466531)) (node (lf 4362543145) (lf 8855301933377975222302) (lf 4362543145) (lf 4362543145)) (node (lf 123709622493385) (lf 972862741730230294) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 92918464454791) (lf 3260709) (lf 8781623046772594769956) (lf 92918464454791)) (node (lf 97318121808009) (lf 14228676692) (lf 97318121808009) (lf 97318121808009)) (node (lf 12819292319) (lf 7084360466799689891884) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 135249057988616) (lf 1990887) (lf 1990887))) (node (node (lf 11745222795) (lf 3391829) (lf 11745222795) (lf 11745222795)) (node (lf 97318524510351) (lf 819734305474789392) (lf 97318524510351) (lf 97318524510351)) (node (lf 57730333745223) (lf 8264961099116549947444) (lf 57730333745223) (lf 57730333745223)) (node (lf 132506789159081) (lf 82472901722126) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 47832447049751) (lf 819744752043212816) (lf 47832447049751) (lf 47832447049751)) (node (lf 93089501971846011145191444) (lf 7896026204447548293148) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48933972254741) (lf 1008911878103760960) (lf 48933972254741) (lf 48933972254741)) (node (lf 111225898279995991999184976) (lf 8781388851895389683734) (lf 111225898279995991999184976) (lf 111225898279995991999184976)))) (node (node (node (lf 872488965) (lf 3162371) (lf 135255500439656) (lf 872488965)) (node (lf 8412526040113757855906) (lf 94568939765804) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 516147) (lf 8855446048566051340318) (lf 516147) (lf 516147)) (node (lf 1728667) (lf 1269840) (lf 1728667) (lf 1728667))) (node (node (lf 5033271307) (lf 3359023) (lf 1153040263674855512) (lf 5033271307)) (node (lf 3154485291) (lf 16107044931) (lf 3154485291) (lf 3154485291)) (node (lf 141300197695665) (lf 8855337969871575646252) (lf 141300197695665) (lf 141300197695665)) (node (lf 7315693605) (lf 7969822176946659196936) (lf 7315693605) (lf 7315693605))) (node (node (lf 79724190736521) (lf 3440993) (lf 79724190736521) (lf 79724190736521)) (node (lf 8781505959233624260750) (lf 1080943083862753296) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 110514274869385) (lf 116560312827956) (lf 110514274869385) (lf 110514274869385)) (node (lf 1639371844329750628) (lf 134149948997646) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 3825393673) (lf 783715955829489692) (lf 3825393673) (lf 3825393673)) (node (lf 134702859460757) (lf 8265096193911231774748) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704738771093) (lf 963886876946251860) (lf 134704738771093) (lf 134704738771093)) (node (lf 1085498367919587504) (lf 118758262374436) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 13221601413) (lf 3293449) (lf 8560036937906308562980) (lf 13221601413)) (node (lf 127005875364007) (lf 12080144436) (lf 127005875364007) (lf 127005875364007)) (node (lf 1548349) (lf 7896026211044618059816) (lf 1548349) (lf 1548349)) (node (lf 14967038111) (lf 828752501791981604) (lf 14967038111) (lf 14967038111))) (node (node (lf 10537246859) (lf 3473723) (lf 8707836089169320017990) (lf 10537246859)) (node (lf 11068532865973856059428) (lf 702640715162943504) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 11953868501719538221060) (lf 7896017207143898185774) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7986815079) (lf 9445705818034183798792) (lf 7986815079) (lf 7986815079))) (node (node (lf 12013723795) (lf 3309933) (lf 12013723795) (lf 12013723795)) (node (lf 106114751733905) (lf 7084306414808068325404) (lf 106114751733905) (lf 106114751733905)) (node (lf 1933508) (lf 105565330604086) (lf 1933508) (lf 1933508)) (node (lf 16175177901) (lf 101165002326036) (lf 16175177901) (lf 16175177901))) (node (node (lf 1302683) (lf 878296495940796446) (lf 1302683) (lf 1302683)) (node (lf 65424633159703) (lf 8264898036627138740254) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748119) (lf 1269883) (lf 119311441748119) (lf 119311441748119)) (node (lf 1675403390463279188) (lf 140748629475366) (lf 1675403390463279188) (lf 1675403390463279188)))) (node (node (node (lf 10134560903) (lf 3522841) (lf 8560118002699601379364) (lf 10134560903)) (node (lf 57728185999397) (lf 12885450816) (lf 57728185999397) (lf 57728185999397)) (node (lf 1548445) (lf 954855488435683368) (lf 1548445) (lf 1548445)) (node (lf 17181712600) (lf 5534662808028219293704) (lf 17181712600) (lf 17181712600))) (node (node (lf 25840603766799) (lf 3162439) (lf 25840603766799) (lf 25840603766799)) (node (lf 130303739076749) (lf 8855211853688846254096) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430052551) (lf 109962840309806) (lf 14430052551) (lf 14430052551)) (node (lf 16577781927) (lf 134149814779916) (lf 16577781927) (lf 16577781927))) (node (node (lf 117110136348821) (lf 3252619) (lf 117110136348821) (lf 117110136348821)) (node (lf 12148170899) (lf 7379481341585722294300) (lf 12148170899) (lf 12148170899)) (node (lf 62127843385361) (lf 12214845494) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194343) (lf 90170020102166) (lf 16175194343) (lf 16175194343))) (node (node (lf 10551960982613777399830) (lf 10603749406) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 7010591510958326464662) (lf 6715425577628246376478) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061472918) (lf 1107970729612066824) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135805995245751) (lf 127555697705016) (lf 135805995245751) (lf 135805995245751))))) (node (node (node (node (lf 1597573) (lf 115457138711704186634616894) (lf 15838576720) (lf 1597573)) (node (lf 55528894341157) (lf 819749701120606252) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115288719529) (lf 7896107270340352737310) (lf 106115288719529) (lf 106115288719529)) (node (lf 119311374647496) (lf 11007123492) (lf 119311374647496) (lf 119311374647496))) (node (node (lf 110510650499205) (lf 3211559) (lf 828759099599945766) (lf 110510650499205)) (node (lf 128104447385737) (lf 14362001475) (lf 128104447385737) (lf 128104447385737)) (node (lf 1441187619047702584) (lf 810742499382820908) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925315) (lf 6789140484234552836104) (lf 1925315) (lf 1925315))) (node (node (lf 11745353871) (lf 3408215) (lf 11745353871) (lf 11745353871)) (node (lf 131403519221927) (lf 864770301748576272) (lf 131403519221927) (lf 131403519221927)) (node (lf 57729796874309) (lf 7896071253637961613364) (lf 57729796874309) (lf 57729796874309)) (node (lf 1049465172316979368) (lf 8559964868217642598414) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 100615985488007) (lf 1008895936393117712) (lf 100615985488007) (lf 100615985488007)) (node (lf 93091568025198314593222676) (lf 7822284264148849655836) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762089264516544363790356) (lf 8855392028460266979400) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577380161132188991568) (lf 792724803948953622) (lf 13577380161132188991568) (lf 13577380161132188991568)))) (node (node (node (lf 1409392645) (lf 3227907) (lf 140753327095916) (lf 1409392645)) (node (lf 1368103) (lf 1008901984982138926) (lf 1368103) (lf 1368103)) (node (lf 94905178124558540946620442) (lf 1080950780444147742) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6241820701) (lf 15838961772) (lf 6241820701) (lf 6241820701))) (node (node (lf 765696608578928779) (lf 3195187) (lf 891820483728162884) (lf 765696608578928779)) (node (lf 15772000427) (lf 131954482593904) (lf 15772000427) (lf 15772000427)) (node (lf 1153027620231151792) (lf 8855392013067104190508) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15906709733) (lf 7969876220142187741192) (lf 15906709733) (lf 15906709733))) (node (node (lf 792713258540826760) (lf 3539297) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 132503030849709) (lf 6420178592157042720796) (lf 132503030849709) (lf 132503030849709)) (node (lf 128107668906181) (lf 117659824472116) (lf 128107668906181) (lf 128107668906181)) (node (lf 1639370194860933164) (lf 792723703900438542) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 5972860937) (lf 900827138327379996) (lf 5972860937) (lf 5972860937)) (node (lf 9002857885867424759956) (lf 8265105201110486532124) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098997070630109332) (lf 1080980467258097748) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 7986913395) (lf 134151425392676) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 7231862348606289805445) (lf 3293453) (lf 828759099465728036) (lf 7231862348606289805445)) (node (lf 8486322024707362447522) (lf 1008906378532118582) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4094074925) (lf 8265006128515753967656) (lf 4094074925) (lf 4094074925)) (node (lf 70925010313305) (lf 1071946881670430756) (lf 70925010313305) (lf 70925010313305))) (node (node (lf 9731940485) (lf 3408193) (lf 9731940485) (lf 9731940485)) (node (lf 97318390292645) (lf 7084261372214724771856) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295834821) (lf 8264961095818015064110) (lf 14295834821) (lf 14295834821)) (node (lf 7449927719) (lf 7231790286609372577804) (lf 7449927719) (lf 7449927719))) (node (node (lf 1946329107) (lf 3285391) (lf 1946329107) (lf 1946329107)) (node (lf 8855301943827497320616) (lf 8264898035527627112476) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 15839297676) (lf 109963377180726) (lf 15839297676) (lf 15839297676)) (node (lf 1941677) (lf 127553281785876) (lf 1941677) (lf 1941677))) (node (node (lf 10478020865789331144716) (lf 864780749256523806) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 101717107957927) (lf 6641602572536254922782) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441649815) (lf 698140414741495816) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443662549) (lf 1441872) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 11208351879) (lf 3473693) (lf 9076626836764408348708) (lf 11208351879)) (node (lf 10920940896786378424328) (lf 107215269642304) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 4362592287) (lf 963862687690440744) (lf 4362592287) (lf 4362592287)) (node (lf 827427) (lf 6789077433839769534472) (lf 827427) (lf 827427))) (node (node (lf 9961448981879765196806) (lf 3293511) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 8707709976289488486540) (lf 7822203192758487072784) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15503909063) (lf 116559910174766) (lf 15503909063) (lf 15503909063)) (node (lf 62129453998121) (lf 6789140486433576091660) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 954862087519248530) (lf 3416479) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16308920467) (lf 8855220867485170778140) (lf 16308920467) (lf 16308920467)) (node (lf 12396716473473078722576) (lf 109964048269376) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16040911023) (lf 10066984982) (lf 16040911023) (lf 16040911023))) (node (node (lf 999886538786652302) (lf 107212987940894) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 9076653869361651826838) (lf 7896017198347805163550) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401685) (lf 738675560435449868) (lf 5973401685) (lf 5973401685)) (node (lf 135805928128694) (lf 140749837434936) (lf 135805928128694) (lf 135805928128694))))) (node (node (node (node (lf 1597575) (lf 70927023743073) (lf 127557845188696) (lf 1597575)) (node (lf 88255274414894044026257412) (lf 954857689941966892) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 105565532897460) (lf 8265096195010743402526) (lf 105565532897460) (lf 105565532897460)) (node (lf 761939) (lf 1441915) (lf 761939) (lf 761939))) (node (node (lf 900799099506311300) (lf 3326247) (lf 7969876236634862157862) (lf 900799099506311300)) (node (lf 128105521160329) (lf 1080987068958376032) (lf 128105521160329) (lf 128105521160329)) (node (lf 1441222253865320504) (lf 819749698637578284) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1597603) (lf 6789149491433807593480) (lf 1597603) (lf 1597603))) (node (node (lf 44531361898509) (lf 3277145) (lf 44531361898509) (lf 44531361898509)) (node (lf 96218744414351) (lf 109960827043856) (lf 96218744414351) (lf 96218744414351)) (node (lf 57729259970569) (lf 864790092957876276) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960523) (lf 101164599672846) (lf 7449960523) (lf 7449960523))) (node (node (lf 963857191810515078) (lf 13087408144) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 99517816152213) (lf 105563585773596) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307530437) (lf 963880279876485192) (lf 119311307530437) (lf 119311307530437)) (node (lf 141303419363561) (lf 1107982275423682582) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 135256305746036) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 95668451393582) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1548443) (lf 8855211866882985787432) (lf 1548443) (lf 1548443)) (node (lf 6510338079) (lf 16375832692) (lf 6510338079) (lf 6510338079))) (node (node (lf 24740152582149) (lf 3473717) (lf 1044942872669454404) (lf 24740152582149)) (node (lf 8633859947400709554314) (lf 5829873768000938803216) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 581699) (lf 117659287601196) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 8560181037701221892104) (lf 16443613413) (lf 16443613413))) (node (node (lf 96766755192968) (lf 3178857) (lf 96766755192968) (lf 96766755192968)) (node (lf 106114751783057) (lf 7379409283991684235292) (lf 106114751783057) (lf 106114751783057)) (node (lf 1044953874296258756) (lf 1008905281033994292) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1941739) (lf 7969732108252646506510) (lf 1941739) (lf 1941739))) (node (node (lf 1261056275651919880) (lf 10940022812) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1499191) (lf 8855446047466539712540) (lf 1499191) (lf 1499191)) (node (lf 65426915254343) (lf 1008923972731666518) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662547) (lf 101166210285606) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 4764803079) (lf 3408145) (lf 1044931881579905060) (lf 4764803079)) (node (lf 1384489) (lf 13087719478) (lf 1384489) (lf 1384489)) (node (lf 12953559213) (lf 7896107275837910876200) (lf 12953559213) (lf 12953559213)) (node (lf 12987084341976450695256) (lf 1044936279022436408) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 95118293049477) (lf 3522881) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739125925) (lf 6420223621556246741008) (lf 130303739125925) (lf 130303739125925)) (node (lf 15369674949) (lf 7896071250339426730030) (lf 15369674949) (lf 15369674949)) (node (lf 16040927463) (lf 11812306956) (lf 16040927463) (lf 16040927463))) (node (node (lf 5704687637) (lf 3457393) (lf 5704687637) (lf 5704687637)) (node (lf 8855301943827363070096) (lf 7822194192156302082076) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 16040845455) (lf 116560447045686) (lf 16040845455) (lf 16040845455)) (node (lf 69826572574767) (lf 140747421515796) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 103914386137229) (lf 900827138461597726) (lf 103914386137229) (lf 103914386137229)) (node (lf 101717107859607) (lf 8264916051025648255006) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164759) (lf 828747552714588168) (lf 135804116164759) (lf 135804116164759)) (node (lf 16443547829) (lf 15973351534) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 13356032135) (lf 3408159) (lf 8781532974780047196196) (lf 13356032135)) (node (lf 128104447402149) (lf 13423108168) (lf 128104447402149) (lf 128104447402149)) (node (lf 8523341879) (lf 131952670539816) (lf 8523341879) (lf 8523341879)) (node (lf 876611) (lf 101164197019656) (lf 876611) (lf 876611))) (node (node (lf 87420906365063) (lf 3162443) (lf 87420906365063) (lf 87420906365063)) (node (lf 25841409253391) (lf 7084360451406527102992) (lf 25841409253391) (lf 25841409253391)) (node (lf 1646665) (lf 117659421818926) (lf 1646665) (lf 1646665)) (node (lf 13282128667113555558440) (lf 8560027917512914272268) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1237015) (lf 3441023) (lf 1237015) (lf 1237015)) (node (lf 31339638579221) (lf 7379508363183486566428) (lf 31339638579221) (lf 31339638579221)) (node (lf 16309199059) (lf 8855392024062220468288) (lf 16309199059) (lf 16309199059)) (node (lf 62129856946257) (lf 6125057705276382412822) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1335331) (lf 819747502097350696) (lf 1335331) (lf 1335331)) (node (lf 31339772813353) (lf 810734802801426462) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287332425) (lf 85221681266702) (lf 53332287332425) (lf 53332287332425)) (node (lf 17248985325) (lf 127556503011396) (lf 17248985325) (lf 17248985325)))))) (node (node (node (node (node (lf 548871) (lf 140753864851644) (lf 118760544075846) (lf 548871)) (node (lf 1351843) (lf 1008898686447255592) (lf 1351843) (lf 1351843)) (node (lf 35737953542185) (lf 7822284265248361283614) (lf 35737953542185) (lf 35737953542185)) (node (lf 123709622509781) (lf 10403102742) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 40134926016521) (lf 3178789) (lf 9002902910864219226148) (lf 40134926016521)) (node (lf 128105521160359) (lf 1080980466318344259) (lf 128105521160359) (lf 128105521160359)) (node (lf 12953575599) (lf 8264925065921484406828) (lf 12953575599) (lf 12953575599)) (node (lf 1876163) (lf 127552476479496) (lf 1876163) (lf 1876163))) (node (node (lf 11745239183) (lf 3211601) (lf 11745239183) (lf 11745239183)) (node (lf 11142328850567594852390) (lf 7084369458605781860368) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 48933703852103) (lf 131953073193006) (lf 48933703852103) (lf 48933703852103)) (node (lf 128108608430249) (lf 1153018271026380812) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 3691241495) (lf 734173610343907344) (lf 3691241495) (lf 3691241495)) (node (lf 64325255864341) (lf 7084369465202851627036) (lf 64325255864341) (lf 64325255864341)) (node (lf 8929188018558074372242) (lf 117660629778496) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129722695761) (lf 7969732112650693017622) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 1597587) (lf 17248952513) (lf 140751984918616) (lf 1597587)) (node (lf 99517413499013) (lf 11544059948) (lf 99517413499013) (lf 99517413499013)) (node (lf 499763) (lf 8855401012569777553438) (lf 499763) (lf 499763)) (node (lf 104576584825608356753915930) (lf 13154607172) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 1138699) (lf 3440941) (lf 972885283463430212) (lf 1138699)) (node (lf 8560118009301034123400) (lf 123156242088032) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 106115557171377) (lf 105564659515436) (lf 106115557171377) (lf 106115557171377)) (node (lf 7047258149) (lf 1044931879700856840) (lf 7047258149) (lf 7047258149))) (node (node (lf 1225023080250851340) (lf 3318163) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 8781442908838841073806) (lf 117657408552976) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 99135164195684672269221896) (lf 7896161325630509187124) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1941613) (lf 127552879132686) (lf 1941613) (lf 1941613))) (node (node (lf 1543675913) (lf 878288799225069596) (lf 1543675913) (lf 1543675913)) (node (lf 134702591025317) (lf 109961632350236) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470319253) (lf 8265105231896812109908) (lf 134704470319253) (lf 134704470319253)) (node (lf 141303419347121) (lf 107763145932836) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 13221568645) (lf 3178761) (lf 7231871364596804927524) (lf 13221568645)) (node (lf 127005338443943) (lf 1080962877555081268) (lf 127005338443943) (lf 127005338443943)) (node (lf 1466523) (lf 8855247895680004816936) (lf 1466523) (lf 1466523)) (node (lf 1843423) (lf 17181139072) (lf 1843423) (lf 1843423))) (node (node (lf 95117487743115) (lf 3359035) (lf 972886377069412422) (lf 95117487743115)) (node (lf 59927477723173) (lf 7822122127965194256400) (lf 59927477723173) (lf 59927477723173)) (node (lf 1728707) (lf 131952938975276) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 8560262102494514708488) (lf 15369543845) (lf 15369543845))) (node (node (lf 10134659219) (lf 3178861) (lf 10134659219) (lf 10134659219)) (node (lf 106114751766673) (lf 86871887822876) (lf 106114751766673) (lf 106114751766673)) (node (lf 1044953874296242312) (lf 7822284278442500816950) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132507057823917) (lf 90169885884436) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 237595) (lf 107212853723164) (lf 237595) (lf 237595)) (node (lf 30239992635415) (lf 10470015004) (lf 30239992635415) (lf 30239992635415)) (node (lf 103366625961301253300994070) (lf 1080987064327864416) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1108019665060905138) (lf 127554489745446) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 4764917767) (lf 3408153) (lf 7231952429390097743908) (lf 4764917767)) (node (lf 57728185999399) (lf 1008911876090257472) (lf 57728185999399) (lf 57728185999399)) (node (lf 1548469) (lf 8265096200508301541416) (lf 1548469) (lf 1548469)) (node (lf 140752589668568) (lf 1099009161364930670) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 1171471) (lf 3260741) (lf 1171471) (lf 1171471)) (node (lf 103915728511117) (lf 756683910691487760) (lf 103915728511117) (lf 103915728511117)) (node (lf 12027664485213765386246) (lf 7822320302841473335342) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040911047) (lf 118756651761676) (lf 16040911047) (lf 16040911047))) (node (node (lf 117110136283283) (lf 3277173) (lf 117110136283283) (lf 117110136283283)) (node (lf 7717969971) (lf 774704906270769180) (lf 7717969971) (lf 7717969971)) (node (lf 130856783495310) (lf 123157516910646) (lf 130856783495310) (lf 130856783495310)) (node (lf 13503584176538450182190) (lf 8560027921910960783380) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1302559) (lf 1080950779504255006) (lf 1302559) (lf 1302559)) (node (lf 135801968418967) (lf 8264925058224903012382) (lf 135801968418967) (lf 135801968418967)) (node (lf 8191327264458147414166) (lf 1044920334828765192) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69826975162455) (lf 108863999754296) (lf 69826975162455) (lf 69826975162455))))) (node (node (node (node (lf 1138821) (lf 70927023792239) (lf 140750776959046) (lf 1138821)) (node (lf 1351717) (lf 92369916510248) (lf 1351717) (lf 1351717)) (node (lf 11511056563710617616424) (lf 105563719991326) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1008925627905638600) (lf 1044920335768289302) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 110510650499207) (lf 3309861) (lf 9076770951952484466724) (lf 110510650499207)) (node (lf 128104984289445) (lf 1080981569252753494) (lf 128104984289445) (lf 128104984289445)) (node (lf 12819226783) (lf 8264952087519248678956) (lf 12819226783) (lf 12819226783)) (node (lf 1892547) (lf 140746616209416) (lf 1892547) (lf 1892547))) (node (node (lf 96217938911367) (lf 3424597) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403519221931) (lf 7822284257551779889168) (lf 131403519221931) (lf 131403519221931)) (node (lf 48933166964745) (lf 100067638165556) (lf 48933166964745) (lf 48933166964745)) (node (lf 1080992019110461640) (lf 6051207674188580175886) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 100615985488019) (lf 864780748316999696) (lf 100615985488019) (lf 100615985488019)) (node (lf 93091568025198314593337380) (lf 8264961085922410414108) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327403610133) (lf 131954281152576) (lf 64327403610133) (lf 64327403610133)) (node (lf 13577380161132323242088) (lf 9002749780780306956310) (lf 13577380161132323242088) (lf 13577380161132323242088)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 140753058660456) (lf 1409359877)) (node (lf 8412490009117514285188) (lf 810743601377476654) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 516139) (lf 123155906297886) (lf 516139) (lf 516139)) (node (lf 14899888282) (lf 14496235547) (lf 14899888282) (lf 14899888282))) (node (node (lf 9597722763) (lf 3408175) (lf 891813886658396216) (lf 9597722763)) (node (lf 3020251147) (lf 16107724912) (lf 3020251147) (lf 3020251147)) (node (lf 869299194305118384) (lf 109962706092076) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7852564549) (lf 8560117987306438590472) (lf 7852564549) (lf 7852564549))) (node (node (lf 97316511015053) (lf 3473761) (lf 97316511015053) (lf 97316511015053)) (node (lf 97318524526761) (lf 9664708624) (lf 97318524526761) (lf 97318524526761)) (node (lf 128107668906183) (lf 954862085505450036) (lf 128107668906183) (lf 128107668906183)) (node (lf 13429734148749317144620) (lf 135249460641806) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5972877321) (lf 819744752848519196) (lf 5972877321) (lf 5972877321)) (node (lf 134702322458773) (lf 8855392004271011168284) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470204565) (lf 123159530176596) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153054011731837104) (lf 127554355527716) (lf 1153054011731837104) (lf 1153054011731837104)))) (node (node (node (lf 11074183301) (lf 3326217) (lf 8707610890496253411364) (lf 11074183301)) (node (lf 127005338427527) (lf 13087703092) (lf 127005338427527) (lf 127005338427527)) (node (lf 4362575925) (lf 8264961092519480180776) (lf 4362575925) (lf 4362575925)) (node (lf 1826975) (lf 882795697320525860) (lf 1826975) (lf 1826975))) (node (node (lf 11610988683) (lf 3506491) (lf 9445705852119044259910) (lf 11610988683)) (node (lf 11068532857727317475340) (lf 6346391609265000529936) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 11953940559313576148996) (lf 8264952088618760306734) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047274567) (lf 78074720927756) (lf 7047274567) (lf 7047274567))) (node (node (lf 14161207443) (lf 3162479) (lf 14161207443) (lf 14161207443)) (node (lf 132503030800529) (lf 7379454319987958022172) (lf 132503030800529) (lf 132503030800529)) (node (lf 1605772) (lf 864791192469504054) (lf 1605772) (lf 1605772)) (node (lf 1941733) (lf 108861583835156) (lf 1941733) (lf 1941733))) (node (node (lf 1269907) (lf 783715955963707422) (lf 1269907) (lf 1269907)) (node (lf 93694038668630720082395158) (lf 8855193846986918133790) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 122610110881991) (lf 698134917183275016) (lf 122610110881991) (lf 122610110881991)) (node (lf 1675403390463279156) (lf 12349472824) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 11208302727) (lf 3375389) (lf 8707691955289546227748) (lf 11208302727)) (node (lf 57727112224777) (lf 13087801408) (lf 57727112224777) (lf 57727112224777)) (node (lf 1564735) (lf 8265105207707556298792) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 78074452492296) (lf 843877) (lf 843877))) (node (node (lf 25840603750411) (lf 3211591) (lf 25840603750411) (lf 25840603750411)) (node (lf 6936768500368374268044) (lf 94567664025616) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15503794375) (lf 7896161322331974303790) (lf 15503794375) (lf 15503794375)) (node (lf 15503777959) (lf 135249326424076) (lf 15503777959) (lf 15503777959))) (node (node (lf 117110136283269) (lf 3449251) (lf 117110136283269) (lf 117110136283269)) (node (lf 16308936883) (lf 7822203199355556839452) (lf 16308936883) (lf 16308936883)) (node (lf 62128917192721) (lf 7822320312737077985344) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192058031) (lf 11812388886) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10551960982613777399822) (lf 13087522846) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 9076653869361651925158) (lf 7084360459103108497438) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 1153006725885853704) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805189939383) (lf 129754720993336) (lf 135805189939383) (lf 135805189939383))))) (node (node (node (node (lf 1138823) (lf 115457138711704186097745982) (lf 15972810832) (lf 1138823)) (node (lf 88253503491431971867082756) (lf 864785697394393132) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115288703145) (lf 109961766567966) (lf 106115288703145) (lf 106115288703145)) (node (lf 123159866687688) (lf 11141341222) (lf 123159866687688) (lf 123159866687688))) (node (node (lf 110512261111941) (lf 3227943) (lf 1044931881714122790) (lf 110512261111941)) (node (lf 101716705222793) (lf 14362894422) (lf 101716705222793) (lf 101716705222793)) (node (lf 11806492703664705601592) (lf 7084369473998944649260) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925283) (lf 7969732104954111623176) (lf 1925283) (lf 1925283))) (node (node (lf 6420178585566483398790) (lf 3424599) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015240155279) (lf 7822320286348798918672) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535120437257) (lf 8265006135112823734324) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080992019110232232) (lf 90169483231246) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 118208171532423) (lf 1080971122617221136) (lf 118208171532423) (lf 118208171532423)) (node (lf 101716973740197) (lf 7896071240443822080028) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632852) (lf 116561655005256) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107241) (lf 828759098526203926) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 2483134469) (lf 3293443) (lf 134156391448686) (lf 2483134469)) (node (lf 30239724216359) (lf 1080959579020197934) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564861) (lf 10604232734) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 15972810779) (lf 1826911) (lf 1826911))) (node (node (lf 1155085) (lf 3375413) (lf 7969885260326791331908) (lf 1155085)) (node (lf 11745452171) (lf 1335422) (lf 11745452171) (lf 11745452171)) (node (lf 1153027620231119024) (lf 116559775957036) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16443580645) (lf 8560172030501967134728) (lf 16443580645) (lf 16443580645))) (node (node (lf 79724123619464) (lf 3162467) (lf 79724123619464) (lf 79724123619464)) (node (lf 106114751783081) (lf 6641539521041959993372) (lf 106114751783081) (lf 106114751783081)) (node (lf 119310502109321) (lf 963869284760207412) (lf 119310502109321) (lf 119310502109321)) (node (lf 1639371844329701420) (lf 6789140487533087719438) (lf 1639371844329701420) (lf 1639371844329701420))) (node (node (lf 5973155861) (lf 954852741669879836) (lf 5973155861) (lf 5973155861)) (node (lf 9002839869819446395028) (lf 8855401011470265925660) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098995421161226388) (lf 14228111444) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7852679219) (lf 135250937036836) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1105927) (lf 3162383) (lf 882802294994272292) (lf 1105927)) (node (lf 8486285992611741450374) (lf 1080963977066709046) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4094074909) (lf 8855301938875533361192) (lf 4094074909) (lf 4094074909)) (node (lf 70925010313297) (lf 828753601303609382) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 95118293082253) (lf 3440961) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292621) (lf 7822131135164449013776) (lf 97318390292621) (lf 97318390292621)) (node (lf 15369576645) (lf 100067235512366) (lf 15369576645) (lf 15369576645)) (node (lf 7986798663) (lf 6051207673089068548108) (lf 7986798663) (lf 7986798663))) (node (node (lf 29139004465171) (lf 3342703) (lf 29139004465171) (lf 29139004465171)) (node (lf 8855234388183685070992) (lf 8855193845887406506012) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16040845511) (lf 7896161326730020814902) (lf 16040845511) (lf 16040845511)) (node (lf 1957999) (lf 129752305074196) (lf 1957999) (lf 1957999))) (node (node (lf 10478164980977407000588) (lf 864777994370547742) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 101717107957911) (lf 7084324430306089467934) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415255) (lf 10402988040) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443662517) (lf 14496956504) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 13355835527) (lf 3490077) (lf 7305793448880598712356) (lf 13355835527)) (node (lf 97318121824421) (lf 954873077803057219) (lf 97318121824421) (lf 97318121824421)) (node (lf 8523358271) (lf 8855446054063609479208) (lf 8523358271) (lf 8523358271)) (node (lf 876647) (lf 90169080578056) (lf 876647) (lf 876647))) (node (node (lf 87420906365067) (lf 3342663) (lf 87420906365067) (lf 87420906365067)) (node (lf 8707709974640019669132) (lf 8264925050528321617936) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430036103) (lf 954858786970566702) (lf 14430036103) (lf 14430036103)) (node (lf 13282160193960349040712) (lf 7231862344203410636812) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 954862087049461892) (lf 3359103) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8929043885775664726162) (lf 95667980976156) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728595) (lf 900825487046672448) (lf 1728595) (lf 1728595)) (node (lf 1080995317913796782) (lf 118757322850326) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 999903581552459926) (lf 774711505823563816) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9076653868811560468630) (lf 8264952079822667284510) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348809) (lf 882790748511567884) (lf 53332287348809) (lf 53332287348809)) (node (lf 1112522164304265398) (lf 108864805060676) (lf 1112522164304265398) (lf 1112522164304265398))))) (node (node (node (node (lf 1204363) (lf 70927023743041) (lf 129756868477016) (lf 1204363)) (node (lf 99517413531813) (lf 954857684640227372) (lf 99517413531813) (lf 99517413531813)) (node (lf 101717040857256) (lf 8855392005370522796062) (lf 101717040857256) (lf 101717040857256)) (node (lf 1007709) (lf 12348489755) (lf 1007709) (lf 1007709))) (node (node (lf 7379454313395251101828) (lf 3424553) (lf 8560262118987189125158) (lf 7379454313395251101828)) (node (lf 6789194545579406164104) (lf 15033172003) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1441222253865304120) (lf 7822284272944942678060) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 8929278100447367282850) (lf 7969741112153366380552) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 44531361898505) (lf 3359067) (lf 44531361898505) (lf 44531361898505)) (node (lf 131403384971407) (lf 900799098767605776) (lf 131403384971407) (lf 131403384971407)) (node (lf 57730333810761) (lf 7822320306140008218676) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040960235) (lf 107761669537806) (lf 16040960235) (lf 16040960235))) (node (node (lf 963870386419851410) (lf 89619862372368) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 134702322573461) (lf 864776898818342940) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704738771155) (lf 123158724870216) (lf 134704738771155) (lf 134704738771155)) (node (lf 132507192074417) (lf 7231952421693516349462) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 4630814725) (lf 3449251) (lf 140753863966836) (lf 4630814725)) (node (lf 88859811120682653817520134) (lf 819754099167117364) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1564851) (lf 94569274638376) (lf 1564851) (lf 1564851)) (node (lf 8523604055) (lf 16509747227) (lf 8523604055) (lf 8523604055))) (node (node (lf 24740957921293) (lf 3359031) (lf 1153029265336959044) (lf 24740957921293)) (node (lf 1417261) (lf 6420169578360718196752) (lf 1417261) (lf 1417261)) (node (lf 614467) (lf 963864886713696300) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 9445624753240890982408) (lf 15906676933) (lf 15906676933))) (node (node (lf 96766755176584) (lf 3211625) (lf 96766755176584) (lf 96766755176584)) (node (lf 132504104607919) (lf 7822131141761518780444) (lf 132504104607919) (lf 132504104607919)) (node (lf 972888033719779464) (lf 131953475846196) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15906726061) (lf 9002749776382260445198) (lf 15906726061) (lf 15906726061))) (node (node (lf 1261056277933637652) (lf 10469531676) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 31339772796967) (lf 123155772080156) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106488855) (lf 131955757547606) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662515) (lf 107763280150566) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1543626759) (lf 3440913) (lf 1062946280089419812) (lf 1543626759)) (node (lf 31338833174565) (lf 100066497904694) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953559197) (lf 8265042157312772997160) (lf 12953559197) (lf 12953559197)) (node (lf 12987084341976450695248) (lf 1071957876786708536) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 10537246853) (lf 3547567) (lf 10537246853) (lf 10537246853)) (node (lf 130303739125901) (lf 7379454313390888255504) (lf 130303739125901) (lf 130303739125901)) (node (lf 14295801989) (lf 8265006131814288850990) (lf 14295801989) (lf 14295801989)) (node (lf 16577798375) (lf 101164465455116) (lf 16577798375) (lf 16577798375))) (node (node (lf 29139004465157) (lf 3482023) (lf 29139004465157) (lf 29139004465157)) (node (lf 1466419) (lf 7895981168451274506268) (lf 1466419) (lf 1466419)) (node (lf 15973728454) (lf 8265105215404137693238) (lf 15973728454) (lf 15973728454)) (node (lf 69826438324271) (lf 6125057704176870785044) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 86321998758028) (lf 963877533244899358) (lf 86321998758028) (lf 86321998758028)) (node (lf 135802102669479) (lf 8855211861385427648542) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653068487) (lf 882790748243132424) (lf 135804653068487) (lf 135804653068487)) (node (lf 16443416757) (lf 16376004724) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1122313) (lf 3440927) (lf 9002893903664964468772) (lf 1122313)) (node (lf 101716705222823) (lf 13422362691) (lf 101716705222823) (lf 101716705222823)) (node (lf 4228243487) (lf 1080956278002286632) (lf 4228243487) (lf 4228243487)) (node (lf 942147) (lf 107761266884616) (lf 942147) (lf 942147))) (node (node (lf 96216999387271) (lf 3195211) (lf 96216999387271) (lf 96216999387271)) (node (lf 61026049810471) (lf 7822230214356251344912) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535120453701) (lf 963865986225324078) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282160193960348811304) (lf 8707601870102859120652) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 2080563219) (lf 3473791) (lf 2080563219) (lf 2080563219)) (node (lf 29140480991253) (lf 7896017197248293535772) (lf 29140480991253) (lf 29140480991253)) (node (lf 14295916691) (lf 116561118134336) (lf 14295916691) (lf 14295916691)) (node (lf 70926084202601) (lf 792723704437309462) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 303139) (lf 864783498371137576) (lf 303139) (lf 303139)) (node (lf 3825655861) (lf 8264961087021922041886) (lf 3825655861) (lf 3825655861)) (node (lf 6510288981) (lf 698140415546802196) (lf 6510288981) (lf 6510288981)) (node (lf 17248985277) (lf 130855037943876) (lf 17248985277) (lf 17248985277)))))))
set_option maxRecDepth 524288 in
private def p38129 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dda921c6a10df917462e885cd0c5d490637e923fa34a24f291ec2e703ba47f28d9c4bb0d5e162c26845ed898a14b48d945eb8bd618a42f6523b8af617a291cc7bb0d861a7a91bc58d09a148d630c84ed0c2548ce36185a9236943fe26190fea4630f3490e494591a2251437c522f8dae170c27551dd8092007c05891dd08952136493884ca45b01b405043f58dd601c427d43f387e610fc1fa522b8d6e1c528c9c1ff23254876100921ca45308041e18267047e46ec37f5227912e48964b68858a447175427d5221802200340cd521f801a067290ec6d100ca08fa1ddc22502de0ede1dd8439076d486e0e487fb0c76120c40a90eb03d9486632584ed0bc9485e3228668a26f01f489b41a38c8e19aa0cfc1a30032067a90ad215242e3ebc1358feca42f09bc1388fa4a42b3a1c73e826d1ced484e103804b0455484623a863d2301483e2068d1aa41b48347a98feb03523dda906d20d1e9a06c47a1520d836e06ac7b8520b828e05c2904c60d0cd1481e00f80cd22054816412866a9153257c45452038d9e1bf2900c2ad061147fe36382328b4b169431751fd815e03920fcc43d086e19240fc51fb821600a28fcc3b9083947de3ab855e84b71234247825aa3eb122c1f651f3828e06728f8c68323df1a143bb50f786121fec87b51ed91a2251210cc1ff006e0b2410c51eb828e05da8f4c16d0769479e05781168ff3192c31747f58fea1a343fc5111839a4444317416582ca07828bdc48722f507de32781f6a3cb0f4c4bec97d118725bc46151e38dca1fca89fc48f227d078e0e581e2a3c3192433451df8afa1f1a4b1c97312c547761cc8170a3b7082c1598028a37301748dc51d9a1ce05c28ebc3c3047d475624384ae905f20bc47684e8a3a7006c34f51d18db613a625e84e8a39f0c643bb51cd897a01a427549678c8e20aa4aac95512cd472e1b5844aa39301440b951c784121ba434f51c5a1f6211a8e1c14f0b9a161a8e0c6470ac146fe035918ea37b25cc42451bba1f624f28dcc4bd09d2022c4768971108d46de1588322921f25bc48751b5898614dc8d9c04709c146c629a870ea35f1b7438851ad8016221c4b8882ca35707fc897821ca35311cc24b51a792561972267c4bb099d3b5601b803f1da946964b888eca3473e8c7ec82631f7546860ff8218a33f01b404e478d8ade1e328cec07d0ac1466e10486e90d3e007412c519989761a9428a84cea32f214c44551958c8e19a23dec7bd0c5d464e1c186a70076086a8c8c6a50a321bf28c7c2b10166045a8c6c7df1011462e0a38172a303460432e518989aa153a8c3c1c908f6061c0f651858fb61f5434f51838cbe460624d917f926224cc46d517d839a07da8bdc2b106620ca28bcc641039206240f588338b9212e641f887e82f7202440587bb0d7a1a7a0bac175002205ea25bc207008a1b141d382910461029625c8437096d028e052800d014520c60058833106145de32f881722eb43a44945121866244828b9c92d10d325bc434517184120f741438258a2df1a9c10c516d8b5a184a2e9c5d309f545ae2d1862ea2d30824371828304ad454e059831d022d001e003800122a5459e1b9844aa2cb0dac1f7516388ce11ac119516192e224f28afc147034123164aa88c4a2bb130c10380530051456e2bd862e92d3456c37e494f92e2253a41cc83912d1456e444893ea2b3249c474488992e622228abc7bb0fed224602783af02ed20f641e8890816b074405a515586220c2c22551538d4a1bf489384d0923b255448e5145844200a2422c8850cbe211449a487ba28a21ea8a8c7570651453e3768258a29b082412d514b829a066a8a4c1470335451e08a8328a28b25e4494514382d6059401451418ab6401289fc64f039a04540fc513d84121bbc12d485392da214a89dc461096944ce0e59132a26b44d4396494b92da252a89cc97311c544de3778258a26b252c4b688e4922725e4489491990c624aa452c9751149245e4998918907f20fc48b512583964492899c45f03c544c619b84b0800b001c00280010d66133c10d912f91d2249c447512d88ba4462895c8bb12de21ca894c6fd224f238c4b9893ea24b11b40f1497792ee1e4a3a9c2b106491c6636f870e84470ac43a9822305e11c5e38b86830e31448e1088fa492ef25dc4bc895892bb020c73d45b982de137c2dc484190822572890c45d095d447e1fb84450659447606f81e2a237082c106844aa2330ac417a511788d61d54406510188e2440288ac84110c2049a438c8d510c725d443848439086218a889c41d1f9d44460a781f6a21f0e44886c8d5117325d445c510b898e18ba884c3972209441e1b591058562118c225510383c6077c2328176a2030d841e950ff8d86138287ec88721f725c444950dfa1be127287cc983092e237642288dc926f20bc49b8680a1ef205c4bf88b192be22c2456c979115943d60a38028a1e707340fc50f1839211d424d81ef21df234c876c97910f543ae4c088839266220a874c97912ed439e20b90e588b612ba871c46305e1438624d90df92ee25e446950dd8396038c23481e2a1b711cc86cc453038e126c05f88db03b621764218876893f071c05f81db024e21c44ba885c83c3072c0f0449d893e109424e50d7838e18cc22981d88cc7072431e847503d91986331861b0cc1435620184710939) (ReplayFast.packedGroup 6 0x495a8eed10b257d46c60e891dc84b309fc12c476780c21d9a8b7c6d12451440e0e59102893f116424f51018da24b224bcc6e5257525d6369925492e7099c90e497180ea4ba24b7c04125cd25b603592dc92bf1434954493b8dba499233ac0650ce90f6e35a83da926704bc91e4931898648e2493c069245d2496034929092471e848e7492183fe45ba48fc6b9236107660e381d883d307240f441ef839207ba10ec1ff0439085e0ff8216843707fc10d41db838e076a0eac1c703a9075e0e381d6899712ec26544cd89761332269c4bb09a524261fd910083db07240f641eb839207aa120c201048108e61008238847b080411e423b840208ea409c7fb102520663fd8818902b1fec40a48118ff62042111c32f0445205e3fd881691bf14648fc488591be221243cc8df10f121b646f886c90cb237c43248d1926624c2435c93310d520ee468883a909f234442748cb924e232a41bc927106d23d649388f490ab249c42a48a192be2282430c95f10c123e64b788f8917725bc45d489f92de227a47ec97511f920d64ba883491ff25e447f48bf92f222fa481c96d1211233e4b988ce86d325cc1b4485192e62142466c971119920b64b8882c8d0324ec3404627924a189a480c9230c4d23fe48f862691fb2484313454992021522467c8ff0a91233647e85489197240c2a44435919e10d2464c8cb086922d64668434906b232421a4369916a0da2005c835001520b6416800a906f20dc005483b9076002a93cc06324f1485e3039216a4b701a492d43f5898a0fd212dc20904b547fe10391fe84331ab410c51c3898e470a8e8c06923a13b5601d8ed4a32709b48c95121890e44828b1c20722c5454e03a915282a3073c0a842bd84160af212bc20904ad0956104825483bf072c0ef41e583960792119c207046508c61038230845b081c116422f840e08ba129c20904a513ee26284fa86ef08341bb4587898e161a115c207045507d60e681f483f707340fd41f3839a07ca1f5c07907d54a9637592a4a2e301e48b85277841649da93dc07524f544f603e913ca5d7111422083ee89cb1b3c25e924109c94ba61408131013d4b9e14b92e58266026a971c0f700514b2e28c92caa5c30a1489b423f8da208048a7823e85f301bc10482810626095a179c2f308760be296fc7710f594b7614b92db8262026a941c77b0ded48de3b286710df148c60989250a3f300f491b516182e2007c07246cd8d9a453c9185107887e10dc8fc44eb8d9e13ac8b0920290ef122c88344a990ee10d449988ce874712a41d148ed86f205da44ec8d11139224e133928289d7080425e889311da08fc27583bd0b76068296cc0d90aa54b5e1ea844a90b325b442c80f0a5ab045c1a991e706b602cc3d382f6a5a7192c2b052d18dca1fc2967d1bb0df54b36023853724594b2e01e9191224e48da964c26723ae453e8dd86fc87d708241f5914ea47f48fc37d43df84120f7c3768254a58f193c2af42598412096412b83d522a949ae104926aa58b24ac486c975121948de25d86a5246d4b0e13f9136a58321c424a52ab897a4aaa95fc7bd0c5e053c2c352bd85d20d7295dd2450fe1134625d84d0a5731a8c37e52b7840208fa941c2010da24a0a93bc72124ed4ad6233844aa4ab080493c830324a94ace08d808aa5631b3c27452af8ce21bea89bc209226d4ab60868028a55716fc275513787ba44da954c6a3240549ce3619272a4d71bb493551ed909e47b437d45dfa3da213a2ecc5df0bb1488e03d92228b43168431752a78ab218ba952c4c500f6178c27d526585364a924abc29b24c91d9e10086d506061c6c11f89570ecd45de31d9176a54b1e7c389494992e62522951c6af0b221f42950c1e70339215e4b8885692a725b44a9529f808602824abc89d11a2255a92cc6b90b564962463c979118e10d2936c6e124d94a7616b8136a5371eec3f85299a50a49e294bc66f09d14a5642788d111ee139e25e84e6a527119c1d852918782496a947c0430139494e034925324b54a3610491368daf01a436b5253a4a62272945c8390fa14a2635b879d235d138626184e0a50f13a4942c0f3244a23c2938c6df0e21238e471897300d249c233ac6750cde4a0e1e0823e87470e8c2115281875216b43f0527f87460e6422546d78dae49248ebc20123ad49f63e187f283ef07dc8f352238dc213142979222a4f70c4c8b4522f897a0f34917925b2493492447a526d8d7249b22ecc5d90c5d174e26286df0a5e174a93cc6d309d149de18682d901660af21edc2830f4a1c421ebc3d707b6112a49cc97312721a02474c20904b120e641c88e892d725c44b552758dc214ac35c8714a4e716bc1d487e0a4e323bc8e8526f8402016c8ebc6d923ad49b6295870ea4d70f7c12c5269897600cc268525989864962933c6db237149963cf8716a4c7218c43e52618572112a8ded1bd11c5497e01991b2a4b3014492c525d8dc60a0c3d48710a4b7080436d823ea2e31b8c8b852598a6a138292bc6db040212f48f187f50d2616ec3bb84eb05f6495647a92490479494e46888f723a11b5e25e86d70b7a13aa928c297014547e624691f8928b251444e521d8da20f0490e91bb24850b9e2d5817285af0b9c16b844aa49f44e4477524d801a0064925c5ad075205da924c927113520be41788e0a48f1b948f192458d26)) (q (ReplayFast.packedGroup 6 0x13f444983c1113623d48e881b11ebe14c462e90769ebf317483c4ef38dfa19bc35186a50f023e4483f4bc980be0a5c12e84fd0a5a14dc5e4906920d6249c8e8897524a641d48d29071077a1b9449e895f22ae41ca5e4c6d107823bca3fbc7f71e2d254e49e8859a34a47423fbc29704ba0e1c27e8fab10b23e247be8f8100c21b443fb8f8523a2494c4a991a5077a4c2c49e8bc91f064bfc3bc91f8979313f429b8f8712be19bc9218f8f0f163e2c3fe8f928fef3e247be86d100c20a5c704825d09fa14b437f8f830dd631741de89530f83155c31787c10fed21661c3825d09fa2f2442c8f6304ba3d7c824904700c63e3636784e90d4a49027afd2f500c209747c68f5f256d3e464ab907c9f1b226c87d88f5127a474483b8ef98d4a1bf242ccbc910b20e1c12e84fd1df23d8e841904d24a63d7e1de819f0c9e158277cc29704ba13f47d58ef920d2411436791d1234a24f42a58f5f20dd3be629b825d09fa3eac77c90492096018c36784e9234a24f44af866f248641443c5904f0ffa414a77cd2f51df13d7e35087870df53bce030823f256e3bcc351889b21f623d449e91d10cde421c3c587fd21113be6030825d09fa152c77983bd07863ea48e88975234a24f433792430ef2424c8fc90909de7018411f92b70d42226c84288f523a12f261c3809109fa14c42968bc89ca341b43688f62979309747d78fa100c22f2483c8c5d077a06840cf814f0c9e39443174bc98da201847d38c5d25960ef40d081471e8d216614b83870122097427e8fab1f1a423c8948859182a2f248248f91208d2f26100908d179212ec83b4c159df23bcc77b91d10d4a469449e9202979302a403092f5211a41dc01c8c1490b313f412e908f012214dc84081b710b23be47798ed3028e2f249294859823a02a495790491ebe018c36784e923e623c40f38858a55f42347d45129a0d241148468ef4a1034204825908d1df5423e841904d1dfa423603080a9023a474492988f1077a48940cf81e701e13e3614b8387012214c453c4cd18da244a262ec6a5047d30564ec88e121f620b495b814117930ef40d04a79a11a3d1c7d281b71f590e1e1c3806f14f2028c0508041179120be8368ef5105e419a5e4d22f263d29e6997838693b7059c0a849d9807246624abc7bb25a10e1e1c38fa287eb1abc2684387870e4c4c4ab43879e2e0e1c66883f51efe27648d189da87eb3e8466883f513b2028c08c8a7902663ea402f91d111e248945e48cd10312366a5e4cc5d01e129e61c38f6c93b33e8c1fa8cd1070e0a5c12e8f6d1f523e849938fa487eb33441c38fab00e20fd405180a1023200ac023804113b1276e7c69329179127669868f6d00be29e460a89db0306276462ec0a91db129e602f8faf1f4205fc0c48ed91f4e080453c80a926112f2662e818917913e3662e818b18950fd6668807125fa0fd497b908f1f55254e7c48f7d1f1a01841818781047a225c87d8953127a4abc3b2400b801603ca668d2ef19a24b9c30b8fa3262a068a977d2ef19a14bd636886db210533467d58cd100e24bf497d92e79f564b9c038922925e9255e4ab8562a65f0a047d1532d920615ca995c45f03c14ca624681f2a64f0f04929508fa11e3e927b1d0671ec641b4965906aa64b0db40a853238f3a1c3a94dc6df25354a469489054a6134c248cc49d981e22764005d225001520be01c91990d9e20ba990c28100de495a7c8c6cf00c600e441791988e03240c47246ff9f123e047c18f911efa1a9403091008cdf1c0433786fea63f499409d531d9f523eb42df8f6ca6371afc2a953198b5e43fa98bcd9b031a355298ac7a90e2d4c4e0389228a6231b742b1530f9276158a88fc48b223d4c3632781f4a6170f041e18f90a52f4a5c2675309905a23821c3c06d070e4c1e008923ca60b3c5c08e8ed8a607449c97f53018c8e185a97fc6a50df54bf637384faa5f7185c97cc6470ac90e1e1c3806d1f4a028497bc2971f454bd67d7851f1f59489e11e922701e94bce924925a870f01b41c380a0a5e3495c7d14387870e4bbe14d8fa2a5db0eb42d852e9806a4aa62c684cca2df4aa48e84387870e01b47d5809d22de3e8c036828102663c5c91e8fa91f423b640318141028e12f410091d101523d1c4779237806a20c28b7c06d09f64a9491786e71e2e423e7d78fa11f6e423c7d9438780da0e1c846c14724790e1e036838722de42328ebc6290ac145be91485630dba45bc91e814f23ad0e1e7d5908d00da02741c383f9054248bc668cfaf0a123ea21c3c3f900da0a6c140834f06723c5c7d78fa1247a142428a81471f523e9c7a384fb24661b9c1db8fb51f660e1c3c0830319a142361fc806d1f56423491b922925cf3eb42838fa8a46f0a849179236a11b0974036829b050248dc952908d0a3e3eba96ec7a106a94b260628028a57f1924879512980721a948949198a57703cc913823ca46f48dc840850921154aa647b889d04794a4682e8267208549962b19257862a49563748256a3af1c3c30a891f0d6e16da8b7c79d0346185a847c0610f0245ba846cf3d2116412c8478061211a475a91ec19d034248e6246921d8c9e43ca846c6d100c2226c47a908d21021424274508da1f624f444b89530da213ec373921d211948de28f8507210548be37784faa4531b8427d521d8f020c0c91b51f98dca) (q (ReplayFast.packedGroup 6 0x3bf641a88c107a53bee328882a9def1d343d64ef586421ba48a64ed3828e4b8c8f94cd18642495260ad30313b12f2603392aa800f001c78b491d85be1c863908604920f121425849058072215a479c8a91169224e32e88fd1255215e2b98907120a44e48d29296907717e4593482f86e6477a2bac2b90d3d0f5e3148564874718ac2b04387a49e49e2003c57507ae018c7d58007070e01bc27e8fad0a7614dc7d78fa70d9e3e3435284e904ba46947d1893d24ae0e8c37b457587ae138c0038575105e01bc9328fa2905f0a247d745758be20f5c7d584e3000e0e1c27e86f10a7a20bc367806309d2469449e89570aea4c142a58fb08aeb1b3c03184e9234a24f44ab88f1120620ec3c086f70aea1a8c32c8fb51f621ff47dc483b80de4bc47d9482fa65e001a380c7230c0b02c415e43d7800e01bc7d5932f07ae3e8c375930487af3e8c003806f265e495c1eb8563070e14cc7d74571a24e1bda1ebcfab070e001c997806f24ae0f5c27e8fa90a5a3ecc7d386cb0d4a1bdc996894087af3eac1d1c7811f650b6624484b481eb17e46df40f38dba1ad43cb8710800f001c7d140ef8e0215ca003cf171f4203bc00380f501e505063cf91ae81eb0e1c29d8fad1f560e1c100806109fa4744479891d05b223bc4289139097a14cc29d83a301ea02540998ed907ae02a401c80c1106213340e981410b1205ca1d1d30500821bac00c806d1eda4c741d18605036206ac2c4858b1f4a3d1c0bb83a91f690e8e32c856f1f721ea46df40f59f560e1c27e91d111e2240c299857101ea0e8c7b681b11f4920b617d83568fef23bc89c86ff807a4aa21ebcf4725d23b6216cc5391f4d03d6036882c81e70e1c07785331f5103be78b86ff01e6001c1c38fab19a23e8427e92f51f5247448d2893d105e03bc08c93051f5e3e9c4ab86a51f621bdc17487790f162f241ae40ef89fa4bd425e91d111de23dc4789225234a24f40778faf09fa47448d2893d11e24894477913900c24bd44ab82d902660f5c07a80f105f60c0c001919920f641f4174879b06ad0f5e09987f71ed90b668e888ef22723e9c4ec8ed881df2274030820100da1bac982883b12ae03bc07a80f105f60c0c0548ef71bea3bfc78086a50f361bdc3c58f05095a108c1aa846308420b641eb40efa272018410081e7033a067c8f98141077a0904077883110ae3bdc01e8ed290af276401a8f64905f20bc7d791d111ee227497a8fa500c2215c4498f82905f4744478922511ee12f4030820100da1bac982882f1076099c8468c149de712b43d0835a9ca312b41ae48578d4a099c37e893f127a44e442b89d900da1bac60a4cd18a6e3eb237fcf171f420e1c07985f10a7a001c97a86ff19a23eba41dc06d0dd63bf405480f103ce06748f981411ece00d441d4cd1870e13f47d58cd1260a3ea48e8854b234a3ec449e895699a33eac1c384fd19a20e8c7d491d111e2240c2b843a387f217c47d58659263a3ee42568e5102a62c9c1d18d870266078c24e8bb911aa3b5e43190d69ca33db40d58f4699a301b437593051f5212f48e888ef11e2489403082011db202a407881e7033a47cc0a092371e8d317621d81e28dff1bfc7d749578d421e1c37b46ff81e61bfa42bc06121f6469444991d11f091bfe1c384fd00c23ea47d291d104ce46944ba86d7127a3ecc7db895f12ae3ed2079cfa101e63c5a366c065112503ce1c38531000e1b347d6838700e213f47d586ff12de4c147d780611db202a44ec803911c2239442b8853120603cc06185710ae60bec15f86590ef20d545e4c4ad1f7129e61d485b0905b4c1c04d46ff870e14b47d346eb80824b92366cfaf0d9a099c7d246cd870e14b4038853109fa3eac375896f0d9a422c83c8cd11df51b36038896f0dfe3e9c7d780610da21a948c8823f127e0ef489c89d91dae1b343fa8f028dff01c44b7806104023e9c25d86ff1dfa04740548039105a238448284cd0bfe15c2416c857105a03c40a092a08dff1b443529191259608fc49f83bd2272457c5e446eb870e14c47d68fab070e13f429680610a62001c37f8a790dd604cc7d786d11de624fc49e913921f64adc62e89d91dae0f0477a4c5d9f060f0483346eb94f21bfc03880610136010c7d786d10dd646ec7794bc993b23b4a37fca790dfe06c4833907520da1b3635286cc94f301c453c46eb8da239444498f8325963d12003c38709fa097404880070a7614cc14d829d2086416482d9055264e494c7bf83bd0342051c0db8f60800f1bac003905c8fef062459340078dd60e1c003825d09fa2f248219059124e1fdc9294bc984ba13f42968f351f42017c82b86a50d9a08fc3fbd063077a1fd2003c6eb070e3eac150825d09fa001c82186d120b247448d2893d0cde1bf4921878b0d46417c83287fd20c1001e048809704ba13f4298852d0fee3c3c7998f3d1e721b4435292cb1e16051c8af83bd082608fc0bb8589000d1fde12e8fa120b6415c36880610d4a4b2c11f83bd1efe457c7b046eb9f5e1fdc14b825d070e13f43758f331e6e019436888930782226c47a823f09fa1a8c3528f3f1e7248cc2968f3d25563cea375c7f7070e3eac3758fa08f8313a43c0923e8dd72f2462e829720ce1a9472686d100be097427e86fd047e1b3449e83bd20ea43ec8d2823d23a20c0c83490710dd61f0262ec05f04ba) (ReplayFast.packedGroup 6 0x3cc2af54198dc61c42a0bce611c0a397c1fa93f71ccd381672a8e5f210e3812a0ad1bd099937de01680331bed504e36991b8a32f465c0614df5806200b46fa53a7809e4e9aa08c25d0e214a1e0549286a81f018c9434179875e05e2a06c71f238d29e60e781cb0c5a05cc53c8170a817073c0e685d5033950261c58a4aa80f03bc2675405899e46f40454e4f9c9e014c0238dd89c9f377c0228e4ea80718f49e054018dc6095a9ffc47509314ff636791b8a7f706240f5518d88ce46329fcc6ef00fa3e0a9fbc3a704594fd62fe8b1ca7e7082c1048322a7e318cc98e53efa24a01249cb53ed8322065c01453eb8e924fa626a854ca7cf18ec3fd81c70c6623f29d3c3af274d4f9615b8328a7c7130c2a653e18e861ce434f53df8fae1f7434f53dd810604aa9edc48d0c9a06648be468d8d1a1a0c3f053d98c664ee29ebc48d032a07ca9ead3c50a994f4e2368749101a45ac2a653d18c664ee49e7c9190cb94f3631993b91232197a9e5c87b0cc14f264328934a78f021c09547038e0613cc29e53c58d86422427093c381be07929e0c1ef05a721ec32e42cf85a610a416753b386764eca9dfd0e921da120c9c181ef0eae039c2b353bd8c96159a9ddc57b0c9613b430492190bce1f8c0be921aa773116405f81daa76f18ec31e8c10a76b122441553b384860c9a9d8c10106554ebe8468560a75b11b440453ab8af217d42cb53a988a24daa9d3c6c504650cae32584f70acd0c9e1958441064d4e9605b8136a7471d242a653a184860fca9cfc7bd0b0d4e769758324a737206c0d1539981b244929cbc46d03c14e56376825482a3160c0a85393890e0d5a9c8c4f70ac14e3e230880aa71b0cdc257538b80ea094a9c4c2ad046e0c1a9c3d28d0ac54e163ae93838906190c40b53818d8208ba922c68d24894dfe122824b083d4df641481a2a6f7116c259515181ce45429bcc8b306114dde360822c9167220c459537588660e3a9b9c22d26e31b14360880ca6df0364899536d866e12d29b3d36707294dae15682d0a6d311b440553679176229a9b1c8a511724d8a9b2c1530b2913e627c8562a6c70b442198390a6c320940d1535f846a1f8c1f9535d849647d29adc8370d011cee3a3873b0d3d4d6623b8814922f08d408383228b93245c2e45341882a12ba069c46b2681031e06980c6a6af1d7440b40c7818e00a29aac36b07694d4e06d93518eaa154a9a7c6bf09c14d3612483eca697036c09f5349918621fa9a3c6e904a94d168748816a687098484b491190f224429a0c82526694cfe412866ca67b4494174880aa677087c99d87fd05e14cee10f83b2a6171174198930aa67315ec2f340d781ae44921e8c23707a14cde3ae8976a66b1d2c40553338e9a4cc606d82f492ef25dc40b48b586c208dc45a88b1060d4cbe2309312a607123c981532d89062054993d0eb03dd4c8e3de87e0a63f1fa46df531d82b2076298cc57b0b614c560b681e0a6270cf4985c48709694c2624383288b3f167c31753078fd22052982c361118d4c0e08192be922f245c4c052fb8d8a08b2433c86310cd4396242841121c94bde8958394a5eb013c11552f182fa1f8c1f852ef84860c8a974c86111014b9e35d92e5808a08ba971c53326253cce0a380491e6543d603990f4a5a31b6c11e52b58fc20dac95a52cb82920dda77ac0751de94ace35380311092211c44490fb1242086c77f8455055a4abe368805b1dfe4adc1b08479061222c445a52ab8d761c421fac59107e94aa608c91b899a301d466852a18da21bf294bc8c711460b42017c02f0a363e2a932c04b045d4956252844aa1271b1c8495087809e421a476c6b311d9490e32690f2a4830034118523f8f7e0dda7c1c6c700a63e0a1d5c04f075608ac234920aa46f013c36283af046148ae48a85c4a3f30af422551ed8e460af28e2c62f0296161a8ddc6930d0a1f828abc02d00b24aca897c5d50a5248ba894c28b074e08c2849c05309c1424601686cb02421e04847d1ed011542362e785cb0c5d1f0636587c0a113014498c4f85806646e213ec27d1f09421e14986bb210b0e941185081870a4202841c6b70e1d4206358821aa0ff1acc267507d8da600b409091b8a0f71b84389507986d60fc283bc14722f941d635c85350e2941ce370852b245541c603e8258a0df1b5402d811f0606022c834d1c50479419e37090638a5e1c52830c2e104b21a0c118822f072e0b548aa844b07b2094a170c2e1074208aa82fc6ef04ad416e16a844a85d70e84175505980de028282bc03d0706086a829c53b008a0a54916505180ca0f0495b504f8d8a08c279dcf3b127d41262319118a08f1aec29986e10e293ed606d85509f4f0a54022806f1f093e4e35d822e9f2315ec3fc4f8f807e1acc7c5838311d620f410d4f8b8b1a13424a9c9530df50bae175822a9f131b749914f878d66468489784d09f0b1b8c35d8f8391d2095c1188877045d3e0636382309eff1174257844105e93df6363822e9ecf4c842b14f6585c608ba7b1c06d01353d7e022822a9e8f1b447a2d1930d4e25a279fc64b0ac93cf6037828101353cee444821a9e7301c4299809e9e6f193c8be4f35808e14e404f4f338b5a05da787c46503c13c2e37d893f2272133a782c6a70df93c0e47a89431e031b4477c48ed807e134410d858911d93bfe36882690479)))) (q (q (ReplayFast.packedGroup 6 0x19040c481ec9cbb17e43304e5b8c7a1fec40e865f22ee24a43ab90ed22f6039c0f74e59904e44ea72ac64f1ca304148794e4f8cba45d440a4e4d89164bba709ce130ac9169602885a5269d392e3aa880a9c27479c03b855e877f11c41568495086a0efc1824e1180de0a0404f4e0f808a0a349c042ed80960bb41194e0d829248fa705c05b1dfd23b689c888911d9381635092829c074b8c32586b922b617b26ffc03f0d6613426f7c06d22bd37b65e4924920a137ae03786ed1f0537a60c4818b180125ae0e781d112d537961c5821a9bc301a43e04ddf89aa151a6eed2cf0479376e1e0823e9bb344e48cc4dd380d2374a4bac06912e9375600e91d29ba71b6c8b74ac18d66415a53cc15d02b62b024b5c207009600a24b0c15d0435239e2a58e348fd71a94267402f805e386a2c7c04b28a1069635a9422805f38d4017858f0c561fac37091f703491fae3d286b528211f3670a82611c2d163e3d286b504ba49c20d2c25d01e6163c0d286b51ca2097472d8e551cca39a4130826527020b941f58e5f1c0a00ac1168e6127ee0de428d8e671cb2505a2c7c25d0d6a1e94a0c41a58f4a1ad412e9419289206946ea8ddb1ca237943d286b504ba18ac22184470c5a49c42f483f71bda0f342e08d62834b51246ed825d034a163c725804f2701163e72887a50d6a09740e7862b0c5a0734938858f0f9a29e4006819d286e17923e6c3bd2892097435a92711bda1b648438dd91bca073c0e580510f9a05cc0b88deb0b120de435887b50fa225844b587eb24da16f46f0458f8c5618b40e69149033e01ec2f241a5a89239446f2825d087a111c3168dd3034a0fac6ec87cd077237ac2da858f071634b23e6c25d0c5641cca0d43eb80a64e020d2d4491ba639446f287a50c5a16cc6ef858d034a51246f286b504ba18ac31692711bda1c4407986e11bd237842f287fd0b7a37bc4078dac834b0694a248e511bca374c2c6803d0f4a1ad412e8deb0d5e46cc473895524e237b43da87cc834b51247288de504ba13f4280907b1bc100be71a8e51289209740e781cd1bba0fac10786c127020b9402793f7001a00ac1168379005e50b47278de71bca374c6f586a50a323e2c473895503564a8c6ea87b51bda0f840cd402f9c6a0fac360825d05ca08b41bc8ddd27ee39449c08053009e0034a2481a524d639347018e0f1c1637fc7068e131c221a94017858d0f6a4a2a701c1af034e380a72cc7b528c139366f28dd3035637521f5c3eb28b9382603a945687d709747288ddd2892394c0d28e091c9a06bc73141a5839e18ac31681cd00f20fac1ee91370bca0692726c26f1c293776a248e4d1bba396472e4ddd9bba516c6f34e4da89209749c08e4d04ba0034a2f4e5184ba39449c0804b00a6153a726ce4d1bce376c1338ddc9ca33944a24825d0c56392ca14941d1bba516c8ce8de6a83b0974a248e511c9650a4315941d233a3972a0ec25d2892394472594290c5639648cec7130a5e1582725ce4b1bb2376c12f8ddc9ca3512412e862b283a39448ce86b528cd394612e843d0d820b949fb88090f4e39428cec25d0c56394ca14943f0c564674729545383960744a29541d84ba51640069381289218aca0e8e5300fa01d42b0541d84ba1ad4833941c9cab396c1308e54a8b3512412e843d28b251949c082e500964fdc3a48809095a51a61aa8107026d5196a2c825d0c565194a33d0672835519612e94491ca6517e92b862b28521592a2cd4490d6a1b04a2c4e539ca6517c6f35463809204daa2cd4591bad518641c92a29c13383c1378e08a8bb51246eb4e579c4209c47194e4da8ba5182725ce4d04d609947254e4d9cae098472654599c2a09bc7194e5d9cba09bc7264e5984e25162729d4631cb20984729546384d209bc72554619cba09a472b545f9bb6098c6ec545d84e2099472c545b84da09c46ec54599bce09ac72947138f4a1b8c389545783a207341898116a8a70ba407254518d820bb411743db8dc60f6aa24d4532892385c37183db1c355126a248e2104ba097ca285455a8aa09b41338e4aa8ab39341318e56a8a7512412e8e211c6609b4a28ce1528a2386aa27c1311c35512670d825d28a251240e781cd1c0e01b40ce819b07c20f7470a944b0f4a513aa28c0452701513e38b862b0c5a14cc29d85e4a893512402380410a9d51363fe83b8a0f71e9435a907aa89305f412e94491c3625b4a2680a10dd6153c315862d0a7214dca10852d0bce0824a258006a89b01c470d896d0745512e70b82631c65512612e8e1b27030b949c051298d8a44a2a23c8e105f6511a0bcc5af02f1511e87d823ca88b012407254438b521f82a20c1cf03a2082403e8028a87f495c2b2543d8c5607440e681170636157aa1dc1cb03a20394a1cc04d0a9950de3708710a8530c4c03a9257285150d6130808aa8670f74129543186061b5495d542f8c8607baa16ce1704d238caa15c6a104d21beaa14c62b1bf2157aa13cb2920bf2cbc4108b129bfb43bc24c4df980fa417a6f8c8d50929378e29186a704de42426e8c8a911b1373e6e88dcf023604746f14dcf9b9e047c6fc4dd19ba237c40908dfca0fb142c83e47138d6a1c4a943c6cf00c64a1aa12c4c50abd508e3d18710a843073c0e884c3008e00a2a0fc0470a9d37de261854e9beb073c0e88df522ba37daa0ec62b2837) (q (ReplayFast.packedGroup 6 0x11fca9e5555a0b65526aa4826b04ca3e82aa4ce7904be39daa90d52104ce099474355219f8e09c473c547b988631dc6278bcd18f611e4a9e4f1592224eaa789d01f20421dec80e4e6d8ada04a2704ce6d1e2609c478a42b399be302c0768c5508c6046404182b3046a3824a3d836b2aa25524737547b98aa352c20294a88567118ca3d836b07da52b47378dd7089601cc1598116a95b118c0369521013551ee62a8cdf1a9652b4a3d555384da3e8212bc3f10dda095c03a81f2aaa3118c79e9521844e5482a55d4ab1a9538267048dfa9e1b01d403c8f0caa9f0104177554d88c612d2aa5c7e3103155268a9844aaa8f388478e844b00e6463aaa2c2b106461d4c07387572a7650baaa1c32906461ba4aa0c06f11d154fe2448463096554f63ae94712a7743ac9c1534d832a4d32a9cc7270f2954de31f9306aa6b18040e1533da4423d8a8a3c3350562451a3a3c7472679451e2479146aa6703741775531830e0f4aa97c17d22f954b66cf86011b5d54ae3219186aa534d1c89e938b2779549e8eb85e6aa4b4e5489e825300f217aa62fc1192a3e317c05180851cf9548e0c38f6eaa0f054ca8340878d4204644ab86f909fa021c0518e7caa43010c1d8551f881a100c627551996aa5464a8ec0831cf9546e24e849b08a654662018b8eaa2f11141dc47638ef23f3c7fa87a70f521e847f78fed1fe21a84365871b0ec625444a48730aa2b103463c53798eba4de2a89c8d3093954466819471185d451e3b89146aa1f206ca69550d88a611445b0550b822243caa66c7572999542624d88d510c61ccaa83c0b703a91cde96081d48e672efc6d7863503b119c639b86710e6554164158ff4aa07207c6e25501a99e36baa7fc81b1c9553f632591f6a9f71f8c3ab8818a9f31c9c16854f78e9a0bca27cc77500524ab427c54f58936114466154f3901a4f7ca78c2b90e4953be82893a99ba24ea2311c4ed0a7d07a687680ed03d2188c0f754ed88ce20ac72554eb809a0392a74d10b27bd539e05f8edca9cb08941d854e39fde3fc43bd8feca9bb118ca6e54e19f1636baa6fc4631c95537617b87fd076d536e07690f0a9b30bc41d3880ca9af206ca6ac46729a71d2440554d18fbe2032a30d461128d533e31a81daa99b039c2b254cb988603b45e654c9856e112aa63c4ed0ac553162b1928d0659530e89b94c1a1d607b2978d13725e207b2a5ec64f0ee252f2a5fc20f076d52f608a8564a97708341e354b98802294a8a8d38322a250baa5bce1b10ed52d615a844a83d3072487688ad03d2231aa38c64328e10f261e48306a92b525468051fb81c6079288ad1151101044608891faa9670d7c46354b188fe07ba956c113255904260878108a95f05a49e154ad99be352c62a938b29571014a5354a99e3a4e2c7de54a7846e3ef2a52c8a910e9528e03c8256a94317d46d7549f82c605a4014549d8806359aa4dc871093547a623291e8a93343bc0f75497a7da45f2a4ac0ed1859524e222843b089215d2084c109005152468be91110341523e6af818917fd52361b787c6a9170ecc1da804f045d21ae43588da95372a6c54e869e878f0db401441e9860a0f1c0f454898b1e0ee2a43c163005150eea1d85528aeb446c2ba844aa90b11d42388bfea907012c7c95481809647f2a3bc47328ed51fe438849ca8fb08dc7dd547b846e3c62a3ccedd1faa047478d547788e23352a3ac1211db951ce1b7844aa8e303b40f7546f9a0603b461753d3a7a60ee2a36c94b111550fe231943ea8d7020c63c54679bfa461aa32c09b0a8151864a78762a8bf43bc24a545d88c60e5c82d50fda1fa086aa2dce7b1f7651660378252a2130ac42318e1b22120bbaa2bc3591fc551461ae8fe2a88302cc15e543f85e20e5c2255437816e154aa18c16d03c950b62be85b0a857086c87e92b6a84711a407182f4a83b0c2407390f2a837234c24a541791ba126aa08c48d0895502e15a87249ecb012c7b2531588ca4c529fdc18d0c8207b29fbc40d09394f4e22282f6a6eb0bcc17b82b106b54d5e3b4876d0d3d0aa610f82a8a67b118c19a82290edf0ac4178476b8ed61dbc34f50918a464242482c4ff1209418613c9060a2ef1fec8bb4ded8db637b26f5c27b1bd537862848de0a6670184a18532d8da250aa98ec1cb0c5d4c6e0e593d2a0e31bbc838529980c64a623e0c5090f81305628a8c149f1b140c7c65207801e481a983c48126ad38163658e049bcb1ac46f252ef8c824fea973c64326594b46235933ca59f115c98e52a386964cca83fc03720fd3e1e01f8f8686d308141b448cf897e233a465c4bf1195233625f88cc8a9312fc2a451378c8644da82bc47d20ad4a2e01f907e8e270a0c389528380d24b42935c07b2815497e28d925e87eb00f41fa524980da47ca175c04b05d50b8614582e0a25f01ec8974933809224ca88ec1cb22393e0e3278f8285db1b041764e0d873e3832917c4c528813df60298f7ca3ff0a5497351f780fa48ba8e9c05323fd46760e5846d101a1d3c39e862f0b021a7a8b7d375059544ee0f081e3015e450a89bc483102941ce12191f4a0af18fc983505188a212527c5c63527713e0e247811503f53bfe410863b0cb939a698d854e9ccf24a432e4e658c7218cc32e4e6383324ca2419c83303d90f268748817102618941e488c69cc307bc97481289cbf) (ReplayFast.packedGroup 6 0x2efc24f87df08b6021c681951f19865634a7082ad10de22b4aa8cdc91b8a5536240875d0611551e0418c42aa7f15b4095551f89124872a8ec479090235a290ec0e72439127ea848d030fbe116c750958d185e2efc07682ad08b202fca8e8dc71b6218d47c5849f10de21d445688a906121df4168551da8e221f443194e083d33a846178bbf055a11640f4886f29c107a687681e928e235a2376c6ed0fe5545e42e8980aa2b52941655509810e330aa80c26d212d3a8623f848118613a765e080bf19893a4674e8e9104da3a82a6fcbdd017e2d0aa6cc5650eda1a7c9f094cf8d861532a65d5211cfa3ef41348fec810f437404352d1a5a23f8aa55d5031b91466e1d49396810f445c3aa87df010e087c23182291c96206c749919aa68f2efc884c4530932235443195009d27340c5df8daf08e6114c0ad9508906721c424c46778c8220ca114c2b1065e0bc210ec72527bd021e0438e9304521d5410e422988c64e5c1d482b2843b3a4c043822908c60afc1bc910905f60cd421083bd10ee38d440683a90fba0e9c7008e150d5a00ec10e8887111643ec4a587350cee1c6c71c8315235e385ca25823a928325045cc5109a212445a433c86703854d0e31a94d8a21308a40438e9302320d6c3ef8d8b07f2118c725881b093a235443188d321da1e841d3842106d644242a982d7039a18ac7095109888211bc24682f7016e54445e08db120bb114ca674e938eaa3a4a62fcc5f1731410e9cb83a910193a4e88b8229010e3f6c15f837907520e9c7a58fa300761ab410e888b12963a4c3bc94ec9d273f6c15f867098bf0ea43ef8f4b1283056c6bd472f8e5e41749a18ea68e5f3a4c134826f2085021e1149109010e0cd4a7642b3a24a0ba44064087a21208a423182bf06f204641ad87790e96021c15981cd0e5e0dac22582d705aa1cfca558fee8e5f0464114910906b61d2c3bc82bf0ec63fbc9a38c551886317c27e94df0f421ea47f88fed18f61c6c3b086a10e5e1bec4a58940a68f08a408c910906b61d8c159808729be1ea49a38fe91cfa485409082e31dbd1d8ea8f8e0918a90ace0438119045244241ad874b0ef2118c15f8379056654547108fef0ec60dac22582d705aa52ae76f8fa5006e1ab410e888b129619c23b1c1190452442404382b32a2a118cab48c4f29962f340c39562810f0464114910906b61d2c3b194ab2a2a3fbc3bc82bf29be1e843d48ff11fd23fb438d86a10d961cbc4a4893f010d537631a845329b3056c0ec54ab891a315466f9589295552b61318fbc8ec70464114910906b6362ca8a846f057e537c40d849d11a643b4a88876284a34f7c0148251032a548a9cacc552ab2352a474c77511d20c8a8cdc2291b1544261148f119f9e1cfea8a8d8a8453118c1148343082e12bc20b834308c610fc220933b014908a663c82291e22121c158833127161cfc3a887272616209c208802f220a0b741b79109235e466c8d1510984523c4424382b10662442408c832522f601d4aba895ca717118ca6c4f119e2231e292ec4ad271d3c461148f11095a537a788c22908224e547888229295a386c9ca846312ba5474a6e87fd05ba010ca8b925c9e234e2c129807903e63c42a8ed39512ba5374113804105e55376114841102323d8c04d8f3728f952b69ca954c85bb118c1cb82dc9d273a4c1318e9aa853056c9d553958452118c2518e4a84534484114525d88c6089caa74229845231e212bc489096508a623181192ade08a40e6848924ba4d1c9ca836b04ae112caaa8fbd05aa557473e53959c1254729a3cf37295a01b422295750136089c02194dca4bb54fc114505b9b5e056c5df4e09880a359a114d56f0692118c08c925d10361294704836b0452554482d921505aa0b8c22594291b9d08a61b5846302320fbca9194ad04523884aa38e7d05ae046c76f4229aa9208a4a904e09aab608d412a9347272a4e2c12994590dc601e4704525d88c64974259556f8926564c244956eab2b1ba43bb5593892655bc92ec4852ad1416e82d925cab23209c052558f8c86120c1b583ef2a46530e3f1817d2985563641394d2ab172ef43ae8b72ab1312349c5825300f24c32ac3c111261956162778562ab071d343d7473b8e761c9434f5581846e340aabfc57910655306241864329824e0aaa2c4832a89548e1b583ec9e23359ca378c2f030e3c4216ec2dd089551f6abf947d19aa548c5f3547dab0201ac78d94cb01da51f45ff557f80da01ccabf558192ba313ca918bccaaff2574a658f1aaafb45f403990f2aaf7026caba804303c955e67dd8f1b06063f72abbc1cd03ee07caabac041013555ce08881f2a0b7118c82d518fa31e479c17a4229845249c2ab8c4ed22d155be23184af1b1555b6020809ca2d3192c2af505b84521adc1d94e579cae375a12bc36b04ae07341b58463032a52b48b4905b242938267048cd52ab3020c2028e7c9c135564704949501da30c43ae84051fe1382670494a9078a3cbaab4d5691acd55ae0359565013555a608c8405185e020c0c38e7d1ee201b48a594acaacf01ac04f9565801e045aab1cf711e3a01cc8a59546aab712cc40d955b2ac3556466a555b8232556c5f38083080a061c7b8933d1cf9556eaad84051f79557e2c3862eaabb09847d2555b846e55620c6c6410906415c0c694c0aab335945ff8d692aaf))) (q (ReplayFast.packedGroup 6 0x5324a7755ef88a20b32af6c00d02e554261b5802927be1b94a8455eb88ce522c40655e9a3161b12af3c467002a4f7c1da804f076553bea2295a8953b2a746b28c2d1b8e53bc014818d0eae36e4956832aabcb15f431755e3954a4ab2af0c023002a0392aefc467101a1f743eb947b064a091ca7955dd91d203940e8844aaaf7190c24181eca9a3119ca684e1180823842a17c483285d043e247957b021e01b40f950fd9c161a9c01890fcab6756cc73d8119171e56eca73533d8232061c0418f6f267a39eaaedc76306ba3f3aa4ed49d1b155766910919eabaf382463c55d5893243bca9555d38ee21592ae8d4730d3d573e15b80cd016957362388494aa4f192ca9355cb8316061c61255c98eae039c1935387a70e0c9aae3c6090af656fe26a85b2ab0343e440b5547856e02d2a9dc20b04120c92a84c24b26ba01cc1934c5fa55a317a9a4d349079d4c9e9c184830c864c9a362c3b10d8a08baa77cd651b8e30b4a9d952aa9cb53c434f54e18fd22062a3dc7730eea1a7aa0fc57b0c1213542d85109a1d244249f2c757270544263fd847b039243b4874942f0796039c46382ab06513a4e0ca818f00511c8608a8f830e4201e41914c5f864e4f941258028879711f43219137079607b25aac04900960eda474c445056e039402494e48e4323a41944367a3fa039400b82b711d24f920f4c08702320d9c1fc81e906d6104420983531c36119c5aa9397224a0ea405b872096ab119c08c808706ce07a4208841306a651ec4158b551dba52fc3a483a71fb63e8c164950896ab0d9c0f484110232021c209835328f620ac40d84672b7652fc73d87df18be30ecaa38b5521b618d40418c668e4320343938721089611bc6c58d0329de330a744ce871cf2098c73b41e9810e04640f48e9306b23a24a6a87a70aa53a2608c81e9010e3a4c1ac846706ce53543d390431d2604640f4808706b20d9ca6a87a10f4e206c05b8779283e0a2c14b829904ba119c1fc8379297e1f7c1d48e892a12340c5df951d22122504a70811f1ea13a2673b8e871d123a2c73886a70e3600ec396946d043555863a485529d270d9c0f4947b1056206c233956108ce52fc3ef8e9318bd55869cb947d875252faa3dc36728b73f8c8cd846729a62024a558c5ea83f56fc0f4c3670232105c0f4881b094612b441395a700fe51f4a2d947b1e6e507c7b1547baac25604a3d55a792ba31e2a3ec367095a128c20b811928b255d4ad3947c83d30d9c20b8467010e04648c6919b1a0607a4ae38c3b16aa02fcae48edcab8f340c0f481192b8e5726a698356ab8f046425a8e7b1dba1224a6f80ed2ad63c6a0f4c1192b76534c1ab84b51cf612240f48c3aa337466c9d651ed816647b25aac08316a9571676e84ad1de1570e66195c1817e2efaadfc42106cd56f60418c54ab7755d4020801701c930ee0418c3aab67020c62755a79e6e565e0369574a7534ea4adc54af88ca52ba675c86327710fc62a585b686cf33ac1b384650396021c9cb912527de058cacb836b091a4f6c88d844b0e4202c440682bd0fae1a5434580290fe206541f8559786ce4e5c9f795972b6620ac6758d8b293a3f3c3d0816303962a84327910b2b760444ad3959f0ac556ee32681110ac956de2c1862e82d311940b494e4ab6733ac1b38465039612249cb93ef2236058ca85c64f2216542a675cceb2b66021cacb95b7185d56e6228849aab6f3a8440d8dc928e243b446994f51b1533ae08c83672b66021cacb881b0396321c6828be719be120c228849b11a64c549f790ed21d233c4a178e5f2706039c67c8757277a13b427b8ceb013a021430095b5a11a3a12ad9d597010e209c6818cc32b330ab47509599185d56c611a83eca3d31f7c8f455af90fe56b643481bea90f4c5423281cb223a481ca438f0eab5718fc3f490570bea15e40c585c8ab531b1493283b0ab4f058c08881f4ab4b039c3ab8f3eab43192c709559b894a3c6aa88d5111b914bc6321848321da43a497846c587621b141da55979b92021cacd81192b42565c1ac95031fc5568e24683eeab43566c6c5559f80f60682a6cc5650ed253629a6c48d269950461b59410ab3b55bca38559b86ce119412b8c2f010e340cacb836708ca095c6618ea1055a56660768dc92aa222cca38559786ce1194a695593837e054c9cb55898766112c10782ab059955fe32085f52afd4de6076937928e155be4418434a9170ecc360948a837721fc43481baaa2b1c8422552e9a5d2048aa0ec8b128390d9e1b38bbea97f1d244064367838e119c1b38d032a12116405f82ad297e54541af836b2a3a231c30f93b910ea22a49b58727101955a68749136aac75294168555d846a0fba1e4c481115a0f22aadc073033552fe22c886f11460754a5f82caaa2b11641d983b5041e054ca8a81d4a97f054ca5f555980d6026aaaac5530a9a127e02691fc86cf2efc24f808706ce04641ac882b2a3f3f8ca87d4ab1b1548e6415880a86cf1f7c233849f06f2340ca849239017e11640e38daf1f160d9c6e454e1817e11640e38d8d1af60d9c9a152399a06039c6c5847328de48e4533c0bf293a543c88443bf893621c49a1436789021fec156886f10ea218c42e88ad118e218445488d506120c14102812305a20b2c3b0875f00b6098435680310436221c87d92b706ce0efc5338936893f) (q (ReplayFast.packedGroup 6 0x1feca7d88af2aa15076a0e8d0309023722a0ec489010e546440d93db29be34e469e8ccf1a621d74156953712fe193ca0e54df9a0610546e482ad017e11640e3808702321feca7d897b29be4ee430d93071b89537e4378875118e22a41bd82cb06fe537aa8cc489082a118425954fb88b2071c43188a5106a07549cec37f05953936121911e8873120c3218337090e090c20a8e4d273a220c40d8981096210e421d83ef29f60c929cec48b04860cdc20a8e4d1106260489b93830fc61d5c9ce4e4d882a0cdc2418643285e07b4073817d1c9a111483953b38ee24ecaa84d5ad10e551161fd8d68a36346c4a2254df9dbe3d348b0c04922c1532618d8358a3db0c7c8f654c590de21d446388a906f710cc1bd82caa3cb11f43f491e520ad52b61f18322a8b70dc422550658d7608c2185c30b25d53c1e783921320c9514e44f885ea87309bc85153fba1da43a497884451f014f8e2058d3aa47b1dc43d7515188ae18d40b081d8a0b711c424c4f8189064542788c04302e13a7623d93fa98770aac17a4a9d90c607624a0c0531f01231643988bb0719226645d887e881f44ac1c843679c1a112a128c0110032026a0f4c2f505e2012c827408788ce0d9c2079397010e0fe420883a9297e2a72043c08708ce103c0f4836709160dac0e5844b056e4e5c0b1926122364fbc128907304863c441f78899118a23a6a5f882a918b122c1b5824307de20ac3fe833b27c6542244cd39702c64fbc23393ad274e2a940bd80290dbe01b415242518232021c233840f03d20d9c245836b03964e5caf593a704a21cfc7e78fa506ba534c3d4915518761ccea568fec84a34e5c1b595eb274e119c24581cb08960adc0b1926122364fbc892938721ca206c8aa952304a230ec7d28fbd04c2565c73e4251aa460dac1f78aa527be00a412886df00da54845e6958f18f5103e1b3808702321ccc207841108260d744158467101246341d4905b1e95103e39981e906ce2504788882b03d20d9c08c808708ce0dac24588e9081e570c6f9440f88ce48f40f483671282090c1b58119010e122c474873305f6112c187840f010e07a41b389411e221dfc399824309163a74a55958f227e537a207c25d077a0de476f8edb1de23bac36a823b11322314a55840ea47b021c39981e906ce2504788848b06d6046423388e91dba1dfc41594ab1fc53c4619b90e492830464043873312820d7478849418232021c0f4846706ce0dac24588e921ca12ccaf587df0ffa25040e785551efa47241d8494186d657ac3ef84670916446c930844b22aa0c341f795232bd2004400695e70fde48f2474c8e901ca57740e894c891d3012c02483b08e6755842338119010e52fc3ef94d503d2578c1b388e9082656ec1d489412a1a0fe440d873309394e568088e85023e3c924a0c9412b7a39c2474c1e906ce021c08c95612bc6122c1b584672bc21d249ca833b2bba23a400995dea72b1cfc71094c8a70f119c8cd84b286cf07a489f8366a68f17447eb533d9ace43f66e487638fd236ea1b3c08706ce1d8c892837903d20beca4e95c31dbe3b74210828b04fe0a6414b825d1db23b6c77490fd1cd51dfe65180bf17311d8e1b3877f293a1d8c54e4c3b88ce0bec1cf93a70ffa45542258fa51fde3ef4186830f0d5a3c747f880610e361b5411e8895129257c43964a9d9056466c54e476386ce52743bf876303d20cec9cb846728fa3f3a533c11f1cf51dfe05b836708ce299c3bf882b10111dfe04387df1876206c3bf950d290a546c399c8d510c6416c3994c3b88ce202c2a581e906ce1d8ca4e80b714ce30ec1d383a905f6516c13f8299052e4cf47dc8f5d2036400c7e6902f1d1e00ec6ec88951c154cf605b8a6706ce543a61dc82b153b543c7fa4a6786ce527423394bf29a61f7c40d877f290a4d1a4aed56911a51dfe1b38d8a8ec70d9c23381e9010e04643b1877f03964e5c21095db1f9e534c3d48fed18f21e9c406839f274e4554a568fa48eff0d9c3b1808708ce0464add84212bb64e5473e94bf290a546461d87df14cd0d9e0438367224a1dfc20b895d153a206c25695c51986537cad9933d18f12a76233880892bb0d9c3bf87df07524494043905b2b863b423bfc367224a07a42438467010e12bc19b95d71986570476f436783d2578c243846706f2531420b836703964e5c9f7919b22360ea40b183a50732206c256880d08963f7c7d182b70d622a747ea854b0ada3f4401f928b11d620f410d81e902322574aba806b00de4e1c07991a286cf021ca62841708ce0464add8367101212b4ad34367810e07a424395e3298a105c3ef8dc507360ea43ee87d702321dfc25687fd28720d9a3bfc119010e56ecaf081e92bc6121c233880b096a152ca29877f20b63d72a29c30f28f6112c00994528eff1dfcab886130a7e151c27787108eff1c5c30c952d203a1dfc81055e3890e53be19f8e58a98b021ca7781e908ce121c25783372bae57ccaf5836f088a20349cb816316aa388488d95e31e3a04643a78fe9298a047ca3d8e7d003a55d2af9cb5508ce388488d81e9010e0464af094c923fa11141b7880d0e9e51eca6254ef83d2121c23384af066e575c710911b09660cfc3fe8dc51fde53bc9cb839f08960c3caf954efabae37143eb94ef2be73fc4af8c77d1fd153be04381192bc207a43ee947aa993) (ReplayFast.packedGroup 6 0x4649f1946b0f0a043c05b80bd017630bc0f284830c86054c1ca81bb117a06140bf88a1106e09cc13a889b0de6090244fccc307a604641ab8d0305b25662087c45f021e39da421c47d0c86061c0ddc1bb03d91e163c282cf114e22ac44f884304ea1e2c9ee47858f0a1e2413a945327b954461088fa290bb021c69d950f04462efcae18cc30422115c230880b0e4e0b3c455885d2a214e3676f92131f494d8e15688b487a709741e99363010e124c9bcd38d1a754d8e9bc84932a1e088c9689362abcf113c1c85363810e34ec9bc844f0926543c24e88d504464da439393ad0f9244949cb80b702a64d8c66142af855e02ec168556f91a656e2a98c44f08a2323aa8ac1991f05525636a86d9102534e643e81531a714de61e98d8b0446117ca6944b190fe230c258529788f6120c6b44cc1855a115441a42d988be0b623dfc74d284512c61b083ff2a610f4ea8a8d8b044656cc9d6936908da4de46608487066e12c41fc8dc9010e34ec0438cc30ff61c9c35e87c9039630bc0e4848307a61f843df844b0556359c1b08455252e231c05b88b703ca3a860a9839087a7359c1b08483030e54ac43f88c307a63e4487e4cc1a6f237246608d031d4230ba9bcc46d2bb93a869bc82ad198534e645c83909a030ffc1c84cc1810e34e46b283610ff6021c6608d01292a34e46168455055a3a84a1781c92add577e9cb93ef02ed54561118d8b1c1b4da49d6846d0396122412b9125272e12d420a8e0d066e0d0ca8a558f81ce563aa61c48b0486120c321907329860fbaaeec485082a12caaedc8a5106a0e04166555d90fa220441a88b106be557418255d78c9e072c88d911d2222542aaeac40928fe4b3a3e2c2210f8956c6235844aab03053c31755698d861f8261dc0b718754c16010801b022d46c6219835f2b620c128afce7d02423fa2725c3ff07a5311623c9304918b056422b81c7118a0e3430f8c44918b115c0ac88c5259d1f1607082ee8447088c6e4437d8f8a160c1bb437588d61d540f49116844731e4725837d010e088c1ba94ff22be46c46c58d3b08ee113c24c88d311aa218c5df832f056245446178229088655a28afd15f185d46c66c591b11acd55160a9838ca9cb120caea536d86e60fba8afc32f0486122caa24f81865e090c245875292d711dcac047638ec6359a1bad13f1c95091e1ba844a8447392c1be915f08ba4db440d8487044508a687690e91f01088e19782b104461d5488c822901c2033c6179545048a091c552820712d600a4225837528f65392ae2c17d1f0555463ab8810a9eb5794a3d541d87fe0e32725cdc9177e340ca0e837d010e3a84a7a95511a76115ca3890ed11a611ac725881b0936362aaa8d5512b7b1d2c413938eaaa33a842358e4b103654f46e254f5a83a30ba9a0c4852681538631f94e0a83b53d41be941d1b9207340438d8b1a763354a7f844f0936234c46a8863177e43a48a89550a9ff11aca7f55519ace36bc82b9550a83b340ca7a95bd103650746c5837d010e34ec24681cd08d6446c5df844f093623544319151091a547c6d755c189da1512adec37d2b6711ac7254bad82ba2eb2ad6c40910664b3aab9c20704120a82a7acc7922bf021c69d8bbf06fa53d41a1864f091207348be957d02b2021c7a581751f22457aa8fc1cd0c9e18bc88591170eaa15fc2d1855501c2033c7499572a3cb062c8f254f586fa0d0c244845d268151be3a4880486fb330c5df837d18f146c61fd8d3aa1e311c423b8d6886fb0df4878833b023202fc76e808722c23d2c0ac8d3aa1e343c48d8882a865b43b4874942f2706039c19650f198f22efc8d8837d21e2569ca8f50f1a1e246c41be946f0676543c7238dc91b1611dca7a88d510c63e2cab45597862a1592878c37d21e2565cad3c7492479565e8d8951f21e343c46e4538d8812362a878d46f06fa0cec12184592362021c9c68d1717ee34e423b8643103e43c424d80e711a643b487481ed226e4e0cac7c17d0fc61d5c88f538da36204641be833b017e021ca87938d1de10cb63ab832ca71b45840ac8f5ca3632efc63c837d010e34ec19b80bf090e118408c8edd271a46c40ac8f4aa71b121c230938caad330bc6b38daf031a55467c88dbaaa430cdc2439340aa3b0cdc24384612681537e393938ea8df44fc1be512ba25607529b6c48726d90df6661837d1a0522be4158fe286fb2efc457946f010e547469d941d055a0df4a6f8d8d10fa51c2a8ed41d010e2fdc1be8c0aa8df1184ac6946ea9f7121420a84b0a8df22bca378b4316e62ef41569379178151be457808728de2fdc69c8ccf055a34f49bcc47f26f151bea7d88af17ce3414a3780bf0906190c22c81ef10fa546e431951182b20752a7dc2ad115e3a84a6f887d2a2122be4578cc2a98b1d24aaa48af977e340ca8c88af283a362c1bec2ad29be235405f8459038e12541be94c50ff63722a6fc0bf10c653ec30f93b886fb02fc22c81c72772075430f837c91e710dc879437d87060df447982caa98b1154a62541d88e612046c648af915e330a90ec7bb0d1a1fca457c4612b1a22ba622c8bb119122be5df8489010e02fca0e8c45188631ec63b82ad0ff612043ae94fb115e4872a0ed41d29be3356a8e8cd508fa3412a6fd4df2a31487690e8308895312a40ea5519810e34eaa6fcd03017e122490e8dc9055a))))) (q (q (q (ReplayFast.packedGroup 6 0x1542afdd49f03c1042eafd846302161d2ca5f854d0aa61f74b01c04d09c1580605b95ff88a6076aafec20b05e1572e8088e85203a148cae555fb821657daafcc05d1f1951d6a8c9474abef119ca6294bf0e924f52afac6b70d760eca9fad3f50c062c5aaf9c7a30a9a1ae427055c388ce410a112c22500a20eda9e9d0ef2b71042e328810b27a61c34ae155e988a611445b24cf78bfe33da9e9d3d30f4e136caf455f1ab7232f2af4c10b27a613b43d3870d04ba13f43bc8f61203a408480f86cb0e361a8437d893f2ba3252439655cba03a3a1480f8fc51f5a1a8499680311e754f4e085870d2b31042e085865127a6570e2a294f3aae2184a9e9c6510f5255c496ac61315273d847eb4a89951217cc54951c59b8617cc6db4e4f8026005471ac4671bab4f7c4064d658bfe2812085c8272b861e9c08584db8a5215321e3c63b1c9d042e26280772b861e9c3d494f309da119c26d810b021a0c5c19a830d062647f471a83c68217119c3d380770ab213146fc83531baa4b540e6810b297635941d883b30f7a47126b2c7a90f4e3d84210904d091a359226dc4ef098a15340098467009a136c02993d306a60c5c186831329e238d4ae853d388ce01349e982f7056a4f7aa79c4652b861e9c27684ef0ab21314413939f101a00949ef94f30e4a0ad41a955c3ab321e8c93a854caabf0db4aaf55998e921eb2a03d275280e00cc7fd54078ef21e8c93a901f1ff61aaca03555f86de557a9cfc1cb263a4e7c406506d840e41b2ac5d1f72a46401c7429011204241f47735565939247bc4ff555b81aa00a24edc36d13b554ce36092e4aa5f11d424d51df8fb2477aa91c5f90c06366a399c7331f49426e007800d022d422e43181daa0db082414f504da03a3a14a3a82691f8938d671a8e391c5a38cc70b8dd71be61a8402d826921211006607840117a13a6678e8fe9023a3b7a08dce99209a3b9408d8e82a09b047408f8e6aa08b01c4022809e90f721ec0f64e999e463b3c0908e6e94cf3c6c5338fd485a718f416981ec9d2b523c24e863d08ea5262748ce99208a3a54131826f1d21411674c827104ce3a4274ace9504d2411274cce99209a097c1358e90a09b426c1308eae9d3341b482682651d31412e845904b04c609bc74f504b9d2e09a4825508ba1163b1c130909eaa33180c63153d388c6013402893d2a8eb3b9c80e901120423f1480f8e850d42016c8484d65839a118c88d80e11aca0b5a84bcfd528ea39ea74dd519212a425c1388e9aaa33546475382671d455466134826521454c2e9858d86aa2743b4a8954f58bfe180c6cb54e180e601d4a9154df84be3e8aa4bc46503960f1e88d83c70895523e2ff8c20a8a730a42f98c20a7c703640f153c1ab722f829c4c65f10f607ba200c40118014d8e2ff8d7ea6bf37f40f7534988fe500a985c5f31afd47be31e847527813d862fc85ff1b55371e31c91809acb0db40884cd58bf2361a63bc0db0aa530b6a7a85649033190c87690e9115a07b440c830702fa4d7a5dec48d1ca92d8623b84751861226623f8e5e87a30f449b7947087a30f4469d43fd8eba4e221e8cdc9177e37141fe934928a647bc44c80a52616340c6b3836107f21d7411b83d11b7654a47dd4899a3de37149a494711ca2228466184612626226468148b584223d821fecdc928a651c47289349068e0cf466a88a10ff631e41fe8b8f16c22dccac5845526c50ff6a38833d1a06514ca388e5126920d1c19e83fd18f2228466188998eba115c3fd8cd5055a22d46b343fd9b8e2ef463b8c2d1aca0ff444c53499a764d24a2993e2a8d7537c017534988c24d2424284b4a6cf09343ba8326a6932efca38834708ae0cf40ac91ef198611841088d03055a4e3c40487270f924d9c16651efa8a631e244cc36102b222648f78261108522661b0845702b254ac44c838ca3df120c0c39348a35f46bc36e91eea8a734ec6e4945328e24dbc1fc948f08c2525c1b0946b2a55525e7288c2ea91f10546b34e518c9e1224728547181762ca2a29d453014951ae43e88b9177e115c0ac83910f9220229a4d3492a553a863e48ea0a8a702ec1a68b28a8a30d8466053fb88960f5419153e3a7c631e29c9d5cb291d12c623d84b080474c14011869ea6f701acab2809ca3f72eb4aad43e7844254ca1bbc3e706ed43e6022809a9e0f0b946eac2e30aa52eb600f8019022d2a7e079855080473754011811686ef05343e1837692fb044c19343d188fa1fa4a70897d07a122f61088c549157084463c48a78eba310a450c1c703922d0a44fc2d91c1a0d5a42ed0f920ad201e327952e8f0b105c9bd477f8c9a525a379c46923f502ee05d8dc887a71204a9e8c2e817756cc05d438f80f2452a1b3c4891e6d09d6240947084e705645d6422387fa529a05ec64d247502ee05e83d30176046424994508377122c9fd4185a6ee484c087d1d30aa902f6a8c80bb021e362c66183d3010e31e410880bd016e44ca0bfd3930965043e05d83d3010e0464111817f07a6043c661417f86ba328c3bf82111e0d043e1118087042211847dc92fb26ee201a05ecef124263ee205dc08710ba34ec9b48727010e0f4c9d692fb0f92543c22f8c790396371466184550422227c24380bb1ace0d841fe838f117a22a416782cd016e0aac1b381e481770ef417d821108aa2a8c54f845f010e) (ReplayFast.packedGroup 6 0x1c143d65175a70645d433052078e7a1c92821c74f0fb6203215dc2bb0ac51e6624083c68abb042c2ae87990f4e570a3ccc10b08ca15743cc87a320851e6608584650aba56643cc9042856711ac159516f9042540a848c1cb240d38460998e1084af117c12b4de580763792826c45727e1412e08695469da71dcca784e9580623eaa72dc269255d13ae13492b280d301a42754e4f8906396a6eac45522dd35be32593ae940b190c9df485788c64cea384c4ff10ad08760398ed28217042c50288270aba0fe4085881b0ef2194438487a10f4e1ea41a783411ade0dac23394d1043a039c0828101025e393c6ea904d1c620f6412c844b0d165102727d4d129e6186210ec65129a2158c10e8df929d20e9c8488379209535be0858709069e209c210855c9527180c2ff8d6e8e13042c54987089c6b114ca7547098e12042c413813d01ce15741fc881b0e9253446eace9526c5359623a951303dd1c260858827027a157440d87090e9253446b2879d1c9e3f5a6b2cd6529a2104c07386510ef20de43d6876d0ed2156c66891a3209618642a084c31c6a26a431995649acb119c6b24709904e042c09f855d084237543d1870d0e125344ac54dd5904e042c09e855d0842119c3a487ad1dea0a8c6b2c3a7297d091e0e782469527041409e455d8aba042c502c34b26951576085881b15261d5c3cc879d0eda1da43d0846729a252ec0e5813d0aba3754104906d22363a6c2378a0f140a3594ad4c631268952ee549879929a2119c3d087690eda042cae0810101f604fc2a680d5098638d4a5d802520da05ccad455c1ab822a4a9a2c63b268a1972a3ac5d521552a4e54987a729a2042c1a0834f0f521de4a3a96030ac604bc2a9560386f219446fc821d09da151c7b08f7d209551d6a688341069e1de41bc86510c3251d42b181371bf253a4a6587dd2a324994825558bac061532a3ad4d10ca218641a0834f025e562ca659474ab17534432886191bf245a4a91958b203a3a141388fea9527042c549813f0e921eb4a68854d01aa1ae429584e0a963180c2ff8c5a952752c43a494d10abe192c54956199d6a145476356178bf232f2b08c45903b5545ea8b90d6ab831e84ae0560d8a9a130c71a560381aa1382ae0c13d021553ae41981daa99f544ca1754b1a99e393e3a4854d0aa61eb472786b92c05393e3d685350a990aa631d863d0c7230aa10ed4d12469042e15487a10216158c3d3821d0ca253442a68f3f0c1f14a430742a9843a042c32882a9262a48d4969861285530aa43cc87690eda119ca68854d1c9e130c26c85531c6a0084afb80e4a69303b49a4539f8c7618f456d50a188ea397a39dc07923e50aa615495988a8b03b4a5842a9843a042ca03852f0f461944a688618843b08741548335068a1e8408585631bf21ea43d385450ef20de4a65873b2a32572c2768f608e774134171904a8553151410e90a10f3a0aa40858a672b82299c39d8ae4a14308740858ef708c61e8ca7594068a8b08742a287a10216158c19a83451bf21ea43d3877906f2572ca7483a72122412a2a2c10b2c1a4e7c2a290a0ac1b042c2b1939fac224e7c850c799214208729cfd611043a1e643b4876d2c1a4e7c2a35611ac1a3bdc10e560d843a118c3d194ebabee1e7437087a3098a502c71a45458a8a501e3ce8562a72b192c2f350ab80f613ea6efc87b0cbd087610e9611021608746ef90ab1e7e548a855c10b272a3a14808960d29d5377e2b184ed215620ec53387a91bbd42ae9ca8e852022377c27e870d280d0876085821d0f4242acb0b8a672c11585e855821d0f421e74085901114ce3a14a75d01d0a462c72855c21d0ed21db43ce87990a8a155c855421da9d60872b0ac6031b4953ae08590919e7e3d8215dcf3f09f50876b06821d021640747428f251fd64044291811f04e2266458e8f251d0a0164808901d0ac61314ac284f10a8e1d24810846729d2407c9ef86a10e4a424415d8ee72bf653aab06c7a91fad57ce2ff8ae0843b0874a67c74929a1087610e879d299e15143cc8e4ea99f08742ab87690eda1e6472790ab88ce13b4a1d94bf0c5e533c3eb960c843b042c85587a70f5253a43ee821d0a9a580c2a9421da9d2119c2b184c52b0a151c82184d90aa6039401080b1043942ae08585630e9242ac3d6854d0aa60134af950ab8f5a14ac2a650a1ab96393a39dd0ab1d4a09c485042b58d3e0ad439d56138c76460ab08c79929a1583e34184faa9d3119c4065345a68a24a2a67c46729d1393e23387690eda52fc2a694cf1c9e1382b06c0250b0d53a6a74880cac171984afed17f093947b60a581728217042c3d091ed0f32118cafb855d0ed21db43b895fd0fba1f5ca7481cd004557f623194beabef081cafe539f88c6130ca5f83a72bfa4f7a8f6c10b0f325344b05810b0aba1e843b4876d0ab61dc43ce879923da2eb4982955508ce4c749cf95f70b0258328f6c46723da1574a088ef5054e3a6caaa8467263a4e5c9f795d7098e052c0f88a0b2b0d58362a084c309ae1a7a6ead31d098e3752b05c10b0f32119c82194c48217042cae5810b262a53128eac45b23a91b16325942486db00441b681670d8950c62329430ab8320ecae096098c062c724edc57f13b5581e73d8fd904d23eea8efc36f23bd50460e69410ab971d2ca68504ba096572ab02d09305c6)) (q (ReplayFast.packedGroup 6 0x209c3d7508b8c6e157a55ac48722612a662ff8a8c952f1974a018929090643b44fa4a91885e50924fac9f525de2a62541ca5d15761fa454b4a7ba12a098c8514a758206398a50dd45f2141241e22d890693d3590c82649df94de208455d49dd820658d2217d63d085d273623a95b893234eb42d6939692ef1c44b34478d88e6126a2dfc68f0d0e131400e801509862642217caaf0d1e1a543bb84c5085e191c2b0831b1c36442a217c9dd0d1e1a543bb878d0b7e17c43ab8aa5085e2aea4add3f10cc110be2b78119103a18ecb3991750986153c05b854d0e4e262c4ef89cd12b622944bb842f084a0b424efc4c30a9a1c9c3c949dd8d1e1a543bb85bf0eae27724d0c81d134127764ce878d0be2131426181070ac2153c32380d9154a2aec4f789c1103a120c3199344936b422c49549a189064d124c8c71128c9262e26180e30a9d1e36262864f022a15822dfd195154a1a5434784c509861ddc89f899124861e3440d9647272e11b4325853f249259bc55a85bf13424c4c53a48118662429a3c6c7570d2a1a3c3bb8991248644fc8ca8aa5098a130c29f853d0a9a153c378872701b2591c9cb86370c9649243c696390b7e20449c187e313d2277c2de856f202116fe8ca8aa5098a2ad454c856f200a40442df8f748f1b25fc420898b136a2ad43c689a0931727a43c6898a936b26044418483136a397c54849b592fe21043c749918d2a1a3c3bb913f232a2a942808757098659d45418a7b13ba26d440e8483270618cc8bb897b1322218c2a78fb5016e584450d56758d1e1a1c26284c30a7e14f4b11967389865784b38c7550a99578626195e10a9d59be40e8aaeacdb117c257566b85363f52b34c4c509861502b18c47508a6126a877d0a121de4ffab17d62f098a130c7fc96312009599e22990c8a17f49c48d149978c66114c85f49919322265c2b58a7a932315bc2b4899090cf4d0c0ad8866accb0844003517fa2fe1262b31c86326853b360ae8eccacc311fca5d565f882212cab2ec5f9152d596e9d687a71019596623694d2a66b11ac99a565784224152b2ad1511222165ab29c4c301b2153ab28c0d928611dbe3a5876eac9f0d3420b80a483cb03640f249078822241a1dac45b0769131e26184c70fbe16dab26c5051d0d592e41580ba9f6b130c3aa8fb4ac93130c26385b2ac8f072c885487190e207621dac36b08220ed2b22c36b082212141f65643923219820f5c0e703d559062409344ac7f3a3c1308fcca047408c7f583851f5907eeaa49546824b05f40d381fb01ce0492b1ec4c3274558ee14a8230ac73262c9c189a0a25b0cc489652438a022a028dbc603154942ee2449242a14f121c8db459186a20292280c591214e131428085132009429e26284c30b223fe42838ff68b23164426196392c7642ec14d90a6ac7713148035639898a58e480350a7a15213fc853563989fa1a3c3438715098642eeb1c90bb0a064342b1cc50909fe4302863c9550f9d29d64118a748b2316448634ec5807e3b12b1bc4c3098e16c253ac81d14e9431e26284c3218e3ad475d84ff1d81431e26284c3218e142c28b90b6a18f131426190bb0a0a431a6efc63d08f6377ab1ac48f21e550963239424ac67191c31756318a06404ab17c4c5098658bc7fb85091ff958be27f851520113ae60ad8f529d631a3c343870e8b23164426284c31d723ac42838eb29d73144c2808eb88b23146c2c8562d8406081441a5049866a4122b15c33d21c958a6439890f0b29589e22d84b4a16b42d432e562588ee1262b11c0990e2142d631d86391531164626284c30a42143c85a4023a58e008a269c59109a527664ec85150ae14b5e1ec92d6ac4301bc94f561f80b2047c291808aac3b1e1c63055998d4e1bea7b9c6ab2b311436286901d2022142480346599e4a3c8c32c8f308b7b16f47b985c1201916f62df85bd1ef146b60a191ac8a1b5874809850d2009587628f85072011586e23084aeac0713fc471c8e3251524ee29c86b9127557b601f84d0a367014c91793f88997132c89c893f12ad4646134805b1bb9449e8d991272321570e031811d1209570603192b0ab3300e42674001927e24f489c91a5000142160279084a4df099493747318e361dec398519980664662934c6a50a3a49a20c0c18110614bce97991cc82f3014c0bc46a9805a048404544cb8d52162c265558d8d4a140c90154ad8dba1ba415144e9851e4e02000c4ff0d5613a400084cea8c71df438d82c90e614b7625692dc9bbb1b446ee51ab9d1209bc1348fa0a1a7010ca3150cf888a52b2864c15b2a124d0a862c75d22ed42fe23a863d23053b360c3918707fe56ba762c6b3235537b612f8dec8fa301b494f46798cf21f4275fcebf1d8a433c28590d29d8b143c29090c89d7f3b3476285071d7d42e685f90c92172144c86750bfa17e431427f90d2a17f138c28390beaa0703642a854b9aa062532532ca0729722992ac5c06b0139520e1479482a86b00c4a1a556585c63df2a41c2e32905473636d91cca17f42fc28090c8aa8f3e947de82611cf9544ea4d90d6aa07456426951aba356134aa79c0192bd953c6318863927564b1432d477f89121dfaa75c18708f60b4aa5dd2cf24c6397aa20c36123c94fc63c98841125d4efe3198acaa69745fc330533b839a3e42959c4612b194abe1088faa8e0b) (q (ReplayFast.packedGroup 6 0x4b4947540d9efa54cc2a853f9a8fe4ee2372c64908da07840f193ef257e45f4057801482f71b94405871f02f54fc62118fcea7db0564204947f03a9258601d913911122584af6458d8d661634af653e18e3e1b9c34f53dfa0323cbc08f8e8ca79718c432e52c98c864b229adc4d901be153a9abc0b70e4e154a964c48321da43a4a17881701ce1d5c97c487b8c7a21ec32d50f58dd20c5496b8254802b005487a477f802a1dfa95ec0152bf50ad600a82b4a55b0054a4b5299802a527a616c01518593a4e00a8e92a5230054ac34c5f802a317a921c01528f5487e00a94d8a3b70054a4351c7802a4d5a8dec0152559044600a811089f3005427c4109802a04222bac0150ae946de00a9492a277005489d519d802a50328c2c01523391dae00a876aa30700549f65175802a4f828a7c01527bd450e00a9142818f0054063421d802a08728a2c01523b544c600a91c6a22300548c2417b802a05ea34fc0150d3d00a600a8028a1df145c9454f3b8da2016c353826b006243bc95b83ff1e764a82877c6d10d4e09ac8a750d58f4a4af2869c05b09d62a92862c0710a5a13ec7c885ec8cf31a8c33c92b8a117047c8dc4fe78baa14a47dac5ab0c293bfe027827c9daf01e40f883e92291377613b93f89b070114b1d4d7b80de0a0494f4ceb828e010c4764c6f8f022762633c3fb20b5312620194e4851301bc144929e957741fc8de86a8955f0a0482c4aa580b650d254cc31328652a5e18180611bb92a460999250951b330446a4a6f8086467a52ec14b222210dc0f04a4f88ea114c319949b03b5290e20490ee9477056c0eb45a58aa616942a74a298ade460a17ac01505ea0bc405791449433386c22549ef89ea4ef24efc0a925310b3e10882ce93830054064955a81a3005406892c8933b00548698029018a05c24c5cc49081231624bbc54b2ad2203243bc87718ce17e463248778bfe17d4637442fa61610ba347c0150d825032263c033282a022a008c011243d10be6bd85f51b05009e0ff86b3007e4d6a00ec36b25e1005600e80151522277c5524015802a2a445524015802a270401386512cba591c3268cea850f15bcb054027803a29bc55d8015050e27044ce81cb004e2a343188eff125224d487688dd085e113c2288a4f1452435452e8877147609d454b89ee885f009c546863108ee18ec8c04027850e267400a89c108ee1a3c4c58a4f089e126446d88d10cc215bcb1e8aae802b074c4bb8015098e10ba00ac5f1004e0054b2496370fbe05c2263ca9912ee0074319892b10c64ee42638a19209a290c540c75529a1131e319892b10c624d446e897708a607640a9849d098e262a262c82b2b6510be319842f098a2a0254cc287133925de4bb815b151925de4bb8a990c6610bc26290d710c624ac540d08b0cb925de00e8a6e8f6315bc33047099dae24aa362c2b106660ca2347c16d098d1a1e22784090931140632689dc850f0a1c54082871522140430b842f0d89130e2299624850f2a4400e82872c7a20aa143caa5098600744ef8287085e13142b19571026259743d8853b204d130e00e8aa513be0a1c04c842f0d1e1a1c388903b205e2abc3c0901a850f00745488aa513be131426182872006403c74787091522046427e84c5098625dc2a047098066017408c87790e12406a143c28715223ed44c5801d154a15744154fb5803a2a944ef8119098a130c7f28fe71cfa3fd4019805d10561de43848fe8931700745378409149d25de00e8aa513be10bc3478687098a130c41587112076400c8078e8f04ba3ed2143c01d085e0a1c2118977131650942ae8aa4931710bcab8801d050e108c26184c50a7e10bca12918d0c2525de143868f0d0e25da143c98b050e59a24c5d66904ba13f408c842f098a130c14c829313163efc73c8fc11f923ed6019941293173e8c73d84c50062499c7e945c381ce55e22dfc5c31fa500762df8fb5003916fe2df899c8d3b207486245bf8d3a00744c585bea217120c85ace5f1d6317e49e5469d8912073434e8027002a542a727c481266d2a0e40e8eb08b7f2a445528a83003a2abc4e089ef0ade18cc55d85bf1c9e120c8628a3a93eb12144fa50a3882245927c2c63b260d3ac624090c48ea7121c19887529bef3f2c81c83031e5d33ae55291b72cba17fc55d89ef15024eec5464a97885e13149634a83803a0d24217874b214529ee22c934293eb104483c49c78906397a4d3d63f1f711b4e675892a8d334a4453d825f2a0105fe7758fb3059240c2052c17f01491a560e487fb090656722dfcaaf103a2aea00eca29003a4acc557401d95222a9400e856f0b7e594c4ce45bf9bee3ac4af080b7085e131426185bf214e14fa2dfca91154a10bc26285f10abe55c496385630c6e039c2df8633138116fe2df9611138e269c40e8a968b7f21bc43190ed125627d440e90b4803b1de4758842f0d2a1a3c34384c50d32007436995e10b7e404454180238046158a541c68f004e1a6424383372a3a439c3f995df2032182454146d3823237dc75884fd085e1a1c262801509863fe480290170da6442c7d5822f04ba02647c28e82a2174a2c47091a524f23c8c0978fd4803b1de434384c31bee3ac434784c50be214f429f801d2c46578200ec4c3098a17c429f853d003a594cb3595749d632a049598eb12c5d429e0968562a147) (ReplayFast.packedGroup 6 0x72c23684a72c76446a011c20704120a9414f81190d221a2400d820d0e1e0cec3cf802307de123498282ba8047046434b86910d121a6c9528022875b143c2838e82800b0e2c1bf8e4b077a26dc1d68485091a122c00244d1802600840f080e4800b0464982843709a2001451789750cb255cc1ac85af2745196627e825d0d2e1a44104865892eb08241038974945f046450985e38026006c04e400582324c1421b84d1000a1a24009801b0d361f842f1809d142704641048013040e008414f82a506b21e943d4811b26d203922f1c1190412081c2f18975853e0a9438683588bc713f408c930504ba1a5c34882090bc6196614d870d0a661ddc7dd8f1b1fba25d47e945e3823213f4982843704ba0824ab983590e92534c41280870bc6284c32c8fc52c86523a509ca131e49196627e8659203a284eafd8f608cb30184353823e8bc708241038fa51f423ebc78b8fb100c2178a002c43704ba046434b86910d12082400d869b040e16b43f083790cb246d494784fd0a7614c4ab983590ef2534c49188250c2616ec0028fa125e63ea2002c00525e6284c79040059f8e3efc7e08fc31f921a9c00287c094274bcc7fb900b20121acc54b465982320824103829f054a284c1ac87a91015134608c930500260834103802107624e5c0728ed91dbe3b3c76883830cb10eb64db838b06fe097472581190d120824009820b0d3608341038021077a0fbc1f689d101ca3b6476d8df31dbe4ad42c483ad0b5a16a47688ee11daa1acc5608887111e43ec8ac925b09a23b8c27e92a4875b392c08c8013004226dc4e880e51be6082c1c5820d04120fb42258edf1dce0eb40db8ed0875b0eb490549d18396082c106846d089526de7ef8119002600847258eed01ca129c71e846d223652fcb1d465993a203b451745578706292a1c5c9b70232004c01083bd1c960dfc2098415071603940e5801b004a11b4aef911b091a122c9828557013a19647c8801b0d2213ec53382990a1a29f2509c1190e920d645334659a72e004c012924b1425155e08c9305002600840728a130232004c01080e5272e169c012924b260a072c8ca855705320a74533455789aa006c2a3896f09aa082429e854d0c5e1d243fe85571472592c2e18658942711b408c86970d220824a5f8f2d06b21ddc2e18a38936f04640098021077a392c1bf8413082a0e2c07281cb0d2e1a443e4846d275a52fc88d848d091620ac4b0d3050eee4be21c5d125040e3b64009802502e23b4401d89fb0716082476d82071db2097476e8299052e3ba473586a70da2016ca15438b84123b6c1038ed904ba08541c5815902ba3bb44db8edd05320a5c7748e6b0da2016c0da8085256e3b9c44a85a912c23b824fdca1302b226aa1bfce4b02320824009801b040e00841bf89f71c3a039476c89fb1db5387608c8e4b06fe38744fb80130416006c01084a72c6a0d4c24592ad2c6d38764fb82090026006c10380211c3a039479c87332a8e3f3c2538f3521aa153279cc9f70412006c10395752a910dfe505837f1c96387479c94df1f9d3ce6104801b040e3ce437595489e73082400d82070dd6551a70ec209040e3b6476d825f1dbd0dfe72581190412004c00d820706fe3b6476d8a0b13f7098c1308ee91cd63ce479a8ee31dc2580c772437f8232004c01080e508da0464009802101ca129c0e586910d121a6c106837f2c6a27ec1a9437f83960dfc34886890d3608344fc89fb891615d2253c1cb2c710dfe72581190026082c106802105f6129c07281cb06fe121422f844a86ff046400980211c960bec25380e503960ab41fc820b041a0d4cb1a8e191c3a27fc228847320a2234c87688c706fe112c2468a0f04ea27221bfc2071f4607742328f4b06fe27ea253cdf31dba129c1a9564381da28e2b1fcfdb2c7b0b247d1563b89160d62b1cc48508be446a253c485094e446ab1bc25d084558d61048fbb040e3e8c12e80130036098404d8e7aa9bf082410394df1f75392e05b91251c9558be4fb80bf1351392e4de80bf144d1a3e1b08e4a8653122c1588329039611a4225837106e61a3c06580dd005158961219164936b10944da5623865246741914b19810e2c62b05c2a10d3227daafdc64b09da15826fecdfd03d9508e3aa9422abdb192433552078572481aaf0c3391fc556be2fb959d8ad61982ac3c1890bf20b4aabfc105261955e6247810303e5549ea93856302fa1d5ca605569813a39f2873c487066e439aab1d3c90251556e2fc865caa67193c879957d2275547631c93caaa0308447d654e58bf23992a6cc63d0a894f0e05f956327b1168e82181cd0c9e18bc2be85650ac253649f085a3101905ae236816b278553662b2856127c21532a4fc4892bad525e4108686a8674eaca198e5ea8bf2084a2f549389da4e52962d2c50b2d1a3e158868e8d8b0ac436283330d1f0c8c88c868f05dd043615880cb021a02d2435c1c310d61262a43d0ed0cc551ee23a9465ab5e07b2a2fc477078d50f631a81612ca950d60c4957ea867243c43f54258a2e2aea84cc3dd28b10f161e283c121310f0e7ce83c31f29265605d8994a20350f41d14f6d8d9e1a9428186f692e700e426845e384ce1a844b99101047e3db47db83bd00da051c6f780690bc63ea2a02c0330a2e016ca024015815e012400a5415a1e610dc0f1541380d6)))) (q (q (ReplayFast.packedGroup 6 0xd62010c2f7227e049c173802129ce26f44d1810b004226545278986932b268c085820b040e02dc05f8995132f114c23a863d132e126c08e94989347049c5354995a12a272a4c3c9e5134627c4283c56f0c66114c4b0441b8ade3f5217bc10b0232049c0108ecf05ee56cca2b42f785ce049c010882a82170b9c55040218216081c0118119002600840729560804711ac011410b824e0b9c08c82090026082c106802105ee0734ab080e50a0e261c235874b1426445c22587a1091a042c51a808714a6281c532841b294d042e0e686910d121a6c2a6864f258e45ac862810b0fc10bde08c82f72ac2261e009802101ca0d1450942f782324c14009802105ee0394283846b14261e8495642f782324c1409382f706a651e217bc20b040e11ac3a582f6824f4acc4c389d1090e28e41738975130e27444ca9125016e26b4a6c80ed11022184093856f155526b634b8691090e1ddc4f889e50eba20747ee84a52075265608c8487260a1a5c34887770d121a6c51a89e1132a2a6c55380ed094a1d747a04987930e26b411b83370232004c01080e508c2121c88d86910d1208241038e151be658bc388944a935b121c1988a2e930f25d417381190d2e1a44344869b130e28d44f08995153611fc40d9114930f25d417381190d2e1a443bb898712ea551c23794df0d2e1a443bb8119260a5364076887d1e56218c4d693d92b363cc4aa4881d2b6628b2aa4d5b31449537e51e8a37103a537aaa3c97502324c1423086970d22082488d8777147254d670b8dfb060638e2727c63b1c9d544e2299512a9cf206c76780baa6331144a6d52ad8e921534a6982e70d221a2400d869b0576158c9f485ed12ee15740434ecfa55a3b3c53452ad9046207453852a588da596a4b0c47712c14a4e31990da9dab0834103929292c32084b0942e785ce11b4956896105ce2744952848f0916296498c8ab713d6127446990ed1da94a96952896105ce2744237931929bf2aac4f58ab72a7a28e2a3dc60b23294a9617392a5147150ae96488d292c329ac173846d13a2046434b869112ea121c9568960a7db119ca2153a388ee11cc51e51c38c6a4362880c59d23850e2e24583f685cf26f40d188292202082c10382e7071642562359094871700940098171000a10741c58edf1e9a02fc4fd42e788ce004c012820d040e154c8ca854f0ffa0b9c1dc534b88a64fb24bac1cd12e94c6655b881f1555440608c8013004203943aa911714261a24009801b004a1a6c32391950a9a16a4270860b0a52161c880862ea54b0bec08c86970d2227442368489255a1ddc9528fdd21ba0d62956c82529a54a96555926f8eba2ada34ec56f0d394456a9e8aa6951f15bc2b2864b151d261e00d8021022e08244e789e5130e27842b78f231f860c0c80b50d5a9b203b488a49c3886e082c10390d501b60bda4ddd031202e1e1c81549ad935a26ec3ae89c2a3eb08241038fc91f66098c81550d585d2435434b869112461a4422186890ac604dc862854ea3571d74a6050d5886e04bc852c20b040e42563aa82f6a0a3009434d854f0c8e4654317855f0b3a172c2c34a59880629627e0c57928793ec620996249f53071c46988d5118e218c16096109f2f234c87690e91dd926be3f98fe0931b004c01080e5135e2634a738a1493a711c423989d31be228c27cac56926953ce64108ab69e4318f48c3483388a620cca6e4eeda85e57249c149d388ea11c44e94df18412082c2478df09dcf18ec40b4ee38ff60ab43ae83c89d9f20845584a3f817e07521e2c5ff27950f0e4118aaa87170e2c51f840914a108de50c84851dc63b3c2438489003600941e184170336082450589eb147208dc0c38f9487871a6c50c84850d221fcc771848904123b9c77683c507863e5a1e2c3cd078a4252776d0a5078a3e72773c01b004a066a771ca19090a2962767ca191d9e12244f54ecf9d9e28642428a5f030e009400d848903363dba767ca191d9e121c51c4ecf9dc628642428a59143211bc52581c91d9d3b8e50c887d090a3b56a958a589d9f1fec1b08cc1144d3ae60c38f7a9d1316743174a19841608342308a189cd70824103960a9c97097470ec6910d121c426f8c10306452a5e28a8f0a94fb039484b4a2f8416083422e8a1894271d5423595f692eb12244ba49b78bfe3ae24bac46122351dbe104801b004a08340ce95a3034119668d58e891f8e09847d745e388ea11dc4f845e18c820624a3d45dd810a54d22e9c5770b29141e00980212b660392268c8351be1129e22b95ac87170ffc2018a4086ff18cc5224023866a1dba002c20d040e0e2c00287c90046119c1d94023949600143e4838b1c9604640098025040e00841bc837f094e039401185070ba610dc268817709aa4c622e9c209041a0fbc1f685dd0bc24c72283c20900260094106860902ee134421b83ef0bae0fb2011c119040e392c1c58005094e008c010801301ca4e5c010801301ca072c0ee85072492143e246911a8a0f1a44104869b0fe20fca253ced9070a3b7a1bfc0230232178a011c38b06fe0464104820d00460fb48fa8485091a4c145094023840e0dfc104838b054a001412e8e4b00360ef40118ed91db63b7c73586b1070a00c410d888721f6496c9378ee31dde174c0dc8ee6804704641bf838b040e0824152829f0026008407280230e1a) (q (ReplayFast.packedGroup 6 0x314c5a689911fad008608c863300421e3c27587790ade1f1c5a68b531d6242823e3d0dd06ba3f52275c78f004218c42758c6b21ba4c543e38c5718e230f4623845114851f1e98a939708da52fc211898b0b5a3fac2fc8c728f1f18cc318861b0f8e1e3c5a888a316ad1e3e0e58f910f1e31a23e3c6330c6215bc3e381cb1f2231aa3e3cb511c5a3e42010c877256618c43e38c690ade18cc5a881cb0042186c325862f0b0631b4241953d1882265407391bd1cc202149ad8c5a932b1f1c31888770c9631b49598c690c662d442b781cb023257eca588c5b0146198404289292b6a281243bd2b30c621f1c634856f0ca2319443b81890cc224a4876957b18d91f1e3198b5903964acc7c88c7d0ade31cc8858c8086e70dcc3e349858ad615bc63049598fc645e246bc57b0c12524a451d3eb0c66192c7c8931b169e15ac716488b83963e423dfc46d222e1d5407186f3246e4dd23c7d2b318a631b43c790dd18711e3e23a95b908a2234ca6d90ed188250bc073872b8c96574a2efc1bb11a513ae3198b5889230ac43df446fa2fe197218bc46b0eaa4cc2162c46b092107f606d94f682ff3e5c9ff41458d2e1a441e691cf028a097470e91f4828b042c1e682f72076270c18b8e8b02663bac0988f2b0152081c7d98037132a018445184eb1c7638dc010846f086e07f410689a302fe1ff481b85df058a235c24d88c711aa25643db838110c6222c446888f10a6255406087d30c6a07640a981450772261441b45df806e1e3a0bfc20702fe28944fb829b13750c5e17b903b040e3ecc08583cd132a008421b8691062e177c46b80b7224a042c1e682f7132a081c7d9903b13860c5c13089a309d638ec71b846f0e550c5e1038fb300620f3417b899504c240ec451810b00423cac0978eeb0156042c1e68f2b025e449418b84eb115a0bdc81d89c31c7638dc34c846f061228cc395c72b12ea231a055c2c101561e3e8cb91a08e57081c7d98031079a0bdc4ca82612076228c27588ad0216270c23784370866109c24d88d910821cac7958309062e04bc51b8a111dd60b244ac878f110e43ec705472b840e3ecc17b903b0216008434889ab0bbf3bac80b803104c2228c3959405101a40c47ff89ad205626ec291961f0bbe4cb24d6d08324da13f4933900a9357039c03f93a50215228e35686b1114640c24d1c2c105fa27dc19c8a1092b3086410d90310702228e3fe90368e5704cc2a58e8b1ffe0984a0244eb82160bdc81d89c3040e3ecc4ca8699004211bc21b869110de228c4698959134626ac24d8a69142e13ac393872b059205fc09993e3202e26ec74589b3101a0984a02961121063ffc31a84d514c113ae71d8e37040e3ecc81d802120621e3c16887930ffa098c05b8037206e27fc4d68ff1052e3a2c09b805b0a46039c275808a935b083410383f9070a0ecc52049ab8d32042c4d58a1708b24f8c4d949ab82164f8c4ba49a392b2234c214849b14d2285c15682c314661e3c19c826313fd265634b869104123f344918fc892eb114422989aa91af1a6453543cd93321a6408586970d220f346f88777020a4be441545c38d6650121e6c69914d608247dd897505ee042c2e183cd07f2235c4d1899513f1268e104848b020e0c9c3ab89a313fa283c1e094c091af0fe44ca89c8879b0bdc2e182091f7625d4237810b0042127446990e9079a273c4f88107292a3c6c0309226879b0bdc24e88d710d2234c87490ed1f9e170c1048fbb12ea042c348869b135a46542f889cb09160f344d749cb9faa28dc4fc8a3d285e4e0c0738781027a0a747ec43cd8412122c0838eed027a297c03f83cd038126b64cc86991055170e17d897505ee042c34b869104121ddc2e18fdd24de27945588a09299e268e1fc899493330bdc7f14975840e082412e8e1d23451a6634886890412081c4ba899904ba1c444d184a509461a624d1c69112ea1a244cc825d0e221184104820b041a081c2258a19095a5154719499988c2042c34b8691041608344cc844b14320cf41a68777141227e4507875d1c7126664ba8461094a08dc3aa95f6932b1a44344957320da0264387497588c20bdc105820d12ea391c225497585ee082410389751f9a3ee412f8fe309423fd24bac10b12ea0bdc99784850d2e1a443bb8999207626543ae8a0f069a3f8a4cac01b004a273c4ca8a30933312144ba82f7003600944f28a57132b066c75c42f795560bdc40e8ab685ef4e6c55042e7a7c6042a093d0df2709042e4cc80218216206c010846d024e0b9ca6994e68217049c53582f70215261e1fd83612bcd12463a595f685ef00844e89125130e079c17b939708da049c86e874929a652fc0028491132a1e8418b92ac932b1dc496f854d24b2422426a8fd72ae22a224c3cab705ee0084236898729a61d24a5f90dd13a211bc9cb869b0c7626543ab87a10f3a205c2a6898324e62374adc8e6a932b00844e8812721ba0014248874903961a2400980250d36193c2a692c70c5e4c6c27084ed0b0d261e01089d1091e27aa17bc02121ba261c01081cb000a0bdc4e58a15144a15bc516818d14423e4450e8631030e377a17bc005130e00844e8846f024e0464adc88d321da268c7f1901b05ee0c5c18c856f151e26544f249a3824e0b9c41549959d3a295a4c3c02113a2049c1738119091e4ed417bcfe325a2) (ReplayFast.packedGroup 6 0x1a9c7ad8e9d207a25a46f24e9d834240b41318f5b007635c436185a909c214a480c900d013e31b47974e8b9eb600ec6b88fe1008e14dc919829724624b340508a91140640f47978f7900ae3bbc6f280a9235939ae7f081a1205a39847468047052e0d2a730c1a1188240b201acfe1034240b4029828b006a0d2c72dcc411d190d2e27e80a103e301c480c8509201900d60298fe105164e04363822f1ae20684816803504d23a3429b8c7724a100d67f080530d8e0a2c1178e41046251749c090331eca3bbc894903d1ae206848168f5b006a3a3429b92510696587480c40358d46016c01a86fd047e24f44a183bd21f6213411e808b22ae0bec0d381191e5e3de40f891fa9c6f1b443658fcb207201f46f6c27f24ad377e81990191bb71e2c3fe90409ae33d6c8128d71036a3a326b8d0251ae23edc6f6900d034240b43678ddb0d4e3f847ad8ddf1c6e23d44a186fd0dee098c7e593211cb340e471dc781203138de0d0902d0d9e011c7f08bc91ef23d8c0988e05a03228447974ddf84ba0a5c6ef4deda04a35c47db8ddb1fc206848168f5b1bc6097414082971f963d1c7f94de3808e14b46f0c0710141377e7a28ff29bb706848168d838a3e40626b8cfe11c1e1b1c1468f650aa533ae8e88fca9883148c80c42c79f2247da0d0cfe103421ae47208c410a6a0b1c7468e03261d0b1e0d08c41058e33ac988907499d71ae48334c6d8a16422a620c1a118823a34623ce411c061ae429c930e9883409452fc1b51eb506867ad81a100e601ac51ecf79034e3a320d0c1a11f6e014c7f0828f2702520c2a941a19eb606847e5850fa4f63f820d0cfe105863a341308a5f201a14ac2ad9039203206840978eef147a40cc83d82990a1e3fca52fc03b203224ce36d8fe105863a3413081a10a164aa2464c1a91ef1068604f902d1fc20b0c74681a1058f0a641638ff290b32164806450f9fc20b0c1638e8c8943176c31742c7837206cc81292591eb506867f0809f205a0b0c746826100b60b1c250852b0a6a403481281af1ef223247ad8051028e06842dd92f3239a0ef447b9149109e07c432686a90bca3bbc2bd89332bae05ca0d0cfe1013e40b41618e8d04c2128429a9025035e3de416388c91eb6051c02d8e411882211c3548eef14be24cc8f9850f034131067f0809f205a0b0c74684a10a564034163885891933f8404f902d05863a340da90248943027c8168fe105863a3413082c70d72390456f8a0102423bbc02680af09c200a42bf862f0c9648a48068859110e297c81292590b523d6c6f2903c858f1ae42858521201a419c81242c380d604c414d8f34813f3f846238eef009a04bc2a590330f0e0b0c746806b058e13f404f8297233e504c62d8ff2858f01ac7f0812f009a098c36886a70df624f442c8c4120190b0e6238eef1fc204bc2a590330f0e098c36886a701ce38fc7208e4300b600c42918f3b265a46447f9893f127a0bec44490fb1242086c95b82c705860d8423c88c9106a396c46188d51bc21a3c24a900d02fa06bc0c5807703ee40942508529211a35c2623c0e71c7e390c6238e8d00b6148c0908c5f9bc6434a623c2630da21a9c7f0806b0262011c623900d0a12317c29b902512da3fcc6f68f451ef23d6c0a3806898bf011c04e4c5b9ef2314e0d48f5a988f011c7f0813100d63106296809c987b156c7974c399dde152c8194b4f8a2e406255bc4ff20312ac62849018954f44e494549498d961e0412e851525fe24fc89c86a5152e4a2c0198fb71d1a1cc61468fe08a7b09c47464001a64240e43658ff304da3edc70790330ef614f429b85312002403480c80011ed914f61368fb71c1e40cc27e932120720a042658f7d1c0a0afc49f89490e61132e81286f12002132c29e4a9b80de011483044cb89fa406454d8fcb0da2098c1338fb71fe6383c25b9033099640f254dc0710d4a097499090390f021b2c4ec86eb1ddd2a3e1368fb695133d6c675893e94d34a2c7f088e524f6240c9ef857294cb2aec0d98eef14c300547ad4a5f836a06bc7ad80151ef1295e31491892a0e56fa529c3352231290e236880c9483011482c4a3d8d5a0864a3694628647122c19993f3064528ee826891929c925064a085508d8b3a4c7c1432389160ac4191824b08d61b1406381cf28b51b16235848b0562386c8b386c49473114c8c0466388a6234c46a90ed10c6198c0d581d8935b1d24a81406580ca26b24d5c48b135528d62278a42946318d451d44d3807a134a398c6a10e6128be21f90ce945b0ffca2041fd869607f2512c46b2149288640e8f849433010c7b146e593a21b9250bc48521450a2629d8288942b0a14b104a118a1257024fcc441236d27c635d8d828e831d04a054819890220624f5c4552bb52796abe949093c3122c9fd49cb885a46c21e4c7fb079126ce0e6950a935f1234a8f49ad84ce376a4d5d53b18bd268e23993a8932b119495e42b5a38e0ad2451c4472abd21de172960487fb11e41fe47c78626565a390c48f0e410dee213837a89f31a4427c478f9f220e8c0e881cf09ee2704014865789be153a32ac0210c662d6423693e315c913ae2428e5886bb13ac63e402180420d74275c81d19010d76010835d256631f21aec6550cae206c319863106ba2d6423694d318d22644808435d903656cc32a81190c6618c43bc882306ba))) (q (ReplayFast.packedGroup 6 0x1a47bc8bc911ea250c80c895f12ae097481983eb1fc101a636381811d1a019427e81a1201a1b3c01a80511c82051c036915d014e01a47e5827b013608bc11883ab023245141ce844b07d23b5ca2c8f2f05f6503a034c1811d1a019401a814702f240f4351806d09fa0684806806904ba099c1a58ff2834306047468e411c0614b4032902c830300d40c0902d24b206847db9087043240920d0c035030240b492c90250d72014472081a1201a14ac270823f0dc23e4485541a1806a06048169259204a0684130826b1f963fcc8b8823e834300d40c0902d24b240940d0823f835e3de20d0c1a11f9600d40c0902d24b240948b88218834340640188035030240b492c9025035e1b6c7bc8c6d1e5e01cc499418183023f2c032803509ae40640d08fb704b609fc03c87b31fe506860c08fcb03424034367826f006231b4797807504b5060603284d7030200d4145823f1f6d0a2e80c828b108e43ec70582fb109a250c4248889030209a4368806509fa01fc01889212b32027c7f082bf0ef21e2c3c39041206612b42a5813706b10a2e03284fd00fe0a2c7db8aa52032027c9ef428b83020a2c01a423f847e42120c0c2690da2019427e80351fe63cec7f08fb70cf219bc77782e3274e40f495c893d234a13f48e88181201919e6368806509fa00d4423884d21f6250c36692b91ef240f40a38179a74e43740bc466f80b613f474e41a180fa068212dc25b1fc109fe13c908484b700d40288e4104b609c41378ff320c23eda12dc1a1201a1b3c104806509fa00d4720827f20721ba418a925704ee3edc018901918da3cbc337811902423bbc00a81f704b6479a337c03127f909fe0d0900d00ba40643e0907d0d4230e20d0c06509fa390429490252032068481c86cb0f023f846ee8fb704de00c4acc8943109a587c79783131bf209fc10cc1b91fe507c612e92571fc106860d08ff31bda3f820d0c065030314a437c4065806a0144844903d034206040328e8d03e23edc0189081111224fc10c934f2066310433783898f0e406210cc1f11f6e060401a9089207a06840328e8d00624204444893f111a25541c285890b5619e4292902483e3019474680350302424c2d586f880cb019401a8d7b1fc1019601a9089207a06043518fcb128a16ac8498fb703e2019479d8f7907123a320f8c035128a16ac8498fb71f9606040d09089207a07c47468511006240348408fe7110e3de487d86cc83e33f2c01a89450b56424c7db8fe100a24d3c819818103420e247bc86cd112a222410c81f11dde04cc051438980a21384344814700da0e2401441f1806a3f8402881810342422481e88c903e202724a2d0251b06060401a90891f961b4481e81a10d46014495c806518c624fc7bc88890df23a34036809d1fc2232614681331f6e3bbc01b90808df306e48124181806a3fcc0c08fb705170d2c11fc28b1fc106067f98181047e3f2c13f8fe087130144848918a847f3fcc4648181034200d4844903d0d4638fc72186d11fc20a5c746803100b61be481292a1047e24fc49e888921f6248410d823d07020e2423c82ad035e3bf237cc1811fc20a5c464803500a216ac9a786f9206523260c08fe1052e396a0c0c1811d1a31040d08c628df33a3402d86d10062068401a9089207a1a8c80c809f0f0e4f7c847418183fe068401a8051142a48b494f8fcb1ef2015c035807101463cbc8068fe1097a04cc80c8eef0a122844054803711de060492941a1806a09740d08ff306963edc13782631d1a28547e5434b8d8e42120d0c25d04e209b41338e8d1f6e29047e5403583423de401a8c531fe5068601a8ff3034240b44648a8f006a3fcc6b88f5b069640f491981b31d190d2e01a8ff3034240b47ad88c91f6e464c444893f0df240341a58ab12571232601a8ff31ae23f847ad81b31d1a0a3496646f9869600d47f98d711fc206848168f5b1c8214a437c8fb71bba424c7e585a90b3a099c81e86a303523de4a3a86e7254e40e46fb8f2f00c2406411e878112891be66b88529069600d47f981a1205a3d6c353919304da222449f86f9119251d43738e588f6706b47bc434b9ae23f840d0902d1eb61b3c36886cb201a3f2c81c912f264228f201acfe1034240b401a803b8d9e38dc80640359ae23f847ad8e41006a3f2c13f89691d1a00ec7db805320c201e4735403b9ae200d47e58fe104fe25a474681a1205a1a9c1378a9924ae40e41a5803b0a52403480c805d0f810d2e0d0902d1ae23f8413f89691cb500ee7f080351f9609fc6b889691d1a2a6492b9039034240b4137834b1dde152c819871b0ef61a9c7ad803b03fe280cacc893f111224e46f2821b0f6640f41bc86c328852a660d0902d04de3d6c01d807500fa3cbc8068c6d203125a6023853720b10d2e7f080351f9609fc6b88f5b069640f49198e8d1cc2377c0d391571ef23cbc7868a9886973f8401a8fcb04fe06848168f5b12d23a2c746804706953a2e288900d258639ae0d38f7892d33d6c6f28889127e0684782902c806b06848168f5b040200d47db82631cd63a2c746805b12d201347778eb91d6240f275cc969009a3bbc10080351f6e068481682631cd63a2c746805b1d3a377e0d0902d0d4e21244268889128608646ef86fa9d633794447884d1d3b1aa480c4969840200d47db81a1205a098c7358e8b1d1a) (q (ReplayFast.packedGroup 6 0x35141a38fe0818f029c7468065208e40348ff82070186018c7e58035200217c40d78f5b210e48dc0a0903d0b7617ac357858b239a01b40a38a1911de031c89c81a0835f029c7468065208e403406180631f9600d480087f723a106864b98eee82833fcc03180a71d1a47fc4f8846303623de46f7924925d65042061c065006a400406190250a264062032c0a700ca3a32061c1411fe613f401a9001018606060538e8d00e2488c94f8c5a828313f40538e8d006a0a7438b8fe1152203be3d2855081872adc80640a7806a40045a780c314be03bc06180a71fe6018c7e590871f6e3f8414c879f02820604079903282830a6435b814083033f84130803520021acc2f8805b0066390481e858b24be3e1c47088eb035e0afc16490fb109e20f47bc8eef154a086c0a3804902320de40b8817706ae077417d8319061e16c411c844b0afa0ef496540ef9fc240e407790330e3600d480086ab00c63f2c36a80c3014e3fcc02d8033040212ec71f8e430302421c7db8261034240f42c5925f1f0e238447581af21f624dc41e823d256e1edc10d83011982230434741a1814e3fcc0c080ef07520a6492e84228303297c06140ef8186029c7f980631f9603bc130818081df030c0538ff301de06067db908714bd03be81c901900c63f2c02d803520023f843d280a71fe60a6436a8033157641bc7778f2f05d204bc077944706ad030e0538ff300c63f2c01a9001204a030c7db8fe1053240640c090390342419cb01900c834300d480086b30d6a40cc877877d0e3644d20c0d025014e3fcc0318fcb01863edc7f09019053200d4800879f0e2e43bc297885911c1030e0538ff3204a1aec1499067201a3f840538ff3210e3d6c14986bb00c63f2c02d80352002520c77790190242050481c91d1120a23bc3be8783227240cc82083f50ffa40f2053c0631f96029c061889b11ea06e481281ad1ef2488c08e40c380c63f2c06188e1037240940d68f7924462162061c0631f96099401a90010066030c7bc8675099d030e01a9001030240340618fb72446409492f903d03421bfc7ad41a1a46e0a3c7f0418181863edc10380631f96099402d8035200200cc492928324b63de417d83bd030223dc42781b301163d6c08c804f028e068408891fa834301fc9ef418180c633aa061c0a7018621240bcd13901dd04768e8900c81df00d494590008187018c7e5805b006a400405381b31eb609941fc803300fe06e40d6808b204a3de40a39223201a40649ef8a6500261dbc47685bb11de4732053c035169e4002031c06305063f8203cc07d04f9018e03c8e8d00c63d6c0d981a71fe645c47bc4079806a40040318f5b007a39047d3806f1f6e500417d80791dde143c79780a9203204747f093212072029c06182c920661c4c27e853313be4032053c6b310aa214c4a688e528c641fc81984fd0e2501e603786eb1fc101a6990903880c71b8c10480351c82018c2dd80691d1a0a24037954100864b8c8129401091616f40a38a1924920f8c014821d21e60adc314844b016a07744ce92ed231501a60348f7900f23edc84381ad1fe501e60348f79006a400480c851700fe1b8c72081ad1fe63f8493d8f2f27be03bc12a83d907aa0f6c819809f14d240e43c4904125ba4a747794069a2e23fcc034900d24461be2034ce4100f23bfc7db91711fe61b8ca5180a7028e00d480090190a2e00cc03f820900ba50945328eef27be012404588ed1091018e01a900100c6421c7db901900d250046fc805700de4034746850509ce06044774069806a400403190871f6e45c47bc81791d1a285427e8533201a019c034417980c6421c7db81790a1e3cba0bcd0191fc203be08f80352002145c18a9039013e0f6c819409fa5161df407740638dc600d48008ff300c63a3404f850f20324f7c28b8179014e2b7c09e83410e260c5463090330efa40e204fc0631fe6027c806852f204a06e47464181a27243ba04fc0631d1a3fcc371809f02f3528c3d9409f8a1e3fcc0318e8d014e13f404f40a79c8209ac7db8fe1009e3e4c8328311073a441204fce8d00ba00d4800803327be4a540454063841201bc021940105f6027c3e88147143213f42998029023203e480680a71e5e018c94284e6813f39047d38fb71ef2588427e8533201a019c01a900100d3139c55388ee806b00d481681811d1a3f841618c4680cb0a6c7f04035834240340c08e8d006a019427e80691f6e027c0bc88f1244a3f8410c8f2f00c608fc0368a190dd6046477780a901e2079c92491490b760ef41188fcb04c64bca118c1a1201a1b3c03284fd04323cbc0c08e8d013e00d411f8a190232406403680691f6e3f843758eef0152503c17d80630d4e4c8484c8230847f060474681a104323f8411f8f671f9508fe0d081811d1a019429b90250b7a3de40bc88f5128623dc44e809f00d23edc27e900d006a098c36692f312be3fcc1de903d0752107a118d03900021f0210cc1811d1a3f8404f803500a201ac96d4179813e06047468065203214dc81284fd034240343678035179228447bc8f2f143204c47f0409f80d23edc0c08e8d203206848068179127a46945088f2f013e3f2c1408fe082f309740348fb70d4e019427e81a124064032034c03500d240f42d793a7075e43740ba406980ca13f40d0900d0d9e06047468537204a) (ReplayFast.packedGroup 6 0x8241038e1d1f7240bc1318fcc80bf5584031810b0266017a033c1330aa501962398475139d018e085834f1415017e1048207134e1ea432c403d89021a7201dc56f203500d6122897c80570fa41f1844a8017017c054800a8003018c81680352002000428a9018800300d48008063205a00ac74690190002212489c9198800300ec7f98063006a00ac053854120323f848008e8d00660004816961f035a3cbc7bc806500b63f2c3778313294600f44a4903880cb018c0538035005615042a38e8d00763fcc800902d035a3de42ea803300024064b0f8f2f0d5206cc777876f14c100ee0318035005640047468033205a030c03180351fc200ec80080011df240b201ec059187900ae7f08001006a4004031902d0d4a019481990190f0e019c37d8a97182a24f4015803d007e3bbc87d8f5b1f6e04cc171828d1ebe28641d28f791fe61b3479e8fca80cf018c81686d10d9601a47e54065a032383c7db806720724c847e5806500c640b43688035200200fc00080a7018e40f489390250a620472063c035200200fc031902d1bb6000401a900100c640b43528f0a80cf00d48008e0f1f6e00fc0008063205a1a943658f0b00c638ec8164001814e018c81680c72066000481c80ef1d1a38ec03340ef82823f2c12e8063205a3904138826f1fc23fcc0c08fb680cf031c81981411f96029c12e8063205a00d4800806f01de3edc1368fe11fe6132c298900d203225bc777907f2b86238479791a506264ac484c80671ef103be06380ef20650506031902d04d2098c0a08e8c8003018c8168fe100023f2c13482631d1a383c7db40019fc20974031902d1c8200040c093211f6e09bc74640c79fc2097405380352002018c81686a5018e3f2c134826304ce3a347db8ff30996011425b853112da40f480690191e5e1e1c50895c311de3bbc89c82e32426134c1d28f5a818f029c01a900100c640b43528001018e00ec7db826f1d1a01bc990896f20723bbc80c877b13b1031e053800104ba00d48008063205a1a9472080c724ae40e4365877b20c2012c77785711ee50006031902d1fe6000429e40c784ba018c81680352002390400b800d00ea01bc03e8f2f1d1a40341388ff305c2031c17182d51dde43d40d78f72818f0b84115822f072e1a0c342915504aa0af496b40a7814e3a3406381432031060636082e5270208b4007800d07420e5c12c91550d160af496b82528287018c816826f1f6e09a47e58fe104ba050c3c08787207240cc0f8800d2701050e0a1900d00c640b401a900100663db46ec893e8287018c81682711fe63f8401d826f1f6e09a47e5825d006a40043528e4100fa41c40f882eb207231bc77740c7806a4004031902d0d4a031c0a1900d03021bf471b8fe0830300d480080a71d1a00cc031902d0187030c49f4143806a40040538e8d00c657e481640c7814e3a34031902d006a40040a180c72bf240320a1c0352002029c746803300c640b40618848818f40647f980352002029c746803300c640b4352961f035a3cbc7bc855b20721b2c3c089d91dde1be40538e8d28ea1a4400a81b31eb500ee031803b2059029e053814318c5029e0a18063205a031c80686cf014e3f2c01a900104f60a147db8ff3030256347a28a8883033de40338063205a00d47c690008287031c80680a71f96018c8168035200206047db826d1fc23fcc9908e1120723bbc91881428303031c80680a71f963f840228063205a00d480093211c2225c481c8eef02873cbc80c87812b85031e7f080a71f9647dca7e806f041200d48008063205a0a047088df92096031c81281431eb6237c475883d155e01147db91931fe64b840d58f7882f30dc40a8414380861f44014814b0bd1031e1408df905f61bbc17c8f2f23ee35ec2ea8f5b1ef2050c02f80c703523fca063ce111dde02a401a9001007212ec7208a9b24a23edc08c81ff0015029e0538fb7008a031c12e81791bc240320bcc0352002029c7db8063205a031c7f08e0f206605e47778f7311c246941338ff3246238120bcc063205a031c1338ff315223f82063c0c72066029c0a0cfb701df383c7f040c7814e3edc031902d0da200d480086a5018e1bec49f91391ee63bbc077900d0e6241140998fe081df00d48008063205a1b443528953018f018c1c4902c814f018c816826302f224fc05340c3a2721faa053c0351e024002032c0352002018c81682631e05018e01a900100c63f2c0538e8d00ca030c0638fb71fc203bc7ad8141253e028c0388133201a3bbc8e8924f20fd05060318fcb018e3edc0538e8d018600d4800853311c64032077c0631f96031c7db80c300ca029c7468035200203bc7f9825f15823e3c4439025234a14ec0c0811c81df018c7e580c71f6e030c0538e8d006a400407790250b1a23848d281410a6604720a0c0c3018e3edc01a900101de40942c688e51296031c7db8fe1006a400435980650e2e1de43cf87a5207240cc38d872c81df3f8403280a71d1a00d429d8a9101de1c5a063c0c300ca029c746803520021aec0229047201a031c812853b02823d6c0d084b701421c5481e806b0dba0fd479781af870e40e20d0c0a71d1a031c81290531ef214ec06180631f963fcc1f983c11aa905060538e8d018e40948298f790a7647fc061806500c63f2c8438ff307e6028c1e08c4b081a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9fe327810904fb072c52e862e84f7117ca4f4263a1d243b43b894bd182e50bcabd913701ce05f43f195d30ac63cfca7e911f262d096e58c8d2084ab0954756826120d5095612f82651d2d08fea9c8a42847b191c2af42398ade4f3211bc23702b205745d0423796fa056c68f4231825a55d2001c0032a6508be00186c48457000c3c740158006005210ec0030b45086e00193e082f7000c0bd421980060ca2106c00305e9034600180d08417000c4e0420980061dfa103c003132907c600182b483bb000cb0641c580064a620d7c003185906960018e928343000c9484181800626ba0a2c0032485050e001921e8283000c8ed411d8006471a088c0031365042e00191bc8213000c08840ef80060422061c003227502ae0019184814f000c3b5409f80065082045c003230501a6001917480cf000c8a7405f8006450a018c003126100a60019110804b000c34f40058052000e00180052c6a000c0128031000a097434881a5040e1a2438a84fd1c3a1e7408c8fa300be3f547ed8fdd0a72027c7e8405f800a000c10482071f463eec1308e7a806300c400189988063000c162823714d6534c2338003058a08dc002825d040e289c52584070422108c82a4025800a081c10480032345006e22789608027120487b40058062000c0028a13046d00164de8a6b1416001403380030036386c7f1805f0026119c04580a68027081c0018fa3002600940b885571e95017e0018fe31c36284c0098025040e017c0b88f4b13f602acb1f8e3500d20dfa055c0030e922004053c3cd2235017e0018453093623544318e1b08ce446c1e687490006284c0098025040e53440b9805f1e9657fc0ad963f1439022e0018209040e0fe452c82a10f46029a034c4530932546c46a401b80ce006c40d94d5002600940b8806902b2292a034c0031e95019e0018013004a081c03383cd05ee3e8c70d8fe322361ffc2338fdf02e250247a540678d121a6c412933f0e92534c40293ed0a9900160338003000a01a423889d3131901a6001823714a211f45384005800608dc002800300d211dc2f193a31be2267a034c003131e29c4241848113aa37c451940678006284a031c46527c5017e31986351509016e156954c8037016c53540038216006c1a880630006017c5354063a736000a02fcf391541016e1e18aa080370bdc001c00300c6017c104820b040e01a40d195b30062006c4ff8a0706aa27dc4d489750c6644fc7dc8e49141e178c4e4849b11a63ea487690e9065a0f2c24589fc8037000c02f810b00c61a5c3488209040e0ce47e68fb92036016c798801b011640d403387772075006e02d810b00be0ce434b8691003602643bb82ba8117406c08c81371d1e152c2e1900280b7000c085805f2036391472482071f7208247e681a300c604640738131025e3a3c2a98ef10a9e016c0458ff5053240bc2918c5e811708247e68e8f00b600b41038fb907f20a940558809207e119c8408385111e2914523884d0ad2022a055ce470d12004c401911b028a41f480785590a5645ac27040678efa0c0c51b406581b2193c0829414806311b4173400380be1a64085806700c6017c08c86970d22082400d820700ca04bc05589230ac60aec27e81450186000c73b8e791cde1b540308303047a225444b913912064a2c2b980ef1cfd000e27e8209040e000c7d08f19006201640458849109644e4481928b0ae63efc077c77d0f02152c2959028800713f40778f1720de000c99940ef89fa00c455285c320de212c78f89030a9614ac2b98f290f0e3c9a061c209040e3eac7418f231f862a9403086d5060641a2055c10b00ca04bc033806300be046434b86910d120824009801b040e3954055911b1002153407782bb09c2030c3ab8f911f563a0c7e184fb0062158480286470db61ddc8dc8339075a28244e48a070caa268450740ef804a1a6cafd93e90b0e259c31740c38216018c02f86970d221a24009801b057613847c884fb0ac2191c3bb83391412281c2b48a0081571a441048207087a0e8c70b8e151c5a375c05585c31c4e239c2a5880d210638cc3c38aaa815713f410482071c2e38547168dd7154a2124425913912064a2c2b98e2711ce14ac3c38e3280cb29ac348869700ca248c221805f20a220aa032c10b01de0ce42a987fd1002153c061806700c6274488d8975039a375c032801b1bea071408581190d1208240098207093637cc71e8e171c2a373446986b10156231c1c087b7043622344478955109a1f4c552858909fa1382077c10b0186019c02f94688187036c51240a780260094a68841302e63b52033c10b026604c4031805f02321a5c348820900ce18ac2a785651c2e37ec6f9893b00c202a471986d10eee0bec95d406780ce042c09981310186029c2a740c38d2e1a442b189231002446a053c6910d124312033c067021501a602f869880c7017c34c80a7021601a4098806304ba082410380c30c5610f4a2a94490aca20349448e328187017c12e8063021601a409986910d121a6c10680c306aa03bc2ba88010aa503be085813104ba1a5c34889231056158c009801b232a031e29880a08187042c105820d138656c2053c063095a042c034813104ba017c34b86910026006c41591950142108c29884670746158c491911a80d3017c10482071c961962031c25d00be) (ReplayFast.packedGroup 6 0x15ce53683470c760f6c0588633098212fc9f387fb038e224c29e887911aa114c23b8499036e435a2abc0e71e7d0f6e2ab92b307b515c61d390e287b72ae41ed83468aaf0d1c5368821157114f605883470c66071c26084bf0ff618ec31345338c9e04142b2452b816e5582094c581291902c609480b11545149e0e5864b2bf64d6c31780fb0202160c00243ad816e0eb2287c64d039657ec317935b0b060422218c4890c9a10c485d44d3a21a261a250c57b2bf656fc00a9188816326fc05884a107d1134627b80de89974e0cad2942e897b1b7c25cc4b70e21125e23684b9278a125c0ef40df819a037c00244b78d6e1ad452144a18162128455c860314fe0bdc4f693bb272e12ec25e881b103a4eb49b48aad0faa16bc03484f31fed12862fc8a9487d317fc5454381902e1d5cab842f78c9a15ec98e40f78c9a03dc0fa83e9282902c605882f7152903f646880fc85ef2ae41a389bf0702110c4f681cb1f224acc17b83db903a2ab217bc7fb05ee0f6a1c0cab9068e18ec4df846d096e054c536882107024f8c0e58f911326437425044b980a242249a78a42896f4e5c4df44a1943e114423b88210c76126c46988db21d2234440b86610eae15acab88a76870312ec260838087eb19341fa43118b5a0c421f8c57b0fbe53440b683f12861125e2a58a428887193485d8489224a4e5c218c01522f90fd608281f5282a4fbc1f4c0c501150f6e26084bf039218f444943d98b0606440b1932485f33e4411581d1039e389c08082f88797041c11543c38eae041c79f40fd90461ec207bc0fd01ee00121d1c48f01de07ca1c0c6310b2a24348d342f78c622a2a0b4c0c3091a07cc0c780d1051e0bda061c0fd27ad02c60588189018626940c589b1091a201a061c0b1031205a454589ed031605f452d80c32651095e2468f36818711b49cb80c300ee095a18cc3810c5d0aee3e4911684af12ec25e8ff70b56401a058c3470c72130425e85c7123621b418c89bf0162206c15d89ed04ae0fe4ac942bb816205a41a389bf103612ec9cb82bb275a298c4c883118b5e3fea15dc4bd098218e42e3891b10da4e5c0a981bf1036208c2049659062102c60b48347137e0c6405884bd098218e42e3883f125a19841d182bb04f6298a15dca6d08da0aea1d1c9d726de4acc4c4856f13cd0e062bf8108816305a454583470c7212f426085c70632246c46e80b109390c6625e84c10c72171c48d88852af62ae217bc05f03bd0aee244800282d304a417b8319057626e44f18381025212ec23681e1224a054c2a5880b101a206c3e48169121643a482b8a55091a575a1c0c5890b7604a425d86131ff50aee18c83c30c6218fc3fd85890b7619fc25d84c10cf619cc33e84bd097e0e8c15d8381121616542c9815d034e224c40e880f0f9e25944b1894b127e1cb41e583d909fa1bdc1ed85290a5a14ac76343db87b63aec29a8ebc87b714dc29c90ca87b304a425e861107b2433475d8047269d0f661e68ecb1d924bf4006934e879b01c4b0785ec879704a425d84bd0796184486190b71d6a01c497e43cb897619ec33984bd09fa1bdc1e590b71d6a14cc86043cb8252184a1e1c5890b7604a425d84bd1c5e38a43078e24875b054c0ef43ab9042126218cc2f7063227121a3c12915450c6625d84c108da0c6431c863113e60d1c486892b0cba206cb2c8ab3104609ec539431982522aa217bc129098212fc0e4864103120bdc48d883f110a0c640f68431120218c455443a3898212fc3fd863f11fd0aee26084bd057504a69be812914d90e0626084bd07010e860e58647232a0e5e2d0939686970574042886a85f3137c0024129957204a49cc91950be20be453f8129072e181c54a834b070e27b45de8a5a86972a541d6834a82530e84324920502510e86094919505f20e8c30383a0874746542f88a95069627b21d0c749104a55842a68805009a43fa094d19505f229fc4cd85f1155a191c17c856d010a0eac1d188fb016e219409480e70a9e15841d08e82878307343238f83022a4be42b08775094242aa1d6c5fb15290aee15d922a875712ec25e80850a4d0e1e1de8386874b1fd400043a3810a12ec25e812b0a4e23e442f4397872e26fa1d0c047073b01c404e434b8c820bdc25c90a0868f4d940f042f9869647841a385f10c1a0be41cbca8b097613041c4c63502b658a4a6e42f99572182c17c89ed152a26fc372848d14b60e1e3fa87e9000102c62068403081228344f689bf149a02c452d4381857624542e3437f92224d0a1a5c2f913d90d1e9be8a6c865b13549f480290e9e50b410d43198c86120c72f85f506310ca607381ef110626049f29570863321fc41f82f686232a1c0b68a48860313b4a9342f9a32a182c2f88a951572190417b891b110a271a17bc4c1097a06242e341c38106102c0e142e788b6472a0b4c5990c3a166a058d43106d611942098169282202c417381a513b50bd633093c927b90baea6887df29110b9e1b5841302d24d3400242e186d64d541dc841324c90b1623b87fb055a114426842c38916090c192817f088a0fe4a6142bb897e130447e42b589c6470214ec73d004900d63ea805f028a00d214dc3ff0806346a149c07724510a3e0688c5d01690a2e32481a522f90a262288496850b121419b90732742090c22287e32aa20c92141c0d92ac1)) (q (ReplayFast.packedGroup 6 0x112a01dc0b110522c9c0108dbb104e20a440d8165090a00ec12a90e480772ee42cc803a84ab0dac3aa94d10c26113471882d70aa505963fa8bb90c66000434c8cfd0ade2a0c6e1414d85520ac45dc86330eaa446405b814d0b32197a0a6c633125224ac4318c2903b608a422b8d36814b445c91f814d1f0500ee31985931b85008605892b327de4e5c05891330396118459390dd00424e3c9d686bd02ca02948cd841f090a12d401d80bb0cda2644799924b2502493434681490f7609641fb403b80424eb49cb8b270ca219f48b69027007603d20b2c0b1004244cc05b85b908c22c9caee8165034602ea0b2c67d0e620cdc7f14021816220a46dd8b270b3216e405882a9164e4e5c89980b7103620a420d90dd074614f49f784611852033412a8487103602dc6e180210afa12b496a81650ae5008642d89290256197c041802084ab121c9cb81cb040e4c541b5841105ce092c309844d2bd64d749758fc5246e05f492487e304aa486c63a43a382a61fd41d182a9000230a434c856f0df2198432f844d004205b40418d351b86358c20588428a7b02dc34f8dbb0ade309c67d8c7101061bfa20dc0b110522c9c29e8337097e1fd41d1800108361a6229ec0b11052206c86e9133016e16e45938dbb019a1cc424284150d261a042b78cbb184e34cc6e08cfb08aa14f2340c6811b751a4e20a84850396081c1738249057a4bac349868b0fe11cc63fa8001185233f434c856f21a91a7e34f8dba8e27006400681768dff536407692e88df324a449790ed10c204ac8c3808318991a7e05b86819852435467e467d9b7e20746e1467b803e05248fc4627a2e6070a2dcc27b016111367b08dba8223193c83b8110877f0dac1c5c24d07150e8621192f0816311349b080b0865b10240ac8736816336fc37f8d87089a02c41d0867b2b66445c3aa881b0aa602dc19687df0d3e189c24d432d977219ec229849b11a62354340886320b902c622686470b7202c433e811507821be43b9832d0ac102c66c38b27089a1bfc6e1881f08ee0efcaf888d510c6207c5dc8cbd19fa114c05893b88b732c9c6c386ff089a0efc6e18477103e2ee465e91c31b550efe32381cd2b66445c3aa881b0a9a45ac8ee8f830b722ee46d58453077d1bfe6c3844d21ba09fc1d0cc291b8632f440f8627139909fe32391e1272e4fbc1d0827d04fe05da37cc4ef0eea08f2196c60d06591bae05b94f88d8743b42278409283511362268dba8cdf206c99a444d8cde1b0c40d94d3087a11343a488052cb256cc59385530a9a02dc02691fd0d9e193c3758771247a158c3d5833b24e91bae37c8821177630ac67f86330dd657fa37ccb971812337431981db0dd7498ca6c46cf8f7a050a361cd870d861b3c3758b268d9f1b0c37c866f1b0e1b3c31d84770e92154c327854d009a47f42b287570eda1da440b81dd13061a7ca0b46cf8d861be46c3866f0d9e2c9a37ecf6107d11b3ea5e8cff17764a4c65f46c38cde1d242a68d870cde1be46e1863b0e92290c36793970b5e3d849e58daa8b631d24521965908da072c2a9864f0a9a1ef48b586c3023a25dc2d892c68df319bc6c38b2721ba0ec437546f78e820092375cbb90b1630a236dc45123011b3e23b893511ba57c2366c8a5089e11cc156939d1981037606e80048cdf19bc6dd469f88a6113c5bf466f8d3e36fc593856f0d81084e10982150cdd1a7e34f8d868d8b23549a888632c011b06415901a897711b40e584ba8d6f05740df46b3829e567a358c08308160702354cf610c2642b2352c3712bbd1a7e41188211b811a7607093508d37482c7a646999b824c7c6b0469788ae076a2dcc4770b711a463ae80128d1f037c8994689919619d2337c66f0ce9189e31388d28d0336b49648c1a8cff135c2a6467d822a4be233dc47708ea30aa33cc0b70e4e268a058c61b07b5002e058800a804f02c4013467581621a02339c0b1127119be05888368cab02c4418462798524b246e14611810a39b2307c553269e153a2f1c15902b6349a2e9c54d0c5e13242e945bd810a54fa13fc649262a52bc0a0861504fe13c42b0400388d2000a248c335092116e62398cfe8b6317b42ae45a38eae25aa2cdc473094d0e8e6af87f521fa00020d2d133223a059406681a5074516662b78dbe8b2718ec32f892b10c6166454185928b3334cc8268bb68b272dc48268ccc8b0f161c7dc458d8806519a2c5c997149d161e2568fa48afb43a489b87e321da55ec0be83f304964bc41b880de8ae743b487482291dda0adc9bf80048a7b120c0e487fb04ea03b415692e70fc65572265c9f50e76285a145c48d051602bc95f44c1a72e005489244bf890a1054b3644b18962461a25dc319043910963ef84670b72042410e43e98c26409a1edc47721c24c1a1d8c74b0c9e073488b95610a9a1ef4361916b01c204740f884e109de4b1a1a3c0e3231106d615887bf065e508a0d5c87d12f644dcabd87e302fa27d200ec4850822007207ec0fd11b502c60588ab8817b21f426540b1868e18ec1ed80b10c66130425f93e712561fec0e3889312f6539430183e9152a29fc1c08573068e02c431984c1097e0f6c3fd81c70c76224c29e8879259e293422d93e71256539454a85f109761094241847d03b227b452d8153036a06ac0db81cd033210441b59645017a39d47cf8deb0761) (q (ReplayFast.packedGroup 6 0x55f48be87c127b6028c12994cb130a546480885d50f16318a171c1a10046028c1a48717095a117415f811b05c60ba490a8985202640547418fab0d423a548d0888f22b21944a8c90110c321624934880d0b523fe2106c60906e506860d0820d0746008a106c20d00460d0c22e81a1095e1224220843f10ae1ba434e87551efd1a768f380730d3a1c2c46b9571222e49143f046e9abf6083601181a1041a0e8c011834308ba12bc244848500ea01ac2d9c755231d083601181a107460834011834308ba068425784850882299c0c982212a9d0836011834308ba068425784890b66426c5d680730eaa08322d9c0230686068422e84af090a1224aec8a6685b716043f940758c960a9c16d80750546157a16dc2a705b6157c37482a28a87011c02185b289e701b4038933883270274038819286e700a427987070a850b7e2c082de854f44f415341938c96158c8eb92470bdd05e60c9817885b7453416d42a785b61b8415342df8fda0dca16dc2a70f660a7a151c2a7053e1aec7c441a18342008c1a182918af6192c11bce1b0c5d08368a2820c8343008c4138237004619440d0861909460d0c22e82a30123024404b82910f82479c8df82ee8547008c32881a10c3213b432582370946105c20a834308ba425c3a391fb23ce55c403a92470bde18b41be82df05b61534a56891f05451d1e1a19097094603843e042378ca20684afd86188343008c41382370af6008c25184150fd606843a384ed2432491c2b147eb846e1fac2bd8023082a0d0c325933b23f64dec9ca90970ab6384a3f5c2370af6008c1a1947914ce038404e806d00e24e523e0c64b22fa06440844237a1ba008c2518417082a08dc0d087c10046105c86e95fb046d06861a1845d0c9a42ec8be81910342082685d9097015e082402686228f8347ec3a384ed2ae217ac2c091e28343025c14881a1011602bc1774237a9ea08da3a3d1fb29251cce2ff8bae84cf1ccc3a382672aa51d1e7d7825f1f8d1b164c2887724291a7603a806b054d196e316837c8c4f3a940d88e728bd317fc6ca45e5a03a099c7e24255a3ce01cc12a453d975a426c0bb45198c961464225437d86fa112a292c45d05aa495228cc37d0bca17a427b914a88030d840ac8d00843f05742ff86270cb503be29285191d65008ea7f80228063364c40e8d8e804756cc01180311df61d1c88b87d70d39008e77d80312b963bec011803126c61b143e04023ab66100410f803108c6437477d95cb004614f411380b701de4e7c34993bf0cba24ac43195ff15951f4e3b5810a880300c420084c52b661b163a6855d222e48cc2a6469d8c961a72200c21f0062100436295cb0d261f0671891170fba1f5c32583b10aba0474367957126f51b16018821f1df610061bc82bf204e582434985ff283e135420095c682cf059cadf42958af6179403d923a843f00c410f95cb052910061d790031d8a3ee214ac21f00621944415918c843f00c423182950c66162c3d886c50562131419a874d20920bc405b821f296e1f042008e348f8311dc2388c028d8b0a542c587b108a61b143c68be88d8b0a5431986c48e2b02dc9a843e78ade393a14ad0dd0f620f9c018864b098a1d343e082b10ee21d1c19a95710abe3bdcac190e309ea1c5414a855c8f8324a487687c08fa3047470947c196ee53645a343e7806219441f391172b6655c43ee87d710561db40f843e7a1ba0f9c3188ba10ad61f0433043e7a1ba1f04330865d0ad618f41f38b3c8f832e9c2fe8bb087cf43741f3856f07621f021f3c65f0c762ea41f38bb28f832e945d783e78ad60f9a3dfc471094d1eee9a18d2e8f6f18cc3188b948f1f350c3c78db68f671aec38747699d7e011c85c44a18c1215ec2509492806300c4262864b0e9611ac40687db0faa1a760f885b9823a13d42af4031898a192c3a687b10d3a13b4ab895fb0ee21da43b6846b2ac2445c2a691e712ee00c403985b88d3b13143a6869c8f630ec426247a59646454456547378ca21cda3cfd3db083a0a6c7fa478fa2a22f1a3c5d0052026140c2888ff9008e3a0a3c4d0ed21d250bca6693828f0f17fc609423782ea3d4c808856b046d1dfe77d877e8f0738847c847818c960734317477f9c8e3e423b7c7550d3b445c34e876e8ef71dec3bf85032c991dfe804851d1d011dee7fb8ffd0a2239fa3b7d0ff0a991dae0e795b68e8317fc60f47378c321cda262c65109891cde0ba93f51ea61bfe53c8ac702b22bfa379c6ff0de51cc631e93888dff072c07185a48d3f46ec521429b8d3e0a6c6a646f98bfe33d234fc29b0812343a34cc619204d1a4e2ff8b228d1b0dac1fb468188ee525a2dcc5810bdd1666ab186608b27180c2ff8d988afb100c2048d1087cf17f4330432f85620cbc1f345738086077a234d2a70bdd0f9e23483e6836b12440da40dd889e319a065c0cb01b914f63a58a52896b17fc6db441b881217fc23741a1888255f48a240ef8c9a123c879917d032203ba0a8c1a1087e05421d1c3492b2109669bf810b1021095627b85ea82cb00ecad940a58c7a2114a6c403b816220a46dd8b270042206c058882700762ee465e8599279a18ec6e1403b816220a46dd80b100760cc405290e5056244840a6c41506e9029601d82b1016244841988487104e206c0108461164e02943aa938a814b0ac40a681cd014a) (ReplayFast.packedGroup 6 0x7ac51747538916472a3a3d54503bd0b8623b8c36809f072c236848b06d6112c15b9261049a092c0ee8067009e07143a182e0887f43a49c1875721da155ca1741b188a61d1c21f93ff10de06c4a434747a1ae114c21f81b727fd00c6328803122de208c6e5473788a22cca390c04101411c2608393b28ddb108c7fa86e99316102c90745ef8c7a17ba36bc81d17851b167288aca8d3b341c40e8d088cc704743d7462390c61e3a2f7c5ff1d9917a624087fb28a1170e1bb886e8b67264481345438bfe32da292c4ed08b914663018c1889e7180c60b44e78c0617fc67344a58c0617a2251c5ff1b6911763258a04835306a43844441880643221d5c47707550a1e411828687b7207c1ed4127903e049a175c46705d5098613085c2887f18cc331414da48a0532048c0912a49100622b8400882f17cca8e42e7890a0b9a1c3c5bb070d0f9e40e83e682cb00540b243cd8a5a0f32118c06b046101e6917807887cb122c7d843e3866247521f0c4751bf90f7e2fc94f087bb11649e143d58eba17fcad443a388d61d2c406439d88a62e9a1c7c47308ee11d45f5437d88e611dc57d4377a1d20e021b9c91907890a9e20182a6817b25ec05e4371890613b432590ed21d207bc0f680e702fa531c8eb87572a9617ba1a1c46700ce2022177c8211a110ba64118d0685cb17fc5d842dda59e1eea16ac4732b710a9e229905a854702dc518425f811645f2119c451235108860d0839c809f07140ef404b8466013c02581de834301042b941938c963e44991414da3e2086a011c2ef15ad0056011801506620ac4328814d23aa104420b872103410536011801506620ac4890814d002a008c3288193034244820c9d13f002905cea758b0c802b0054ade8022828f1214b2f4015802a56ca048cdf907be0f742f54055aa52192c6fc83df07ba17ba022cb2f103a2caa00ac0550046011400a8df908ba192ca94848527b6586c1ef83dd07aa17bc31695b1296a454caca8f3e802b01540228df92a524f6c00a93212ad6158a00ac015004612b402a804515ca02440a3927b2bf5051ea9493db094a12b422e921505ca0b5472b852505ce05cc84d904f1019024638b8f072429011602a8015004601142bd8ae5012212b425182a311ae182490c83e1083e534470d875105ba42fa048c57b0c9602443049219028e13cc0c94147a99607ec36f92aa81231c5c05194ca808b206c02a80150ca21a4c04880451fae18640a3853b04bd051e00a8055103602443288693008a3f5c30c9607235e55c2022c01500aa206c04886930ca2008c25680450c32051c29d822104cd01167f58fc5008a0994742409195c218c404842a38e2e028cb03425fa346088687c806b2bf5011605184ed1fd63f14969825f2ab201147d641938a86026a048cae315ba2b9caf980758eba590202ad5b300460d0c22e934100ea064c011834308ba0884251809100a908861a1845d095e10fc22084890eaa3dfc42b869c80ab008c0c9807521ba13f41a1825d002a128c20b805521362eb48fd957109da235c8ec8ef5248e0ba202ac023082e4374326917d03220424070822109b246240ba805480eb008c03a834308ba4d0203ac19300460d0c22e807500d60a8c25784890b650a8e86e80150046105c9bd933b0e6d01d60c9802306860dc403a4193abf6008c1a1845d2682064c89e92d28327008c1a1845d26820dc4011834308ba12bc22087c5054642ec0c942a380460d0c1b8864b054e0a8c2b3437180460d0c00a841721ba0a4439b43498fda4db2177cad322a22af2174c6ff00023d3c7a189271e910b8e25b870e832757640c942dba2ce51cc20f4015802a56ca12acc33103a30da129c60319d9089e16d85ea84331c7c36e87970eed085e242916682e754a46fc83e507c605ca104c64b0fa506ce19888110496086200ac023002a121c19882b108ba1944890913f0eaa44b40708209089606841b8810b13c10686243875505620cc4104943f08ba112c0d0837d09da06ca104c3311c3506862258f91287e18640d041b38c960824089914b0bde1f0c8f181b30ea50826325917b10221dd41c7927d0bdd06ce8a586ed0bdd0686325851906fa1f0c1bb87f309ea179a0b9d529277a41e492b91f1248101762ff8d5c805b17fc63540158046209c0168349002a01ac0d0802308ba08c404d90f92136010c17982ef05d21114a26402d869200540d08253004612b4016806b00ba08c404d90f9008e099c54f9570805b008c2568349002a01fc0d0805d01ce094c276864b09fa16ec2af802d103640147e185991fd24bcc36b83bd248e000200ac1a10692017400a802304a605ccb0381b30a6a59c20d9d0970c46082412a86b924e105ce0168fd4802b06841a4805d004612b400a81479e0e07ea02ec64b05c5005601184ad0692094c0d08015005b15bc63e401589da192c27e85bb200a3a0c7f4805d09ce23bc47b8889113a06cc7a880151eea0b8c4928fc2802b0afc00a814709823b9401681b9202218240ba817306f2089c10b8faa869357ec129c64b04a61d549a891170a9a038487f8e1b22d50ba624493db083e12ba171cdf919a2157a129c2e30342008c2568349094a094c84d95670e2e0ba44c286c50eaa445c90a94d1209d0ba632587170ca238b47f490131d0609c4a8c901122b61862129c64b0e2e)))) (q (q (ReplayFast.packedGroup 6 0x372469d936f252e11546b38bbf07fe54ac117887c80ab00dc242805506d610440bc833d2cda241c40d8dc9087206ec426886f177e29ec6d74179806e01542088dc902f206ac40d918d177e340c6d782ad0eba20644378a7a835712141b584110356218c452822d138e43ac44e422d88c208b422c8a7b04821f7ca68884d0e4e0d3470d95888483190c678888d1b4d08b63218b73111a2ed20bcc41106d6072c25f816d21ca0b9c9cb91252bd61c040b18891123a04cc30287dd0d161c4490a88a71375015601b80551a76372419e843908c24dcca888c7880ab00dc1e8803708e237242d282410c8611840bc904300aa1e0c69d4055890a12bc9a0822d0af604647c8822b05f20154a278e151c2e375c1308e2c82f305d44358179199e0ab43ae888f00251e0e1a684ad10a61e0a435c17504e63d2c1a684ad1e9a214e2058c788b4b090432184830ff612140e48d03055a1d749c294c1002625ec4bf817d0312039c43188b11a622ed41838455198205641e8823506be07541f680b7095a04ea238d36f006d090640d83d083cb149c0f24037806e362a0aac47108a212540aa88d4840b192c3b540379b8a330c9cc950d092600dc0e68241040a040c2d288b30e9e214c326885090a7123c35948519e7e1b26317858102891696878848f0d92169446a886329ba214c201815510a234a2429c48f1ab221461e586b28d932f045c78b81103e28b42808bb482ab071c0aa4205848200dc9cc950d0926081432ac8b3078704143278654840b081446988d510c60f0c42880b7020a1b22428c1d52c22056430d8d3d07b6333a364c64f0aa619562b2814d0ac10f0e5e08b73171e207c771422f838e359c0aa8d3a832b040c731864f1f0615940ca818f0ac2082c97e904b0a9e1364117438d8bf6367a160c48d020a193c0f98565032a063c2b0820b029a154a120cbbd006f4e64a86838d006e52142d294ab11a6235487690e910c609045a18c3117fe53740838403073230741158c248483521472f886b11820f0a0aac15906c20b02060c159042221dc7a64037871a0bec9cc84931142543408c83bd16c2214c233836b0b4a52ac45988d50e4e1cf4452882b1c8e39247f1880906861d4c8aa962d067249dc36482ab1f9a1cfc79882d12bde01841208ff5015200dc44a83a910a219547ae815501810f0e5e083c3176923261088bcc9183537444dc1071e7e0f2c3ab93831b61214e249882b2956216a1e1c64307850e369cc950d16c2226c1c685a511a62354876886310a65374325876b110a039c07d8101285e082c00286571b61214e5b0889b1cbe214a361c6c3168522ce2339238915718bc2ed85608d67193c3594205a1e256e424a881f040922766e495371a05226e6188be716c2207c1ed95b90c6e18fc4698c25115a1dac02d888f81ce2212359c1cd020a07cc31786b323ad0f0e40f83c3102d22363ae82ad0026222607388878c961dac442c64b1e7e15840a684f710d90e365e0864307191b36431961103aa187c366438d97820f6c5b942c98fae04a2160c8b910c607640ea838d0722187c16482c113d521ee459920090f3481c126806689bb13742a641eda7a607b243bd2f51f4921b6105855290d74e4cabd8dbc8a4f192c29345a5a95656e2293c0d90396149c2d248658e9e077242fc5f521912176204910f10851b0e23a8b810d862ed2119c4510465214e4298cf890b7578437646c38d86397a025c46d26e2012a429cdbd10a636e22f5c44506de588a2efc5df09310e564558394873311dc42e425f8ffa522a10dc5eb0436202a102d4451a79080e1018205118d08ce9b58dd104650966326825e8197448415884872b6244949f7939702920e6412c80ca859f5294167485988ee526a42bc47307f60d84546883c858b0fec1b082c490ab0514ac2451ba17a434428d8ec290a7190c1ed484f8a8e1b8429f483187fe20c496740d18bf218ec23e87e901a218741e3484d8fbe57aa425c6330f8121260cf920c8b9321a435840d1a0ae062c2e4405f81ae034402f484791ba1a02422c45b2cbd210e204844f092920f6228847309291b5e36b8bc6906f0624241887a90630564a844807853610747b840d182060d0406848038ee226aa3ffc6392ab51fde1438d6a882711cc343416d86d605b4a1891e908260baa37ec6510df91fce1a694fa8bc7178c5bf815d17551fc63098f6a8fd715f424e47e1881212723e9c6131eed1f1620482868f870e3c343474788a2113c64a428f8206030cabc818f051e081a062d125018a081a0b4c1032af205a40c795de8867113c10895ef08660e321f4d18d07d1000e24680028e73123408843e58fc60f92088d3ef02224e5a0e0c18b03811a7e0ae83de8b931fa42e4457388aa102c10882cf059a02dc2198746897f0d3425f40d1891a03440f941358f361e849b440d1818605a40c780d1220615cc09a467ba7de47ac9cb405fa24a03149cb846d0396123406180d100be081c33d87390d3d1f0624195868f77415c60047b388fe561a2c6c5690cc106c623a858c8353114c319863d08ea06c432e846f03520b4a0e0c083080a0702369c6d30cc11ade1ff86b68acf193408a84f50acd0a1620a82848133026409f46c18ca21b023cbc76b2bbd1e2e6658821194d1dde665881d198d0fbe23b95b883d7090c9d083ef02fa) (q (ReplayFast.packedGroup 6 0x1ed43ca85c50dea56322a4c4bf084a193c31987df231a00ec732892b10c6152422c93d903b22c540a98489076a27922a4c7df222e332a212c4251ec102b63278633038e07343fd863b0902165c3448f610c5e4d143cc865d0aee1d7c3ae892b1126218c48686b30fca36cc0ad8a312756165405686af218e1522359c16519751a262cb84810c661f7c88b9617268a1d746634597890218ec31985971ec21aca2cbc4810c7618cc212934527a21d7459544258c9e0734317857f0be2109225fc64f039a127e7c880150c5e15dc25f8ccb096a0ab422c8633093e2c9453d815b10ea21cc454890f0b2a165c26487c929d21bac2a7449f802a074c26893d90e4e218c4958661087e15bc6d185530a9a127cafd44bf802a18cc0e387fb0c76120425f86c30a864d143cc865d11261d7c3b0875d12562bb45118863121a056c51885970b2a02e43da86af0d1112fe240863b0c66116425f934527a219743ae892b2cc62c8225fc4bf0d251b0e65a803d15d51ace32e93d1268a24ac3ae886314f62c8225fc4810c7618cc01e93d90b86129216ec1d306ed03f625f80fd19a50b0605b918881fb0b0425f80fd27322e0a160c4bf08e211cc36184530c6612fc07e81050c9e15943ab82c10d9a34dc3ff891905b90b06082864f0aca073426e821d058210dc35946cd88a60442361c0fd031f193408285610ed613dc0c788848d1717e42ff8cee89bb1db4af2811d00d213722fec5fd0b191816301858c897f12fc07e45a5944235ac82b8bb6897f12fc24986510ca912fe23394bf039a041432786ce836f1b3ca5f40138eae004a088c6330c764d144b58ee7036e545a07ec0fd19a603f417780fd15f203f43618c89092619440888b770b4a0f642d886131ec2341c1ac8604822313ac68440fd81fa0444238c8211a8507f61ac88ae822303f45818473092604445c185b121ba34fc649856f2b72236c468843f1cba12fc6914111960618cc22990db0f1a324c23888da81fb124c32880fd284e1a2c86e85b1092619441ac81fd262a04449da86a88d1703f4249865106ee1a2c24986510c9e07341ac8fe3276a45f4366852125a91b367c88693268d0dde32781cd07620dda07ec0fd0d870ec4328849329d91a2e3aa83b11165147e233851e86ef119ca699561297e1574367804123f903f6249837701fa206cb2c803081fb0ddc24986510b620d641ec80b10c7216947b0861308e61a2c3188cb71b6603f416a468ba302114466386058ade42a22d2d4af0c9e12ea1ecc5b103fb52bc32883d9105607f21bbc46709260ddc28fc81b29a600c21bbd5e90926194423985210ac60ddc0588f611b8d0dde32884930a42158caf4878d11aa218c1bb851e8ac718cc3188bb086ef18ec239878d2302234c1bb94f48a43119c3ef88e92319147e6db8bc71f16332a0fec651021257ec445861929ea42b41ac8f3f0f3607f2289c6512a46185c81344eb8c66208423b90d889a30ab41ee44c38ef219441f38727116512fe28780b0895f18cc51c447191a21ffc0b2443f8c0656720fec64d0212154c268856081b7036c3a6894103f90ff623a8a1a87a352cc978439581b204ea1c6c5ed026d0dc61b880ef871a03bc28d438d8a26147c2908eb685330a642114371ac323b0203dc07b03390d465ee88c917ed025604a808f00090d361c68dba806f4d4c01b42c58c860dc2130c00d02e109061b0885c845f1b842b141f1a9421132062c74b018a0e8c3ed805e818b1f541d1405f83e204743824037998600dc9598d8b00be00dc3a492b3018a52746e4846729a6206ca68847727322efc4198dae818b00dc9598d8b006e017c23394bf0f921d24a6880c527324f6c5df8daf048236ea062c4511b9200dc02f846729a6206c3a494d1018a36bc42c8a7a818b08bc02f8037018a2efa117cdc908ee00dc02f8467297e1f243a494d1045e30bc6d78dbb02b618d4a19424194f6056c31a8f14845f017c23393e3177d04a621f88d2818b08bc5218743018a1fb4094422f8fba1f5c062c11d27620312116c8050f5e1f6c3ea80a683e72574261410f8c9603063b5820a80bf00dc9598cc31a76362c060805f021e359a0c7c74910d9043e2048155177d0306661805f009600dc08780c1031e34eca4e841d068207ca0c7cd3b021e012c02f818f1b16340c6178d6703920b12087c05f293a107401b834f1f9d03061fa817880bf00dc02f835109d5017e6c5805f021e108c39f8cc31a762efc0608c7880bf043c211873f0096017c6618d3b03e7595c63c405f821e00dc02f8b610e7e4a949cb8cc302a61f242288495221a0e5469d418f88461cfc63d8cc5224634f2087c0370e124de41178037069e043a061c48d018607cc0c7813a821f362c5de810f1a76386c7c881750459043e6818cc31142543401b86c30e923f6c12080b7021e58f2120c83d11aa1b3469d422f850600da116c2731e9500de01b8dc48377041c325885080ab10441b595f50e22506436f8a16806f0154728803682f305e46e441ab891e040c0e6864f1f0622ac359418f831e082a0bcc7f50ec6000202accc3185e00dc0d5817900aa37249b78d67177e54ac43e888310c6260453d8daf231a206c0c6889b1b7506ae01b805502f237246b3952b110222c40d5881b2c9e340c1fe8c78835754ac4418981270a340a0bcc055006e) (ReplayFast.packedGroup 6 0x28140f1817286530ca4afd4013802a18f434994f5096a150c0769571055a004a1f8c3f1164618f42a290ed125219842b5856f1b290fc631e95fb2ae2039c3ab81ef21da220c49489810cc24e0c592856f1b690f9e0fe801d015a0f9a1a9c5f1291e0d4c27943e7a5660fc41f3467589920404105854e87e30fc433a935317bd19d61f8825526de192c443876b020203ec10580050aa6195c3aa948f16662f8c319807487e34dbc61982ad04aa194432588870ed6039c08080fb041600142a7865700a21364a47861907e218ec34843f19692308c60c815b0ad23da21f3c3f1002a0f9c5ef8b33159e2f8c319803c87cf30cc12a8ad90ade30dc31d8a8307ce4f34318872729a22cfa1f8c25507e2308431883f1291e157661b8075186507f633a81fd0162194423394d50e921484a5f87dd0fae55842ae854d023a0f34853467583fa050e325846729aa1d24ab0854d297e15743b5804d0fae050c03580af000919c630187868cab460425787368bb318cc3188b3e8b2f18c403a450da9ba2af21a1c56f014907f601881fd00c614341a18d8703522ee21a1c50d0c7a00740fe80630ca2165c2ec86550be2192c23f888729da039c08080fb105622cc3b581ef0416001439e90ed0a9e0d0c46984d909ea0b543b48cac8cab194444380e70a4247bc2f6c6330c622eba2ecc467003a11fc31e86510bb217c4325888729da039c08080fb105622cc3b581ef04160014404873d21da220c2a7806711a6260426c84f505aa28843b48cb08bb3194444380e70a42158c8f74597803a14340fe80630ca22e742cb852126c5165e319847f1112500a286c0ad003a07f4031865129da14341f488d321d230cc5108c368a1b19445eb8b3b08b214349a18521180d1436606886f21d22884608442b8c964e421f4c473278107f632880b1002a07f2177c2ef19c50dce38e8765119e2542174c6330c622dba0f2c48304a5007600e8cd282db11b40f240fd82da4d1200ec0fd003a4acc34e401d815a007407e4253934205b6ad29402803b05b49b78be916ee18cc68487c119fa007412993bb0df1007631e94eb0cba335c00e892882db4acc34e92b317d218f457c8d070ade05b45bb93cd1912005432a416d9a120ba40b683f119ae034401042e997d2342424181cb15f2341c2b786f919ea18c4a75883705a6500c66b802102fa078a15fc56f19e5078e07382e713ea59143f685d9277a47c4391913081fb02b407e82bf29ae078a15fc1e305d2338a0f1d35306e6018c15f81e286e7594467182bf97d206a45bb41e397ca336c0f1863d06e5078e6418cdb14f62daa07ec0ad01fa535c0f1874b02ca17e432880152b96184c80f83e9057e1de43388947129e10ac3d487a1203a408438d86cb0ec910aea6b81e3222e1f5c3ee865102ca17e400a83e90e96017c2ae854d023a028c29c87ac86a71354a0f87030fb201a42a641e38ca2119ca6981e30a421e841a982532ae21a2a1a9c35304ba119ca6987a9297e1f7432885210e9215742a682810bda48cc7e290070a1a374a0f1c6510a424b5423394bf0fba1f5cab0864b0fa103f607e94ff01fa05942fc80150ca220ac1f440fd86b23f54683856f15f102b607e80ad03c6394467141e3815a334c2cb8675015a1a740f186c30856437457c865582ca1b0c34e8655125624345bb8633222e2a043e4942919e910ae2158af88d8717e467e442b8d3a078c21586550d6724ac43186898d122dda32ac6610ade2dd4a728cfa885710ac2fb41e395f20734359801503c6195431d8d0883c7116c0f18b768d673e4437c4689a7b232222fbc5f719f919d69598596885710ac0a04655a7a232222fbc7f5000234243f48cd68b2f02b407e8ce2815b02b472885968b8b1fa46874549a79a147e2b78d3e815b02b428f85491a862c0c69f803d0c662e0a2d3cd43103a34fa2cbc0ad01fa346a2a4c0ad01fa09ec68d451f815a03f49598d1a898747ac3899576897f24ac20b4431992e29ec6a343778b4e18ba16ccd870bee35d2056c0fd015a0b64728806317390b6605680fd06ee10c422d881b29a60b6436b443181fa02b428f837786ee10c413d8bc688630ddc2188acb256612fc2b194d10e4e0f9c5e144bf807a2f0a218c27b06ed0f6639383e686ef19441bb8b9f0a4216c441594ed06b20f64354437788622b142618377173510c6328852126c610c430986510b6243744158359215910c600a83d88857122420894e127ad10965108bc283c74cac21881e285b3122486e82d90f0a0d5a056c0ad0ca2394423381cd020a193c0db865485bb073432784dd0a650b5e40d846729a60112151c81b08ce56cca698776815b02b440d84672b66202ca698727008a04962688776817315ac9e340ad81fa0b7425f80ad0a92119c05c8165164e00ec65f880b055a1c9c1ee40b9897e10943198e651256218c05c845927b207640ad8b24817312fc2128e651256218c15180b91b6a049466442a395e22c94092c2a326a102e62b78e65125e218449588630c9e07343178577114618cc32880b929da4d4488b84890c2602dc16b91dd03ae04947cd40b98ade39944978841125624344318929122618e431981c7197228ac0ad8a3126860f7c2ca8039017210ac3e4889329d2165c393895a8b2f1abc2bc875b0eb22334465894711c224f433a8735099e))) (q (ReplayFast.packedGroup 6 0x3cc48179287201d00ce047902701fe01540bd8379002e093c2c484d50c12400c019812f231100ce747803309fa133447091a506720cf408c8f31026e016406a84c704de059c81794830a5e269c807831524f240ea137c421033e3fd40d68f7a849f023c02a8379002e05be18586fc82cf0ce4723827104d209bc7fa8fcd1f72092c83040ff811e3f8a07cc57f02cd032631993cf03ad023e02a8379002e1944047962b1055023e328882b06da0de400b8055016a05ec328833d064e067c4ed80ff2a46023a05ac2b701f2032405a40ff812a04f409f80ff0415023e0cf89db0a421fd422d8487067a439c8ea94d12086477c39e80251c360bac0b7927f056e001407f836f049e04f436e830d011e31cc30b831e85d7067c4ed82eb2312185c7eb42eba9a20bac10580ff0bd50dbe19e80ff093d0db602a83270ca20de400b882b067a4b52193c65100aa0de400b882b090e0cf487390e505b606ec08384492a8604f2186d1a325ca581a185c1072bf50b6e341868510c9015602a82db23190b9e243962685b701541bc80170ca2148487382db061612b442684471f220b9a185c29105cf17e401d42db8ca20154a68873d0a42116c82187df06f2005c873817b05b612b41b6884d088e0dac1b780251f2200ec0cf831f0c2e0b9c0b7810b10a90b9e1ee83b71eca153a16dc65100aa534439e852108b6410c3ef817b06f2005c87282db00761fd40cf91df13b60c7c012861709aa051427795850abe042c31483f085b70a4402a425f841257ea02ac379002e194402a882b0dfa097c16d902707da53d216dc05504be194441586fd06f2005c1f6861884bf194445780558ca20b6c3098f61204e0c9c208836b077a0b6c7b086510c260de400b848708b605ec265833700aa097caf58e311fd63b4c80f81dd0fba1f5c95a82e722aa17943ba830d061605f47e290211e263c943f1876724362f3a265d0e5064f0b6c7b086510c26409c16d803b02f6067c7b086510c260c7e6f48f7685b705ec1bc80170ca20b6c1f6861929ea409c256831f07da18643258337095a38c4317876b064e192c91085db021615821f6d5fb063655c2193c61901463fac74281ad1eed0c7e19b836b2bd61f743eb831f062a21e218fc36b090e116c1f68a170bae1fbc718857485b70c9c16d831f2ae253d218fc6512ae218647eb42db86f2005c18f90e723aa121c22d87750ee607743a78e1b05b60512193d0e506f2005c87384cb064e4a349de44cb86f2005c22d84cb101a1d3c70d864b0d91132e1bc80170fba1f5c0a2449fa6120c9c12789f8822311dc08843f182de16da1eecf7d0b560eda1daca9d12550ece28e8ffa84e309b41388fb91d1e04cca06406f80de026a0ecc4590c660762173c36b08b64554b2242bd8e0e1c2c0124277808a1b5c1ee8776844f089c2f341ab832a06aa0bdc379227e005a0a3c6ab0e3652e4396405f820203ec10586570009005e00b881b00be116c0a380ad002616ec0cf805f002e05ec0c4881b0bf219448c687d282f74acc12a40178026017c00e80ad0bf2116c00b847f1cbe1ecc441898104ee1214208817b26aa1f7c318863325664cac2128bb284ef005c9598277262a11fc72f888313021ecc31985bb0b4a2f1a13bc47f1cbe220c4c087b30c6236cc10dd5371b6d005e959821b15020fc410d85bb08220dac242845b29a21f7caf5873d076a0ecc265897904ee59148f9801729c20af4a9a82e684ef09dc87243f19802034461b43e99ef63dc42568f6e84374acc2fc8c210c62157202fc21b0026007405694d700bd0b56929830480bf119ca5f87490f921f743ef87d705aa437402f85630f65017e1f8834500bd0b5623394bf0fbe127c23983e90f66397c31890ed11a60b5465b43e988ce52fc3ef849f07d2236c46884171841127e60787b3089b18c46bf43f18bb21ffc495893510c6243446e83f127ee2cc4a6e8bca87e32ceca148c0687cf35f4a9b8d808777303460385971821086e00985bb0ca200c4415821a8547194496a41fd97ae301c53d8b3a82f7054c23f86390b761ecc0c4861d28ca19dc1fc87e320f21cec8b2401382f6004c9a98164802702b400e81fd002630a433e82a286af4dbc01042a3854618cc1ab8cbb2c2e01d465f4357854618cc31e835701ea1974a7589291ac212141b5841125e2370a1abc6330ca2370c510807512f61134a91886305825842151c2a326de2ee2151c03b0437463437e417ba56607f2009c1fd07ce004c959801d015a0a8c0bd881b231905ee151864b1036116c3288887271e20243b5810101f61d3c39e87d700ce082c00284f50a9e45a426c817b233a186410d8a1724410ca62ff84b5103a36ca151c2d708fe0a8c17cc63d096a0ca4a7a42d79f22073c443867505f10a8e9b7888903c711fc31e81ef2806220c319863113022ecc9c28bae802707f400e80ad2566004a0b9c0690aa5004e009881b08fe18f415182d7271e0ab42a280ed0e4e220426888b10dae0c2489987572b41004e00a845b0c961dac00994d1231a1f7c7c8872703a2111c71e802f1c360d5c25683bb0766001470784e909ee375c7198e2b0d46144427240138c9611fc328801303c618c49a4940302e6039cafd86191c62127c56541e388fe0fc20b9c64b0ed644cc06f84f7039611fc31e934928061974169892902fa) (q (ReplayFast.packedGroup 6 0xd7c684443b823a4e6436b80170b4e00c43198d0706bf5984728825480630474018422d86be330208ed2b3103653549cc881b023a20845e38d4308764cd43c5904d08121d2443188d5107a34241a0822c887704749cc8821178e350c2dd881b1b6e47147e087c928dd08be9f48d74823b12ec40d8749100a1f543ed94d308765584331811d0e4a04bc3d5822f005112ee9cc85bb10361d2440287c9261635fc5ce8579287a346a25cc15902ba2e5224fd39917390bae1758b6a88df2084640446996f228b45b4424b881257f2081c0ad089e10240818a3b0bf209bc31c824b0d0e11bc46d863111a239742b4853307861d5c4b58bb308634fa45d4410384de02b451d8bc5145a2ef46b540c382060cf4061426f88d210c40198d4301b210c41378033093e18c469684b38e9226b452185af03bd127e01987c117f511a6959843104de00cc2348bef1a3a212c5bd4469886209bc0198b8303522fea137c43104dd11965a387b316ed116e51d845b0bf218e432e893511ba28ec3e086811675118e5ce8bc708120c4a22dcb9f146a2d22218d2b3273210c2226cd7f088f28d46104431947610c4219cb47146a2e72218cbc708560b742b1442b8bf218e432e8935108e2e721cac34102060e52208c7a10a650c1e22783da80eb207403a428f88e60c1a062c345018905a61478168877f193c1df43198c9e0c621f8c635285107c67b081f081b7036c0c243ed8eea159a1f1d4f52a590f7e018950e861b11d41864101820210aa1eec01d199d005e1bc801680270de400940358fb600d210fc631043d0f5e32584688797194435443bf82d612ea18cc1cd06310ede4118a2881df17c407743b595a208e459a43af986e18ec1d4cad904722d1a1cdc45707350e9e2b78db2873f409c7eb84ad20450e0e1c2838307bd0e6e318816106d90dbe37184b886db18f41da865c86a754445ac4333986e1eec61443138c760c4a194c4d318cd0c9e2038432863f11b4a5f87490396064c33f93d484c733b41318da0862f3e44058431388ee11ba186c48308fe3392175c01d22a2336a161d3830eae0b0a160c4770b1600cc5ea84530c662584a89849b0ad6058446a8bd917b6218c16042d98c660b6432e892b10c60baa101c3d7029a475a0d7c6290c5a06ba005c7fb0906080c00541f388a60f842e081f285f318cc5a342c1858257fa175c52b2c210b4e59d9151180d0ade2dd827782de0e92138d3eb1ae909bea5e80ac849f113c495893510c623741274265a7a2324a127c78d0d11092e239847716f107f60b78bc6838b1af40c9417b993e17a46a3416f8fd22e420b3d13f0159050e0a18b5c82c757a4a6d41438c621edc98c8ac6826f1144908400baaf6002ca1740ff8cc219742b785ec81ab1fdc5614095987e2d649ec8ae4811f0ccc1588316806700cc2318379002e0ac40bd8651011e4a8c00a833505621d348718463297e2a04a5b83a7075e184c424408f80660de400b8651056253b488b875507c60cc42b84055a68a0f1ca01958f05a5013e9598520806700cca6b817b012a4c5402a804f0bf200cc0478f6108ea0be204ac055009e0354019865102f617fc2fc808f035214845d8408f86a630a202ac0d5009e17fc32885211afd013e07f804f035200cc1bc801700aa2f1c98a8f0f011e18c46db408f83522f1c23294eb23de039cae781c50c7a197449a88dd08ea0b4c0be808f06d651f49ae4055809e03fc06a803306f2005c02a8465262a3c3c04a863108ea32dca5f8451073e0ea46248d5d09164bc4ab7409581aa0de400b80ff009e015478784750c7a53ac32e945f23de0b4c49a87e301ce05f446e95cf038a04dc047c9cd1935015632880550a42158a02ac1a90c7a197449a88dd08ea56e45b2404f81aa364c07f80d50066013c98a844d011d013e06a804f0c662e72027c0ff29d61f0407f80d500660de400b80550396119498a8f0f011e18c46a38d79297e0b6c027848b06d61f5c1d480950ae9023e7878163262a52bc2418379002e0b4ca0183c702fa039c3f195cf000a04dc0a1808e826f122c125868c80ab0354328852101fe120c31e80d500660de400b87b70e9219741699345078e24ac0be87570fc6218c9038055077e077207fc0ff1e1e058c98a94af08ca00cc1bc8017297e0b6c3eb80a7240e019c84884f881ff03fc0bd8c3681ff03540bd86510a4218ec2ec865d1256218c0fe8b4729ba308207ccf9106ad03569598032816b17fc908408f8ca210bc0478d491a8e353c31887c0811f3c84a7588830c6226046bc90571b0101562188b86806700cc01880331036119c404880b0e4e0de400b808f231a05ec24393130966439c9c3884507f20e6c40d82770dae0aac214844b28d6015204ac7ef22c9023e40d918d0651015612a8c6b2192061c6284033811e00cc289805506f2005c04a83cb29e902561bc8017011e00cc28980550ca20f2c34c40598b521542019c08f06f2005c02a80b5006617c402c809501f205ba02cc08f00aa406c019865306f2005c07f8339067a05ec747805901ce0c4c7e6918d291e4d8c01682651ac901660478e8f006617c402a8379002e03fc27e80b502323cc409b805901aa05bc2c484d501f2400c2a3853f000a131ca41807d134d00ce07f808f00aa13f408c8379002e0bec8138033026604c429d85311de2) (ReplayFast.packedGroup 6 0xd0c1da8bd28687001c01e863306570ebc59942d583de0b8c16a430583de059416a80a5006230ac5f1888b0ade001c5a486330da6128428c42d5814a00c40f7816505aa2fa4003856f007a2884240875d0c6225fc4c08c1b17b622c446892010cc2039cafd867085ab00c461b41ef8062029461b8be90ade001c510898111a23972052cad9006300cc05280311a0d03a624187fb0c7a072400386310be615e41e39403268a224c3f380e906e500c600382d502ca00c40f780a5060a0d0c319832b16e24eec5b686b3087d0d0e00382d502ca00c42b780a50c7a197c49588630d120cae18282d505c50c1616a803103de0294182863105d208146774305800e15bc241801d0c7a197c8bb892b0eae218c1818175209a00743288b7116de55c42ff815d0c323d4a181c20500410bbe0e5864b2ae227bc195876b092e02ac06f81c50aa9081610295de85ab07bc018856f052b001c88541ef9a12029616a803129b2220c4c080a5000e555c0f7863301da4b9c3f1830327061d5c876892905de17c407a800725ce1f8c14a42ef800e19842b582e3176e2e94304829485ab00c4a6c88831302001c052955703de18cc177830500620294003818d2aae07bc30e800729b243b449495af10fe20fc4348881116203b423f863d1a7e331c0c482ad0d620b542e34305a1ba1092181c6311b6507be01894d91106260400380a527061d5c07692e70fc6555c9a481ef0be203d414ac64b1f223cfc14a830183a2045a177c5bb01e907be003934929b2220c4c0955721da24a423f863d094a17e41e283811b51029601894d921da24a443e88a5000e07bc6a080a50c6618c45e28db5087e368c1a393e92312332439380b708aa4daa052c007269202942b58da3094612842fc8dc083df00c4a6c90ed1252001c1a1856f0c6619840f784b504420b8e0e5809a8443001c5dd843f09422ea20f7c0071cb900c657c8b03165e0bbc0b28b2703de2bb422a82ad006218c49df888b164100c600380312776222c58d8ac90c0602460ac836c8063001c3fd847f0c7a072459085ff078a0e6c7669641280648444948ac91ad61d5c07383031622149422e81cb13de121458d8497211a088417183d10062105404841ef800e2c9c23f863d260e260444188d103de039c1808631277e072c7c88007164e57ec9fa858d162d0c0631e847f000e4c1c4c0888303de1d74a60817d02ca2c9c03a85f106020c14315943b2672053471c43059f222c9a180c5f101ce001c593830127e90bbe5978b2b000e1d740c494c085a3113c1db42cf88ea001c85a425580662c0a109c409000e28d42fc80ea841b001c2f9839a83ff18c400384170af217cc962419f8bfe0a1a0c9c4a1174d05862038ae48257218c25f4125829605da075cabd050e2d1205cc4f30942523a04dcf91004102060038be90b162dda03fc007147636fa02bc007010203ac2cc40458bf203e2009c00714761192003c0130ca20f7c40d94d50026001c2388d1a802700cc00392b30b4d001e32880b907be02e41bc881b0ca21184ad987771012049436b804b000e09542218e0d265619f48b6835d0bf25402003c0b9024a1b5c0e5805708c2206c40487c92b661ddc22a880b0e9e1cf41bc81e70c7a001c19b8ab529f60fe426383611e4217bc0c384b110fa220445c88610722054c0ef80b70a96004c40e8193263d004e05c8013008a372c2b785bd025636dc7cc8da500fe08340cf40078172206cad9877706ba0844009804501060de409286d70096072c230880910161d3c73b81a1013601ac0c98006824b015c05c8461103620243e48013008a41340b0887306ba22ec19b840129f6131a02bc81b017256cc2308013008a1a7409286d700ae227c12a4057817211840098045024a1b5c0e5881b2b661ddc15684551012202c3a7872706f2079c0e494d901da11fc207887d1102229443088b1059a0b44157830503fe084405b86d506ba077c16785e90d2a1d7c263836306ca121420a89cb0426064c02b91f2859f02e400980450f920de46e581930ade184433e8da50d3e46246db41618172206c40595b30e4e1ddc05f82cf27b1049605c881b101656cc3938124817310f440d80b9266a1e2a05cc43d05de206c05c846f0676569a05cc013087a417c40d965909a24f6443988bb10ea22a443080bf28de1f243a4845504223754203837b072605846bf93e9017235d221ed5e305df19bc17742e787f60b9a177d2b305de206cb2c92b30f1612ec2688633277221bc87694d90026206ca69946f09a610f44108c0f0c9e531436744d39036534c21e946f00265314367864f186d13465ce8821178d11be2378c58899b08449c644cb90c61a5a25dc0130ca24acca13440fa9b203b423f887a86bf311446942e7889e5732018d09f213a147474f4013903600c41af80130976169c25d835f1036132c230936f0fe61b5c40484c708ae41340ac87c906c20ffc207401380260cf41738012899713341ae840b09951336266835f10361642266c3f909760d74265c35f08c2206c9b795b30dae1ddc4048457209a056410887c925ed131e6b6881d1ad512ee959835f806219441ef835f104210ee0878dc286bf19441ef80311b0e043eab08101021d0476083872a8063206c328811d00624cbc1ef4031823a4e6401880170dae169c319843b103a))))) (q (q (q (ReplayFast.packedGroup 6 0xf6c619407f800e4b6439380d923124dbc240863b180a02046068569266d01d6018863b003a001c00b807f0bb203140b08bf30bfe056c03a80c90a562fe20b0c4810c76001c82684a710de218c874892b14420f1460f92b3180d03162ec84810c762cdc59f85ff007e01d459d92b3168901fe018801d0036005c03f8bf30c6217fc03a816317f101fe06c936f018a05b403f40c58c7618c46039561089e0f6c60f407f890218ec03f8c1b007e302203fc4810c76001c13785f9077601d401f8c1e806330dc00ec07f0062007400380c5003600c403f816116ee001c00d814300fe00c400e936f01b246240f18cdd19d255843e186031f2a33ea0f1c01d000e09bc51a829519c215a466c4161890605840f1863105d205b467741e38906058431e800703c608bc5ba8b6f16e217fc12941e3a6de05b400e8cef007e33720b0c01d000e561c51a863105d24dbc66d407f803600c4003801d26a6322c22a807f16f20584319815919fe0db40a18cf680ff001c00e936f02da339451a8cfe8063006c01881f3059e01fc0f180070352001c137863d25661d249a9810f19424fa416c41e3803600c40f982cf00fe005c00381a902ea001c13786512566043c6bc8613136d01fe0f182c1002e0b5c69a8007209a21bc874938500fd078e16080070c66005c0f780bd0202192c44388630ed6039c07d92cf041600140f1854f0bfe180c26c8d1e83df18cc2f182d51a4e07bc69942d58c66001c22b904d06da21bc2ff90e9270a36a2167c1f30062006c1678007003609bc21d42cf85820b3c16b8dc2859f005c16082cf000e040432588870ed6039c07d820b000a078c2a784d90b250b3e0038d371b5a47141cd42c18c66001c3d941f38062006c0f9822f800e09bc0878bb883e707cc018801b045e0b0400d822b9772050e11581431f210b0644c888313021092117c47f045e0a8c32580070202221c3b580e701f6082c0f180050a9e17fc30184d917410a8e0038bb707aa2eaa117c0070f8206248d585ec83e700c45e34143839e017a018c01b0062020400d803101b24dbc2a7865103be16bc41593ac807f113c0a14031806200fc00d41638506006a01fc28326de005c0b1803f02da07cc6938d330c6207ba0f9c63d000e113c20483db2bfa0f146d4403fa6de058c0b6803e83df17fc03a403f8ca236146bc842f007d058e00381630f8228d40c4863129821d746954163800e1f0444c8631110626041f3403f8c6201d2018c01b006200fc040c0d9096500fe003801b006209bc9b78017007e02040878d36807f001c137810f1b1100c600d936f0396005c018803f009e058c7c88d3682c7006c00380d903961f0c46d88d101733e440038dc1231218146ce404f9f22362201fc01b002e00c406c804f010200fc69b40818036001c06c863d0f86236c46883c5007e36b2027c0d926de362401fc52703bd00c606c936f006200fc0278d41059e15a48c48d24807f001c06c936f0c7a077c3d98899031217e40a9861d10fe43b4434883f125206f42e386612312142c6bb4031800e00fc02780311a5d013e0038a34807f001c6c080318c621eca00dc08117d200c49598163000e00c4040803f002e1204027863b003607bc05881f3017218cc00393d10caa2f5a0f9cb3b166e2ccc11084510812168a0f7c04f000e07bc319814721b20b020a3c00714762fba00dc481009e059400a81ef0c66006c0a341ef800e10cc59b404f800e4efc55e8ad32566129c56a401b8e9a194402795bd27d22fec6078c170ad6006a0a3c4810c72001c5a39453256612bc607403f839607bc04d81ef0062437400b85bb0ca217e423687492cb252fc025939722da16243bc8fad06223f5c80f803f0f42051c81041ef83e600840188017039611b4a5f93970a7a07ba0f9c031256600c404080170b76001c15192a5272e1f240a981ff089a2fca0b1c081186d058600e800714762de2062d04d1476218c05e8cfc814b1d349f4408180620b5405292b315f2020467140a585aa029401880c502c24acc003847f0c7a02c49f5816303e653644418981102e1d5c110d4c51e7d07ce003847f277e582407e4163800e585459794d9269243b431989290441058601892b30062029416a8007018a11fc31e874902c2536487689292b5e058c1174161800e4efcac340c585aa029431e8031000e05943a595bd2b960314a6c90ed125256bc11794db0b16113c5c140c5800e0594ade95cb068618f49df8acb16062c4c227921103e603140b043438c7a001c5978d9329b6162c2278b84861b00fc0a342d5806202942369397041b1d24a5f85af0a99050e003841a814b00c410682d5000e0d741a192b3061a18f40a182e9298a0294058864b2bf61e242738e668287001c31e94d9068e43b444180b1125226041b19349279618cc0a14363800e0e04a7a435da56605940528347800e53648768929082e35fc2c58bb086874acc1a18007060a18f425a93490cba00741278ce486870c140038165002a47149a480a4860b18cc3188bb285ab00c49598651041a0c3400393bf165e00cc37f81750d26500c9a28f5301ce1d5c79f8612841b00c43a481cb0066290caef867b175a083432885bb1ec2184c0c48f76841b00840f7c64b0d9d029600e8b77041a33d2018c03118660c1431d81ef02ca0294018800705aa) (q (ReplayFast.packedGroup 6 0x15bc3604173a7322cba01ec771007905be22f81a48227578c001409d842219447b086131f5901b631d8003000e0cdc142841504860a7c15085f900da043c29d809c821f0cdc7eb4103a27e000a056d2b3090e0cdc20a8243053e0a840f58349096e1fbc38c89f9057a14e4192871f0a9901fe4978841125243b400184870c7a001c19b841504860a840f586f1253608fa03ac0e3036a1d548964065870e3002027c30b152500f63258f3f022601d200dc74b07460ac419a8f8103d1004e3ab80e705dd000e01e92b300ca013c01e8003002602b400d807f018b043c0134065818a013e00985b1007b004c00181cd000e006c31d804f007a394403281031f2205bc0b28cfb16e208e4642416f800e17e40328003009e004c0568a3b16ea15bc330892b10c611a400d863b0206060434441038006004c05682e902de24ac431904d020505be0018007078a0afc32f410380062dda062c003002602b40038a3b16ed0196009803d1ca2013c00d863b000602b40e68007157e28ec8268b2710c63e4449583c515e900f6027801b0006004c05681cd000e00f47c8807f147617e40328b750f8a2daa03fc00719ba2dc423b807e80cb02b40038a3b157e040c5b5403d809e006c31d8003002602b41748065007a33cc6708477007d0196027800305d2004c32780ad039a01940628105078618bc2bb80c90a9a33bc66e8b71099217fc1c440c5800e2bcc55f837d094d019600182e9002602b40038a3b0ffe092c5b5404f80260efc00981cd015a0de413d90dd00ca013a01ec00305d218ec00980ad000e15bc32f892b10c60bac31d847705a1006e6848003818a4acc06280030232006c00981cd007a3e440b785f900764e3c1ec80f482df001c001816f087e004c0e6803d018a09ec244801b090218ec3fd80ad0cba198431086330ade2e9423093e9231210943aa891d12f62d8c116844a807b004c062827b0006006c056816f0ac6001c31d80ff0bf20f1421f8481007a1ccc6ca8da90b8641320b7c013018a09ec00d80ad125224ac8748863144241345e140c58026000c08c801b015a073400380c502de3e440588a3b0bf2009c0038173087e19842b78b9b174a13149f491890cf22d8a0b7c00302320314009802700060464062801b090218ec00980ad000e05cc1e280ff0bf205bc058816527b60e041ac897b1306386446e868102f505ce494892b126a43a443188dd144241343408b9a818b004c1df80130b6203120b7c63b15260c1c25240c58006004c08c80ad06f2073486e804f86b2013a03ac55f0ed613d431780df0b0205ca001c0032566000c00d84810c76004c056800700ea031429982dd0eae3b9c4bd89811306218c46888dd209a0f143408b94818b01d40018027002501d603a80038036120400980ad000e000c319904d094e21bc8748a211b1e394459540038026000c13d86c48007004c0e680c51f22000c5dc80c50006004c0038acb02062e72001c013039a001c7c886511056193c00d80ad00ca008441d8a2d00060d64856862f0c2e4fa49ad83190405000e009806500062c2a062c6511056006c2408013015a0de400380c502de1e7c151416f8036004c0568007159610ac08187b6818b006c240863b002602b40328031964618c401f8b12802f0e1c3fa800102de005c6ae40278c9e07341d894c511e606da00bc007002d006e009801b004e09ec05681cd1f22370c0038a3b178d009e00d92b30062006c00980ad06f2046401380c51256058e00384b50cc204ae2b78dca818b0de431140278912117c899932b223a130a00dc031004e006c095407f8c66129a00dc07f018a009c0188013015a001c51d8b9f0e92006c127843f086104ae08c8013039a0c5a062c0270062046400980ad039a01fc062831680ff01fc013c031002602b41bc8007004e05d40958f5d02c61de47a587a10f521e9c7ac8f551eae1a84365871b28c21cb20b1c119002602b4062816502c30d647a5412b82ba05645d940c5800e28ec2fc8b9f0f8a2f12013c02700eb16c4009405782ba07fa013c0310232004c05681cd000e193c86e862f0aee009c058850f0b26015c6c88db51b4611cc22784090695015e2c98013015a001c2b78661125e24b449a886110d223742098d811aee05742ee861107fe039c7318d4e804f17e401386311b021f146da40278bf2001c3ff892b125e24b449a88a5121a210443488dd082636046c88ca902ba07fc2ca856f055a11543e487cb00ae290c39382af059a1e4c1c187590eb606fc0c18026809f001c328882b275a4da40e283ca8063004c0188e51165d00c600980ad039a001c018812b018a01d4027841311aa218c8268f911775013e00981cd009d01d60568007147601d2062d3bf018904ae018807f877e004a018c013015a0734003803100fe0c14062812b209a05644398863121e23542098d811b1217fc326810f0786174a095c013031e2eea064c10f110d03160038acd0b362c5203fc01300ca00c400980ad000e2c545928b2708e61a1c28788db0b622c7c46885fd165900c600980ad000e18e451d8031273201d60818b9e80632c545928473003b18c401f401b89261ec4009401782564542009c01d17d2007400b8bfb00360074018807502860be400e8c29002600c600b801d17f601d4018801d0036020431d807f089e) (ReplayFast.packedGroup 6 0x2b6a018c003227e4eda016c30b1a3d004e9cc81030062004c0168033007a180c9f58d22807b00c40018013006612443bc877108da1d24a5f804b01bd00c60018013092200b40198007006200f45fe8bf317aa18ec23b86310bfe1b6a01ec033005a000c0098491006200f469680450006004c3bc82fb01d201d201ec007007900c6016803317f6004c9598031005a00cc0038d13272e577c31885ff029253ac0568d0a8027004c02280310396026c019802d17f600b4019851f052901160168254802700b4019801321ba015c31d847700ba0c0c0168033000e17e40228929126a43b446e90a12b722f5202ec033005a43740038ad315fe2ba431885ff026d015e0038bfd007b34bc3a386310169004e00980310066081431d80210bf200f4022c02d0066001c1e286610ade34aa01ec033005a24a487689c717f5004e018802d0066001c57e8ad316022bfc24186310bfe561ca018013134100c601680331a8500b60018031007a020403a80310006001c01680570c761024227896b0eae00f40198491009611b4a5f87490ef217e406f403d8062000ca5e800700ae18ec016868111b623441e28031008a000c223803d1835015e0018031007a11b401894bf0f9200cc001849100961d243bc804500ba17e402b90430faa029c06f405d80420e5461540578006015ca5e8c2280634e6401881cb1f22001c0168021006217e4249817a80634e640b9800700ba18ec016868111b623441e284770926008472e83a70061017602e802d0812011405c8003006602aa05ccc23186a067c56d40abaa2a02aa02ec02d0812471402e409d8066001c3f5405d9b960a1c5974045808a017404080b8808b000c02e8491000e18f40168409089e4ffc46d88d1078a234c874847526be039c0d88a35006602e406c83410272011404e8341089e355c65982c301b6599463240b9805a001c001805d146a01d601e802080bb001c0168409089e4ffc46990e90c7a01d49ac87e312d61d5c001847526be039c1f0817d092600cc328882b0926017203ac0f901b201d4003802d089e10249ff88db11a228d40e580b881f301d4003802d146a0b8a04ec007005a18f4204844f00ff25ac3ab84750aae4d7a03ac0070c7a00b4204844f27fe234c874847526be039c1f0817d092600cc0018651105601144b593590eae1f8c02ec6ed1fea393420e4045805a001c31e8409089e4ffc46d88d1078a36da016c07f256600b201ec1cb007900b603f81cb005a0114016807f00ea072c003805d013a35ac06880f8813b00b40e58f91000600b403f816f00ba05a49b78075004230cc036c9c70872062443f85c918f9017602e8169005a072c7c88075000e01fc9b78021145a15bc330892d10d2000c99581530386314419b8fd480bb00b40e58f91005a05a4003800300ea01fc2b78661125243a40b7936f004200cc86e8295009605ac0368bd1000e1984496886905ea0eb40e1402d82d202742ff8db3005a01fc2fc83570886000c003805d291e53d41ff818707d2488412f402d8ade01fc2fc835708864dbc0b280750066000ca4785430872012c957802c813b000c89f8173030643745f0807f0066012c3288613000602740878bd0830705a403f807503060d5c31d8003000e065c49483c5087e19842b78d9526b6097a0cbc64b000e117427b876b0d1d060e0018007145a1f0414a89c7031218c42b7887f1ab621a421c86b118d105a603f81690bf20d5c0e58f9100fe05a49b7869282d305a403f936f00ea000c0038183088605bc0108a2d1615063eae38ea1283d060e0b4807f26de072c7c8802115b201d40038a2d21ba01fc9b78003052a271c0c48b2b15de2c2c43e94c10872229445c877d0ae62b920b4c003227e01fc9b780750066001c0b48b2b16462c7456c86310ad2120c3e089a10e62004e009835682d301fc9b780750c76001c5918ad90c620f143e089290a4a0d5a027c0030ca2013c217407f80fe000c0b484910ef200cc2368749297e012c82187d5014e04ac06fc0df272d04ae301827081bf16b42c483111f5a407c186902080ff05a403f800308da52fc06f812b0232060a095c12b072a2c4a095c283025501fe0b4846d297e01fc08c80df03070084019831e81bf1f2402b8d7e80ff05a4001807500fe0a0c9b18033161e2b5435280ac81571934247846d0396143c7c183ed0ed618bc24b8197015648fc06f85810aaa1af42ba4173806608120b4c1690232072c0b9809b02e617e4003817b8ca220ac2d9417382d204640b980210066072c328882b275a07149b441738b76001c328882b0df905a69cc8b1282572b5458385ef161d02b62418003091618ec01980070c620f1402a892904860e8203fc169162501d603a92b31b2501d60b9817b025601fc08c80ad0042110c61b863d0006046403a800703060f1421f8da5199636dc6b6941f2b8e11541ff83611e421f2469c4183925243b47908d6c815b000c00385f90cc224b44348fd5066e35b40e08c8080ff046403f8021088630dc0e58f910c7a00cc001811900ea012c00384b50cc224a487680ad1b6e087c640407f9b96000c03f818302de30da0c1cdb70b76194430985f90066000c08c80750096001c02b87c9073d01fe00385f90cc224b443485bb0066000c08c807500960624358807f190105ee0b980071b22))) (q (ReplayFast.packedGroup 6 0x1c3498f610b164f6ca474091a6c604ac2fc80b126c601fe003877e8063002c018801700af01fc00982e48063005c058800b0026007617286030325005e2fc800a802b002c00380230c66115c2fc904d02b221cc45d8d930812129c21683910f92585425a941f1b85002e0058633002e18ec00380aa8017005400e80170016001c0018013006203445dc8501168d00c659c850100622e3200bc00b003a001c00a8003002e18cc826887310c622ec46a892b0cba18dc02b8831080203740be87c90122118419e89dd101a0aa43a78e1b037502467c18c1080af06ac60140178026005c001403183fa0e92005c015023200c402b863d0392000c17d80070c66115c1b6865d02be055c494892b0016132a02bc01500620074003801301222ee402b81430ac502465168b908063007400a8007006218cc22b80908063000c003808f0c7a07240098b9316ce0d841ff94eb1e4211ec0c384550c3e21fc441843507c2230c1558b9f079e121c19e8916803b001c018863b015a0072005d0ed001501fe009822a80bb120c24590ed21d208a440a8eed088a112415c87e3049a15d401ec029105d00760018015003a030c00a80310006023c00e833d00ba004c001843916ca06141a9401d802a000c0ca803d003a00c400380150026000c04a834100fe113c340840911a643a404e81431681027623b82c30846177a04ac007002a1944001882b10b501fe0098143172d00f600a80070026000c0ca8432803b000c00a80130ca205d401e801d00ba14042f1803f8c263d4a00ec01d0006005419e8461007a004c0ba808f006210e49b9803f00ae18c45ae951116a1015e241800701f900fe5af85e3116a2d4a00ec03d006218ec00a8013000600fc53a8b9708ee007201fc031007e00c400985d9013a2cea01fc63b0026120c5d88b9d0ac600fa00ec013175600745cb403d802a000c018803d00ae030c02ec013168d015e00980070ac61f0201ec01500060654009800708b61edc51a85d88063008c00a80070006115c319904d02b2218c1b6892b0cba00c453a8c3680630654154401783562d2200ac017000e00c431d805700ba02b40098007007a005403f92b3012a026c4948661087e15bc5d284a1176d026e00390ed1e422f0c5b28bb926760eba04ac013172101fe00982b6802b004c0b2801504ed0176018863b000e02b400b805705361074710831700fe015c02e83ff00db001c328841d2a0901760098b870812035202bc0310c76001c05680570006578c00b803100ae00f403a805d08c2004c001952126e601b45b18bb716ae15ec1088e150ff101b600980070ade1984495886316ca025420582110b0e544202ec1030026000c02e806d1689017600980070ade0a541954057806218ec00380ad00ba015c009800300fe02c4040c771044101fe0098003000e52f4219405d80620174009863b002e001c03f80b10af64f6c040844f08ee102434380eb050e0f8446d817d11a2235c21f8ba48103004c5cd856f1c5a1fe203fc00300fe44fc009821280ff004c0018b9b0ade0a5489f8b3a803711ac00d405d80264efc04e8ac480af11ac00b80030037445c26290430faa029c00d403d80262b2a018c0170006001c011863308ae00c4230805d02b227a4959836d007a15bc61a8055822a087201ecb2726762b6a018c023007a18cc0038055006215f402b93f90f7e327202bc633000e1efc586403d8046115c31980170006001c02b805d209a05644f492b310c60db4495803d087e15bc6d184a11b81015e319800700aa00c402e80b127b6015c2c5808080af001c0d48ada80ab001c51d8164808b118402b402380262f1a00bc013000e011431d8055002e05940118493089e02c420483ab062625ac46d93bf0eae234411080fe8047011431d8055002e02d40b287fb0026000c00380230c4218c43db93bf17562e2c5ae84872566118423e836108aa03fc49490ed118e54ac15585d90cb61e02011c013008a015400b863b016a059403f8bb1008a18ec003865d125a21a44958863125243b4009805502ea02d400180230c76001c32e892d10d205740e1801300063d747a58337095a2d2c1ff8f4c80472b0ca9586b72b8a008a03fc00700262d6c22a8462802f16ec009801680ab011431d8013000e026c05a80550926113c04e80b127b61764204807e816b001c056c6330157197449588632099015604d80450c76004c00380550f6e4efc95980ff125224b487488690159015604d80450c76001c32e8929125a43a443480ab00aa4acc056c01302ea2ec40b2863b0026000c003815d038602b45b28b59178610e41428199075102b6003865100761fc202ac63b000e197449688691256218c009800301624f6c25c82d30386120c02a8243169902ae009892b10c61e9204ec477089e18ec00391808137001c51d801302ea16ec00986510c262ec40ae8f5280eb1184001805785620cc49a08374808b004c1828045089e015c03a904d10c6235404e40758026000c89f807480af0114227849300260c14003805702ca02c49ed8075209a218c495865d0c7a4e7c040cbe308124fe203ac00724222d2202ec0071475011602b816500624acc02288631256058c59740318026001c5cf8b15195200c49e8405780260c1400386390cba24ac431804580261e3a01ecb272a2a) (q (ReplayFast.packedGroup 6 0x218c90b81ef08062e9c4198d9683df2e24a6e8d5081ef4fbc07b41e99aaa207c1538ba683cb39446ba41e3903e36920e0ce51037706ec9818bbd0bed06ee0dd9303242e33d20ddc1bb038207940f4957f02fa4f6c981947b03c62dda0f5c81f1a1107a60e083f503cb4c0c67e41e388a633b466b86010881072626d8560838316ec2c493030c9207343bc8e55020a55fc21b814d23ba20320ddd30319c506ae2fa840902ba17820c1c1e3008901be00d81c1037607240d5833100de011402a8183010e3e940f1c211005101be00d81c103760724198808700de01540228029017e102c266406f8376006c19f81c903560cf402a80a700de07ec1b7921480df4e5c0378a1904ce12f41f941db8062076613d80a68383070400d41c9867a0cfc0e2c4ad011d06ae19f833103564ddc97d81c1017612ac40641c1867a00520d5c33d005905be0ac912b035503fe06e816f01fe020c04383dd02b2102c0dfcf4d1cfa094478841bb866e4df400d414d8c8e47040a68564836f191c8ca8e890a9906d603b81b1839a0c020d0ce011bae069c703406f834201ba0d7d557003506ae1b08159283906a6005840900520696043819f806e0052001c00304e5066e001834c806f000c01b41998006096a0cbc003272502ee00180ba832b000c5b04193800643c20c2c0032939021e00180868307000c704417b800652120bcc00328ed05ce0018b0882df000c57b416b8006321a0b4c003171d059e0018d0c82cb000c6a941638006352a0afc0031ad1055e0018dba8293000c5a1414780062ffa0a1c00317ed04e60018c0a826f000c6b9412b8006323a08ec0031a51044e0018d168223000c69e410f80063262084c00317b9040e0018ca281ff000c62140fd80062f3207cc003189d03d60018c5481df000c5cc40eb80062e8a074c0031701037e0018c7a81bb000c5b940db8006337a06cc0031b8903560018d8c81a3000c68240c38006331205ec003195502e622c8a3e816b09f46b78437223a0422056c45325825372055c00307a6004a053c003177d027616390928137207ca1583ee812b000c9b0803681230dc407783b30a36145c860408f800651c2040c003194622f468b407f80060d4203ac0032a6101b60018d9e80bb113c1944033800600ca02bc00302f101560018c78809f000c6b340458006330a019d335017500c60018c2e805b000c0438b288053000c69d40238006592a00ec0032679006e0018d02802f000c6d7401580062ca2009c0031b91002e0018d8a800f192c7c88796800700cc001801b0026047400580070036004c1378d348027006c00181ab001600a45fc8015003a008c00b801b0016004c0018651020e050c185864b17e605d45f886710ac2056c2b492351ed1008e00b800b0006001c00d808f17aa1164230833d0c6619445fa80d129ca2fb4495886303b24d0c0ed815317e602dc8218107004500a600b800b005a000c003801b011e324422c8029002a050c05e96631a5500b6014801b0016000c01885ff0c06050c0164031802a00a400380170c660792014c007002e18cc00a87c1001634d2011d3670aa646240d7873d0c2e00a42da401d8016001c00d8017003a18ec001802317de11dc22981110eae041c79f84af0bf22fd2011c0170c66001c00d800b000606a424187c11a3234540a1830b1526094a00ec0071a3a06a45fe401b8062006c0118017008a007402780b100260204001404f8c76002c00385f904c9011600b80230036002c001800702ca0114027858b228e2fea027c633000e1f048a38146808b005c00d800b0006001c57e81a9228e2b62018c1130035008e009800b0006001c5828b851a3a162c89f8bfc8037005431d80170016001c00e801b0a92324a00dc01b08c2005431d80170c66002c001800702ca0cc402287550bf2171488c865d078e02dc4da401d80162c0a00dc0170016350c00d801d0c76001c27582391a3100762628c8d0a0e324200dc00b000e2bf40d4816715a5005e009800b170500566a1800b802a001c00b8003067a1184243800b003a115c0278a3b209a21bc0a180072086000c6e1863b035630a402e91091ac5005e00a84610006121c005801729de008c00d863b0bf2059401880550c76059402b803080ab17c4001865107c6192c276825f2ae257ec3b5800d0eea04540cd82268037000c25a96150bf2059400d402380260b942fc816517722d9422a8603174e2e441b083ff013622dc0c74017802a000caf1800b004618ec00b8165003a00c402a80578c6618ec00182fb000e4134301886f10c624ac32f80570ade128413140578942582202ac63b0006001c32886930a860f8c9ec82392a2a21bc16287408063001c59380f50472585a00ec0130016005c00e8bb880470054230800b0006008c25a961500ea17e400dc01b0c7a015461b401b8942001c5938cbf047203d200ac015006211dc003807f0036002c14d806d04de1d2402b8633286e38d2036c01b053601b203fc0130016005400d8031089e18ec003829b12d601b43ab85f902ca088405840318036002c14d9363025601b200dc01b00620054319800708ee129a027c0030ca23d8418583e28037006c005804f0286335200dc031002a002c00180070122025400d80b127b601fc9f596090b1613ca00dc5bb107613ac00d9616812b) (ReplayFast.packedGroup 6 0x1b1c37790c514cd047684684fa8127320440f8c7c811b024c04680048123087c04841138c4e06e40d68f9a812302442a3806c821f303c40f8c36821336cc0ad8bc28207087463e40ff9b261d7499340f782b635fa07ac6bf236902ee40d80bb033d03be043802881d717d46bf40e9809e0ffc01440dd83fe07f2044c08900d9036e2a0877b00d9035e3bc8739004d034e0c18054817b445c3aa846b0aa61534070916b03d1022e9be803680db01b465780db01de305a036cda501b6305c32180e9163a03746ba806d01ae2e9c229808b19da0f6c0698da0811703a458e80d701b6305c6d280dd1aea02f408383230116355206dc0e901b62c72074cda501ba35d405e847700da03a45d3845301d6368424d88d311aa4b244318c17078233b41ed861b277257fc38a8cae81df03746ba8da5017a11dc036942b2b7103ae0748ba71b4a03746ba80bd08ee01b40758caf21b202fc31a8d97104a46340f28d2281d7034c03640e980da03a49b08da0816b478432381cb0dca02d413f40e980da191c6d280dd1aea02f40748c172592234c37983ef195d03a606e8d751b4a02f423b806d227e33b43ae90dd195e1144adc82ad11a60f24372848d1aa903769be806c81b701b407b91e11b42073416e957f0ba2185206ac18b0806217a001c003047203a205ec06d26c2078a045c39d189102061de877905f613f412e870d04863ba476d86d1047643ec49e959925fe3b648e98ee080bb077c0f0956d00d607e2019c0330226114c0744033889e115c0774027833e059c09480d9017a009c019800b0102021c03a80d9009e0d840c9884311b2218446a88b911a622fc204846d2cb252fc40d87c900ba054c0ae81df016e048c04281a71212007400b818f00d9020604380ea804f02f401b816702520364043808b0102009c0a1408181b2020406a8169021e02fc0c981e481ab036401b80d5004e052206ac0d9010210240aa80448103021c01b8163020603bc089836108aa076405f815902de020419d80db08f203540b9408b810e00dc045816301de044c06e83ff02b20d1420c81bf01e9022e04380eb010e00dc2049113068a0cd420c94a91c4603fc11a93350f42015c113808b028d03763a5846b010e058c09c80ef0226071c22b815906c2451c06d847901ba083c17882f3055602dc0ea886f118e03563fd80d481bb0d841ff8457118a30ec0b74033874600cc3e4881b049604e40a3817b272e021c0a98143130e443434340bd82ce04a406c80bd01ba04241208087028504263a580dd26d2206c52180e706f21f249cb81f502a604e402e814681bb021c0c2841d01ba3f3a07ec08b006103760438037068a0cd407f80eb00ae022c0a3822301f902f601b8167025203641268109010e061420e80bd049e05d47a68003023902f60c28087083a387c71180bd010a39f4051833b05023ef406e81030256043c0b5817900ea125417e835e81bb0614043841d1c4603740b180ef0226036c23c836108b205640b940dd830a021c20e8e1f1c460374075c24b028503760bc80dd02d202fc0f240dd90ae055406e40bd81d604dc0cc816502aa02f2127c24f1cfa047c7f4424f81ce00dc06c824f2b763a62127c4fd0b120974386828d05023fb47d28fbd0d4e1b4437d893f227237fc26a8fe4823b044c074811d032602b2084c24d01b24a943e481090483039c04381f580ae193417b867b03e904260848139028e05ec2289397010e054c1208142849b092c09c81470806021c889424b8116015a0b9c1c7017e0ab42544167a5660362094c0d9256600dc094804f030e079c06c802d0352201c20e92210052057cb2c80a682bf074c0ac869a8253079c40d824b006e09340b1817302f6021c0b3805702be04a4343424d9036002c00a80870052113c62480128497209c06c41bf810606fa0ecc159017e3d2c8b08edc838301bc230934082c300a42058054822b2cac08a8b1282a334fc0ac81c0822b207c59740cf847a022a062cb1308062c2a045c08b039a3e44287808b04f6067c32681cd0ff216040118069092e1532034c7450b7201a2045c19f034a073404580e9018a3e4405d81750006206c06793db01de05a4227832905760582067c1d9011704540d2824b039a03840678f9104b2022c0ba815084974d4408ac19f022a08fe05f8044822b045402241919dba12b476f4115822a064211cc15b023904560e6819f1f2204640d28239023a04447c5886f10ea22b443085bd033257ec073811500b60f7211cc19f08b205640ea886f10ea22b443085bd002601b4afd80e7022a016c00d4161833e046489f8160832311640cf81a5018a02ec69f881b02b2075443188d50fc20642111d529044508be0118014845b125446a88630052454400b422b8c6a0882114c74f053908862298220844f0fec22782e71c3e3ef47f888d305fe3112110c8710f19087e388884f0e2d08762068d8e83c7078c6d042138a6a1c5a102c4f709e21852101c1a3006d07f60fe8c5883ff10342028d4c83fb10342018c5083f70ee41b5842083e719b401b403d807a00920f7d195006d07a69a790ff10190796229832c838334fc0ae8bae82ef15ec2c18176832303644148d8e81ef07945de8da5103e03dc6aa84031b360e6421391e481ef01b4abf819101ee07946d2881f177a070423981e911aa)))) (q (q (ReplayFast.packedGroup 6 0x24049806117a20d3c61940938012024c033803701e250ac24e40939b960d3c640405188ea02b2004c067007a01840048c7318520ce467e81271b850026078809300ce01849a9811900a22fa45f08009186d01469a980511912049c6654051893a234c45690e900c20e3c028875727063424156830901ce0322028c0370c8a08f408092f903de1dac098812f01f642342ea80050a9e01440d0409380ce01849a9803706722f4461f80e308ea0a2446992c91901019e030808b26a60fe404a806701260ce408180dd0dd22f4461f848b06d6038c4e688d325e23202071c81f1901024e0338409012a01849a980931a7e324c5fd8cd301c6207c6a140e3939a234c87493851a85024e04a809300c200f49a9808b013600da049c3f90116024c0424067812a022c62c833900cd024e01b8645020207bc305860703461dac105854f0aa6183c3fe822480cf022c6c780372736022c6718061181e00f46c380c901ce03fa02ccffd02a6058a01ec03726c2018404580591866043c045806100b2303c9cc8b4726a62f8461985bb007a0ce41c78be92b72234c8749537186d00f6030808b181e4d4c5f0808517a24fdc46988d521d2229445c803d17f605649a59357064d00f60458061181e00f41994059812604d4045849f26a6022c653818908b201640718d7f231a206c6c989c7090606348d588831a9a338c4c0806681c7038c9a14059a6a6022c65384590312346c02c80eb1afe432431a86e92cc20ce467140598312022c01b80591b2646aca608ce30eae041c97c40598116346c02c80e390de43b44e38d9280b3206c0ac93530116329c22c8037259e075430e80b71b26271c440887f108221a441f80590e4e038c3068a570ccd038e24181890c82051c0de86770b8e050c40781390f210166402805903e5024e09a8475214221f4876886311a6210c049845329ba54bc40d881f1a8646346db4093a6a6024c9cc8b648127428487688d310fa229409a8451139a038c1fe840d178e206c2289369224a1c9c05b809326d60ce40f5413581164d4c01b8d8f198e428422890ed11a64e6ca974105806e191c0d187a70f42154c097856481e3206c10140a9881a01e2030c061069e041401b4061806e1924335808b227e1044042405b82863a0a004c451055a1d743fd84730512234c46a90e9115a3b8c4528813260e016c14786d90c4a018410092b7106a225444b87b9244a03c400480a906d208cc16582150e5219ca07bc1631d05034e07b8b9c819b060c0668ffd02464022066c149026e3fda05ccbbd002901d60ac80ee8097039c3484035a6d2206c86e801b006a209c0d4804b001600c40d280750ef2009c0d493f104864e5c9f781cb02fe044451a88030162052c3fc404ba24a02dc0d29369104e1de43d481350676108c9c68fef1fda3fc435686cb0e361d94ae88950806b00744159368803b006c86e806f003a00c400981a500963e8c21c80d2803b290c24381a5003a44949cb966d083e033401a401d834a290c90e81cb272e577c33d814b0ff200740cb8f9c809f03a40ac804f06c202e400980bb145a06140ab40b988ae21bc45b80b907220aec0224185a1da54ac07e4183a00a3fe4094901282f704f409f80730416191c0e79580820b191c0e6913f020a4c342b29633029a46542a69245220105e62a78e69236a04fa0b9c10b2c6608f42c2814482c7404c0b18ff881333df403dc54d0b1e153a03cc0790112219a01ec063007a4d4c01b913f02e6026423b80e311a643a4033c03705b6119c1b5848b227e041c8e092f90eae1b9c18a830f0ee605144098067048e0b7c3f1807b07ed026689f8c3708a6119c19c803708ea54bc46990ed1cbe041c8e092f90dce0c3c3b9875303ba1c9c04c802f18e9026604c87ed045105ce665845308ee126c46992c917c100f619e8339068200dc9a98173194a2d94229803c82e70d0401b833d067205cc228803da27e2f0c081849d02de234c87690e9007a30d463f8db507fa53446e087270c8a15ec017862e807b36cc16d836b29a21cf4619957b226e05f43f1838b007905ce1a0833d1b1d05bea3f94dc82d719040c490ed12264bbc2e380e7056905a6595806d15c9059e02a81831f45059627e84ce80db1bd403641638a3a01b20aac56d00d9054e28b806c8293145403641478bf601b20a1c51100d904e6285806c826f1424036412b8a0a01b2094c50300d9048e27f806c8227148c03640698c9601a2071c81f07dd032e0dd80368167072c06540af836207da04dcc291b7e361c65e809b1b85006600c8260813b0044905408586aa4d4c1ad40798c0201b2029c779004d00ae042806c804b00940578053245e1b1c37790c51bba00ac09e80148057014c917809d0c8e14a4334402580561b1c029922f015e0c8403c831d0e4a1bbc012810b020e1614b19801481330b24114402b805601e62a58053245e37748d9809d0132014c917809d015e15642948669002900ae363805300f248bc6ee91b3013a09e401585290dde431405985590cd102ce2ad87ad01b2044ca71402b80a648bc0718053245e44f403e86c7000a02cc8b1802a81c7053c95340af80a648bc36386ef218a377484b811900a648bc377807d0d8e048c057800501c6520495385850ab61bda071c12300fa02bc071820723a5048e029922f1bba) (q (ReplayFast.packedGroup 6 0x5cc001409582f6000a049d37d00050246b19800280bb0174001408f829a000a043d39b000502160db800281070a2c0014081847a000a03fd1c1000501e6a3d800280eb4d84001406fabda000a033d2c90005015e97c800280ab485c001404fa412000a022c665000500f63038002806f183400140358c16000a018c647000500a64128002804f20a400140238cd6000a00ec6690005002e00180550015006e00191950036153c00e812d25fa4be2005c003242e51ec2a7855300164d3a00fc5370a620076001854f025a470200dc0030012191c00c91c1025a513c74481788033000c3238071079a027c74440178006191c2b0831b0479005631785a10249004e8ca8002801f068c001400d807a1c3a001c003033d002e00480470051000e00592b30232002c0488119010e002c03a80130846003400780150006046c8b0834514cd000e00a8087001a002c001811900ea004c211800f02e2007c20e8bad0ee23e0419d8a7c802b021c006800b0006046403a80130846003c0b8801f00321074053928f002a2eb43b88f8101ca011405f8080802b002c08c80750026021c211800d001e00649478297002e51e40529160801f3d4400e8119023e04847848ed11e960d148fe400d810e004c21180750232000c005800f001a006c01180971ea239c408f8f09002a3d2a011c00b0006021c0098423003601d4015801d9ce20a5c7a5401b80860124006800f0232046c84b80158676045a009c07503523d3400980490086457c76f4013810e046400181a900ea3d3400c920b1ee2004c00d80150161006e005811911ae005a009c119005655a2001c00b0ef2000c013400b8046006c00580128037001c043801a8027000c018400b800e04640f3808f003a00ec0c4808701de01d406c80bb0026029c01a83e9001600440af40359ede02747a5401d81fa021c00e807503ce036405d8119011e20ac0098119011e20ac00e8087023200d40ba8f4d00163d2a01acf910522002c710401d8b760464171864b010e1e5a00dc0a7009e03ba00ac1890061002e95981c4800f001c08c92b326fa023a003d0dd000e04649f7827b1052002c17d803504120052005c829104e036413d800b0ffa007440d80aa8017117c40690dd04f60464003912523ce152c03b806b01b608648b48014800f20a4413827b000e007406c81a5006203b440d827b1e3612b40098f1c800f20a40e981db0ffa001c01b800b01da006a01bc2b31e35006e41480b301a1002e13d881b1052069441380d9000e004c3a8955700160974041803700de006c20f917b10223a8c3ba9540801720a440d845f00ae006c243810d22f620441588757028a5304123800b065e09140024057905200de0d9801a800f001c01b401382c203a40098031087206ba01bc119002b209c414801500ad001e41481a50396001a00ac1a522660bb404787fd04f6036405d846d0396005424280670126130403f84ad00de00dc93b82fb042e02bc114824900ee01ac1f986df00f101fe00a81a5011e02ec06c827b0ffa44cc1768067012613049f7932b08da072c9a08fa31ede01fc042818925ce00ec3f1817707ad019e13d846d034a0054033934102cd019e033806e81273c6c78b8f2d095a01bc0188f1d2aae0e140884091a72e11b4106801680ab191c08080c080a715e42fa838880732be40658d06806f002403792b3105900b623a81ec8053013409f400b830e03e2001c00b04f600dc00a8075000600a4230880d039a4f6c32793e906ee167c0cd8f528053002c9598029006e00543aa800b04f6029c001823f005a058400a8461011e0644add854b208602442f880ef00ea115c0ea887310d2070c02a402980521d540224029801609ec01b80a708b21c9c00a80bf005221d4454936b0382002a014c0a700ea28fa005c013006e005401680290016014c053847703ca02fc01c804480a700dc00a80d7004500e60c08003800600e401b822e807f18fc23b90e126b1000e01b802d04f605d400193db03e200fa01cc0b902324acc00b40338bea18d40ad85790c7e062424189c7297650d4a19887d10fe1f94431890d10d220fc5188595037a171c35780390256059441c87ce802f00b4014801700a600b4019815d012605d49ed80b10bea00fa049c0d7006700b4019800b002a06a4b2c881b0e9200d40148195089e126446990ed006209d40094033801600cc0538195035208b2045c03d1f11021606180df0422044203cc54b01b501d603a80a680db002409f406781da00c2030c0611ff1018e2e7930080c33a0c095900480a339fc09c8ff6807b1ad435c854c8013041401b935300c200f4004808b0135012e0fd8422801300dc8ca806d01160414004821d00cd0026082806d006e181c305806101164d4c03c80630012012c02895e9178602a46d9407982da041403680370c0e182c045817502a202147a68299052e01e2042c08b08463d3202cc0f700b239fc0a48e8680b3044c02c40799ea23d540898e7080db022c3bc806d010a002612e800880db1de401b860b06721c5c004806d0112181c3228079025e04cc6f393ae80f3041c2b0854f1cd20e32028cc6916ae01445e7404b994a315c6be8b9b0206116403c4009807a01840459353006e002462c8d87181e329c1a783391b1e338c1568d930c8603249cd804a8013) (ReplayFast.packedGroup 6 0x373a001c075006200240098055004e00a404781b51d11000601881cb00020e5c0094001800201e40e5800d0025000600f8021000243740018c210c8232dc01680071afd000601880010c2a0072000c075006200840e580130002437400b800317c22f449ad8c33004a303c2288c3700ca4e5c31f83db007e00541f28be8800300842bc909126b6000429484ef040a1534002800b0451000601885f1004a079c2b080e712b20002012c007003d000603a8009010243740e594c9000202440398056803f004c004801f004a002400f8b23006200f401380291f6a3a2400c926b034100a601e801b80360172013c075017e00a2012c0371645008e04080ab23e2011200fc009006201d402c84930b12007c30a8023039a010c3fc85d1211a35bc02480810156003c9ed80bd1dea5324aaa8063212603d401340238b12007c30a8023039600363fc908d1ade16040048615092e4fbcac5800c804701d400480590926162400f876f15de013408a804b2b72234c46a806710c6143200fc075001200d45938023003e190402c8493022a15e42f88189214221fc441883f1302171c271808127ca012a011c009006a2c9c011817d0316095c5854023801200d459380230012000c2c485f100b2124c565802500a6031426480830a9d008e018800900ea008c40d913f00b2124c26c854f0a9a02dc070872715de268c01c40598012024c5894057829e02ba028c45301a9002e0e7800a809b0024026848308ea2c52026c00915aa11dc56d404b80122cba022c05b236a0332006c0350102036c36e800c804f0d9c01a87fd27b602941528026801b153406d806900190106018808f039100960048b131596599c591401f80122b62005c58501210026018800b003a0024027801f012a4e6470d80910092009200fc01f001500b60c4802c8017004c0208045001602340e780a90121002e0228013001600c40e880fb01721592022c00b001204f403b813f0026386c04f820a8017002c05f804c8017002c0668045001e01ac02b404180961c5c0208051001e0164035c12d280d0166025871700af003c3d1800b0aa10146020804580160142020c013008a002c2e58040809b002c066404b8026012c022800b019a02ec2e5944f254d012e02c800b8062002411b80130b3a002a021c06f0396012c021803d092e036c04580ce8097175405340418a9e024408081cf041500be1bf83f08053033430a80b30b3a18bc7158e33026e38b2013c0dd0842015a012c0b51cf5005e12e8031002e009c93a80250a520072012c017004e0094018801d04ba378c01486152126394c8464027802e00c412e854f004e01c402080a10a620072013c027004a097403d8658804f09742a6801700621b8435a90630039005e12e8081002e1534079804a802f020403f800f004a0974009806b005e009c2a5806d009a005c1f58ef31d21013612e807f002601ac00780270a96020401780250e5e4d4404c402784ba003c0408013005e01fc0358025004e002463b80990e5d00be3ce8212804f154c026825d00fe004c0358029004a01f4270802f004e5594748402f8102003c01780130aa6013403e807f012e097403580251de6581a03ec25d00fe004c03580290102003c01284d70162185474882091de61cba035c029046203d42a9402f80fe00bc3938553039e07442a6804d000a004c035802504ba375c70b80610f9a09a429a84d71eca3f62025c07f0a9e08c406d4027804a09742a9854d046214d474d402584ba034470d8031003a097406580251bf214a484680ac804b00c4011802704ba032c377854d0452097401880cb00fa031c00e80290a9a1c9c0178091084605040248023004a1ef4400804a818f097406580c724ea097406380cb0dde153435a90630025031e12e802501a20324065807d01ae153c02080c70025035e296804701410096065802500f503260648fa304d609b475340d1819637e401887c6819303247d140cb80fe334404040c9a8723a8a061d13f19a50306a79928e817f02ac04040ada3ee01fc190808080bb01d402e40659852019461b405d80a202b402c4021a7320082024c14b23da4724024854e808701740218a6f2b164c32054c583015102be2e6819c812b002404a408988ea0b82031cfd11fb204a47e9400180c60002030c0a300b701fc04080892026016c8a0405180a20182051c00f01160202044c0bf0272044c80440638b7e3dba00dc071003655b42a7405f813621ba02bc0af00ae42bc08990b080af050c09c90b2808b1854014c05f006e022401b805f014600a473f80450e2e3a1c0a480f6808b00dc02f80a30052375c73f803d006e3a0c02881491d0e0a4c02b806309b900a6007802900be00dc02280c1005605a2060c59d006e1c5c7198090808b003c022805f006e028c6eb8e88817f3a1c09b8e80811302240158ae4815f3aac75481371d5d017e05980bf0ac2017c0e780ae817f00dc05d805f039e027a05dc009027a04ec038872080a301440a981231d01002e0058614817301c484692fc816b3dbc0d38f4a803701c400d40b3808a003a058d0930d76036a057c57f012102b6370800c81571b74006409f813e13d495380a98afe1852053d30d09ea027a052d10722f9027e03b811c802300448cf409d80ce234a001c0b50005026e0b58002812f))) (q (ReplayFast.packedGroup 3 0x36cc0848bc31b1e08ac683400580ea004c2f88005186636cc5e18d8f0af2017ca6e4005802617c400b8005000e36dc61b8d930af258c404d88d2800f001c6108d7f013a58c2003c033181e53742298858800b007c5d88b9d178e2d645a385792b5602240d581892aae19dc5c88b8307ca2dda001c075002600040018615000a073489f908d0045001600480130c2a00148468d6f00c2028c9bd8209008e0332002c075003e00247168155021200ac70080c11bad000e03a801f0012003c02a803b000602140e68e2d02aa30cc01581891bae0044703400380aa004c0138003003600c400f84df1d1200642a581cf0216) (q (ReplayFast.packedGroup 2 0xec002913f000e002c6bf8cf508a61e3446990e90435002e004801f001e00ec002913f000e18d400580d319c600347c581d70e2a329a006c009001e00ec43790e92a6e364a005c0090c6a003c01d800b02b60882005c4530c6a44fc0b7805300a2575401783f90992335c06187c90a9e2d54041400780ea) (ReplayFast.packedGroup 1 0x21c01880090002004c007800300f2013c01d8093000a44fc003800b173a01d45bb8041178e039c31f869108520f6a005c009001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38129 : (runProg 6 (evenMask 217) (s38129,get4 s38129 0) p38129).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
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
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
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
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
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
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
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
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  intro h12 h16 h24 h60 h76 h80 h102 h103 h104 h124 h126 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s38129 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u126 Z3199 126),(R (R Z7451 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4274,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1418,(R (R Z5255 u60 60) u124 124),Z1418,Z1418⟩,⟨(R u12 Z2257 12),(R (R Z6174 u16 16) u80 80),(R u12 Z2257 12),(R u12 Z2257 12)⟩⟩,⟨⟨(R u12 Z146 12),Z3464,Z7532,(R u12 Z146 12)⟩,⟨Z1021,(R (R Z4580 u60 60) u124 124),Z1021,Z1021⟩,⟨(R u29 Z1568 29),(R (R (R Z5416 u60 60) u124 124) u127 127),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2505 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3666,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1166,Z4834,Z1166,Z1166⟩,⟨Z1820,Z5577,Z1820,Z1820⟩,⟨(R Z2654 u60 60),Z6955,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u12 Z515 12),Z3885,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1316,Z5122,Z1316,Z1316⟩,⟨(R u109 Z2121 109),(R Z5737 u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2846,Z7309,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3274,(R (R Z7470 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z921,Z4346,Z921,Z921⟩,⟨(R (R Z1464 u76 76) u124 124),(R (R Z5295 u60 60) u124 124),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u45 Z2301 45),(R (R Z6306 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R Z191 u76 76),Z3512,(R Z7636 u24 24),(R Z191 u76 76)⟩,⟨Z1037,(R (R Z4698 u60 60) u124 124),Z1037,Z1037⟩,⟨Z1637,Z5458,Z1637,Z1637⟩,⟨(R u49 Z2523 49),Z6812,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z366,Z3735,Z366,Z366⟩,⟨Z1193,Z4885,Z1193,Z1193⟩,⟨Z1836,Z5612,Z1836,Z1836⟩,⟨(R u113 Z2714 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4048 u127 127),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1344,Z5150,Z1344,Z1344⟩,⟨Z2166,(R (R Z5783 u60 60) u124 124),Z2166,Z2166⟩,⟨Z2875,(R (R Z7398 u16 16) u80 80),Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3335,(R (R Z7488 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z962,Z4426,Z962,Z962⟩,⟨(R u93 Z1490 93),Z5333,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2395 45),(R (R Z6342 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z269 u38 38),Z3574,Z7748,(R Z269 u38 38)⟩,⟨Z1101,Z4755,Z1101,Z1101⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5499,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2555 113),(R Z6856 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z406,Z3795,Z406,Z406⟩,⟨Z1237,Z5067,Z1237,Z1237⟩,⟨(R Z1867 u104 104),(R Z5649 u127 127),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u102 Z2770 102),(R Z7114 u24 24),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z4180 u60 60) u124 124),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1368,(R Z5186 u127 127),Z1368,Z1368⟩,⟨Z2199,(R Z5859 u127 127),Z2199,Z2199⟩,⟨(R u113 Z2933 113),(R (R Z7414 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3395,(R Z7509 u24 24),(R u1 Z100 1)⟩,⟨Z992,Z4526,Z992,Z992⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5378,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R Z2460 u16 16),Z6554,(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨(R u102 Z292 102),Z3632,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1132,Z4792,Z1132,Z1132⟩,⟨Z1762,Z5538,Z1762,Z1762⟩,⟨(R u113 Z2604 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z478,Z3842,Z478,Z478⟩,⟨(R u29 Z1255 29),Z5097,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u104 104),Z5694,(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104)⟩,⟨Z2805,(R Z7203 u24 24),Z2805,Z2805⟩⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z4234,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨Z1396,(R (R Z5219 u60 60) u124 124),Z1396,Z1396⟩,⟨Z2234,Z5994,Z2234,Z2234⟩,⟨(R Z2996 u124 124),(R (R (R Z7432 u16 16) u24 24) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u126 (R (R Z3207 u110 110) u125 125) 126),(R (R Z7455 u16 16) u80 80),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4298,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u12 Z1425 12),Z5262,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2270,Z6238,Z2270,Z2270⟩⟩,⟨⟨(R u12 Z161 12),Z3489,Z7538,(R u12 Z161 12)⟩,⟨Z1025,(R (R Z4662 u60 60) u124 124),Z1025,Z1025⟩,⟨(R u93 Z1582 93),(R (R Z5428 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2510 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z340,Z3691,Z340,Z340⟩,⟨(R Z1172 u24 24),Z4844,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1824,(R (R (R Z5585 u60 60) u124 124) u127 127),Z1824,Z1824⟩,⟨Z2667,(R (R Z7038 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨(R u12 Z519 12),Z3983,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1325,Z5128,Z1325,Z1325⟩,⟨Z2136,(R Z5742 u127 127),Z2136,Z2136⟩,⟨Z2854,Z7314,Z2854,Z2854⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u126 Z3306 126),(R (R Z7474 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z927,(R (R Z4360 u60 60) u124 124),Z927,Z927⟩,⟨(R u29 Z1470 29),(R (R Z5300 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2318 109),(R (R Z6313 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3531,(R (R Z7660 u24 24) u104 104),(R u1 Z195 1)⟩,⟨Z1041,(R Z4707 u127 127),Z1041,Z1041⟩,⟨Z1645,(R Z5463 u127 127),Z1645,Z1645⟩,⟨(R u49 Z2527 49),Z6830,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3758,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1198,(R (R Z4895 u60 60) u124 124),Z1198,Z1198⟩,⟨Z1846,Z5633,Z1846,Z1846⟩,⟨Z2738,(R (R Z7077 u16 16) u80 80),Z2738,Z2738⟩⟩,⟨⟨(R u12 Z568 12),Z4126,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1349,(R Z5156 u127 127),Z1349,Z1349⟩,⟨Z2176,Z5839,Z2176,Z2176⟩,⟨Z2884,(R (R Z7402 u16 16) u80 80),Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3352,Z7492,(R u65 Z66 65)⟩,⟨Z970,Z4455,Z970,Z970⟩,⟨(R u93 Z1496 93),(R (R Z5349 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2412 109),(R (R Z6347 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u102 Z277 102),Z3591,(R Z7775 u104 104),(R u102 Z277 102)⟩,⟨Z1114,Z4764,Z1114,Z1114⟩,⟨Z1712,(R Z5505 u127 127),Z1712,Z1712⟩,⟨Z2575,Z6864,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z440 65),Z3811,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1242,(R Z5072 u127 127),Z1242,Z1242⟩,⟨(R (R Z1894 u38 38) u39 39),Z5657,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u126 (R u102 Z2774 102) 126),(R (R Z7189 u16 16) u80 80),(R u126 (R u102 Z2774 102) 126),(R u126 (R u102 Z2774 102) 126)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4190,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1375,Z5198,Z1375,Z1375⟩,⟨Z2212,(R (R (R Z5867 u60 60) u124 124) u127 127),Z2212,Z2212⟩,⟨Z2946,(R (R Z7419 u16 16) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3434,Z7513,(R u1 Z104 1)⟩,⟨Z999,Z4538,Z999,Z999⟩,⟨(R u93 Z1534 93),Z5399,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u110 110),Z6694,(R (R (R Z2483 u80 80) u104 104) u110 110),(R (R (R Z2483 u80 80) u104 104) u110 110)⟩⟩,⟨⟨Z302,Z3639,Z302,Z302⟩,⟨Z1137,Z4800,Z1137,Z1137⟩,⟨(R Z1788 u39 39),Z5545,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2614 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z502,Z3848,Z502,Z502⟩,⟨Z1278,Z5103,Z1278,Z1278⟩,⟨Z2047,(R Z5701 u127 127),Z2047,Z2047⟩,⟨(R u103 Z2816 103),(R Z7265 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z745 u16 16),Z4240,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1403,(R (R Z5232 u60 60) u124 124),Z1403,Z1403⟩,⟨Z2238,Z6014,Z2238,Z2238⟩,⟨Z3018,(R (R (R Z7436 u16 16) u80 80) u104 104),Z3018,Z3018⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3232,(R (R (R Z7461 u16 16) u80 80) u104 104),(R u65 Z21 65)⟩,⟨Z894,Z4314,Z894,Z894⟩,⟨Z1440,(R Z5267 u127 127),Z1440,Z1440⟩,⟨(R Z2290 u76 76),Z6282,(R Z2290 u76 76),(R Z2290 u76 76)⟩⟩,⟨⟨Z177,Z3496,Z7557,Z177⟩,⟨Z1029,Z4680,Z1029,Z1029⟩,⟨(R Z1604 u127 127),Z5439,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2514 113),Z6793,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3715,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1179,Z4855,Z1179,Z1179⟩,⟨Z1828,(R Z5597 u127 127),Z1828,Z1828⟩,⟨(R Z2676 u124 124),(R Z7056 u24 24),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z551,Z4012,Z551,Z551⟩,⟨Z1330,(R (R Z5135 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2156,(R Z5749 u127 127),Z2156,Z2156⟩,⟨(R Z2863 u24 24),Z7318,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3319,(R (R Z7479 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z933,Z4374,Z933,Z933⟩,⟨(R u29 Z1476 29),(R Z5306 u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2330 45),(R (R Z6322 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3540,Z7699,(R u65 Z226 65)⟩,⟨(R u93 Z1070 93),(R Z4718 u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1654,(R Z5472 u127 127),Z1654,Z1654⟩,⟨(R u49 Z2531 49),Z6839,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z385,Z3762,Z385,Z385⟩,⟨Z1229,Z5057,Z1229,Z1229⟩,⟨Z1853,Z5638,Z1853,Z1853⟩,⟨(R Z2757 u38 38),(R (R Z7081 u16 16) u80 80),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R u12 Z575 12),Z4143,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨Z1354,(R (R Z5175 u60 60) u124 124),Z1354,Z1354⟩,⟨(R Z2183 u110 110),(R Z5846 u127 127),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z2891 u104 104),(R (R Z7406 u16 16) u80 80),(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3373,Z7498,(R u65 Z70 65)⟩,⟨Z982,Z4470,Z982,Z982⟩,⟨(R u29 Z1502 29),(R (R Z5360 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,Z6374,Z2435,Z2435⟩⟩,⟨⟨Z284,Z3613,(R Z7797 u104 104),Z284⟩,⟨(R Z1119 u24 24),Z4770,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1736,Z5517,Z1736,Z1736⟩,⟨(R u49 Z2579 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z455,Z3820,Z455,Z455⟩,⟨Z1247,Z5081,Z1247,Z1247⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),Z5665,(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,⟨(R u126 Z2778 126),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4202,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1382,(R (R Z5205 u60 60) u124 124),Z1382,Z1382⟩,⟨Z2222,Z5958,Z2222,Z2222⟩,⟨(R Z2970 u60 60),(R (R (R Z7424 u16 16) u24 24) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3452,Z7518,(R u65 Z118 65)⟩,⟨Z1009,(R Z4550 u127 127),Z1009,Z1009⟩,⟨(R u29 Z1554 29),Z5404,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2491 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3645,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1143,(R Z4812 u127 127),Z1143,Z1143⟩,⟨(R u103 Z1798 103),Z5567,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2628,(R (R Z6945 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R Z506 u76 76),Z3866,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1292 93),Z5109,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2052 u38 38) u39 39),Z5711,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨(R u103 Z2823 103),(R (R Z7296 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z767,(R Z4250 u127 127),Z767,Z767⟩,⟨Z1409,Z5237,Z1409,Z1409⟩,⟨Z2242,Z6030,Z2242,Z2242⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7440 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3237,(R (R (R Z7466 u16 16) u80 80) u104 104),(R u65 Z25 65)⟩,⟨Z906,Z4328,Z906,Z906⟩,⟨(R Z1460 u76 76),(R Z5276 u127 127),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R (R Z2294 u76 76) u124 124),(R (R (R Z6301 u16 16) u24 24) u80 80),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩⟩,⟨⟨Z186,Z3503,(R Z7576 u24 24),Z186⟩,⟨Z1033,(R Z4692 u127 127),Z1033,Z1033⟩,⟨(R Z1629 u16 16),Z5449,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2518 113),Z6800,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z353,Z3722,Z353,Z353⟩,⟨Z1183,Z4863,Z1183,Z1183⟩,⟨Z1832,Z5604,Z1832,Z1832⟩,⟨(R Z2680 u124 124),(R (R Z7069 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z557,(R (R Z4038 u60 60) u124 124),Z557,Z557⟩,⟨Z1336,Z5143,Z1336,Z1336⟩,⟨Z2160,(R Z5773 u127 127),Z2160,Z2160⟩,⟨Z2868,(R (R Z7335 u24 24) u104 104),Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3326,(R (R Z7484 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z957,(R (R Z4410 u60 60) u124 124),Z957,Z957⟩,⟨(R u93 Z1485 93),Z5320,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2383 45),(R (R Z6334 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z249,Z3564,Z7740,Z249⟩,⟨(R u93 Z1083 93),(R (R (R Z4727 u60 60) u124 124) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1658 u80 80),(R Z5493 u127 127),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2551 113),(R Z6848 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z402 u104 104),Z3767,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1233,Z5061,Z1233,Z1233⟩,⟨Z1860,Z5643,Z1860,Z1860⟩,⟨(R u126 Z2762 126),Z7085,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u12 Z585 12),Z4171,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1358,(R (R Z5180 u60 60) u124 124),Z1358,Z1358⟩,⟨(R Z2188 u110 110),Z5853,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u49 Z2908 49),(R (R Z7410 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3385,(R Z7503 u24 24),(R u1 Z89 1)⟩,⟨Z986,(R (R Z4502 u60 60) u124 124),Z986,Z986⟩,⟨(R u29 Z1508 29),(R (R Z5370 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2452,Z6426,Z2452,Z2452⟩⟩,⟨⟨(R u102 Z288 102),Z3617,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1125,(R (R Z4781 u60 60) u124 124),Z1125,Z1125⟩,⟨(R u102 Z1751 102),Z5532,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2590 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u12 Z471 12),Z3826,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1251,(R (R Z5085 u60 60) u124 124),Z1251,Z1251⟩,⟨(R u103 Z2021 103),Z5688,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2791,(R (R Z7198 u16 16) u80 80),Z2791,Z2791⟩⟩,⟨⟨(R Z694 u16 16),Z4213,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1391,Z5212,Z1391,Z1391⟩,⟨Z2229,Z5974,Z2229,Z2229⟩,⟨Z2982,(R (R (R Z7428 u16 16) u24 24) u80 80),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3458,Z7524,(R u65 Z128 65)⟩,⟨Z1017,Z4567,Z1017,Z1017⟩,⟨(R u29 Z1564 29),(R (R Z5409 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2496 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z329,Z3654,Z329,Z329⟩,⟨Z1147,(R (R Z4823 u60 60) u124 124),Z1147,Z1147⟩,⟨(R u103 Z1810 103),Z5572,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R Z2650 u60 60),Z6950,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z510,Z3881,Z510,Z510⟩,⟨Z1307,(R Z5114 u127 127),Z1307,Z1307⟩,⟨(R u45 Z2084 45),Z5732,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2840,(R (R Z7305 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R Z774 u80 80),Z4258,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1413,Z5243,Z1413,Z1413⟩,⟨(R u12 Z2249 12),(R Z6070 u104 104),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R (R Z7445 u16 16) u80 80) u104 104),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u126 Z3202 126),(R (R Z7452 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4275,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u12 Z1419 12),(R Z5257 u127 127),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u12 Z2260 12),Z6206,(R u12 Z2260 12),(R u12 Z2260 12)⟩⟩,⟨⟨(R u12 Z158 12),Z3465,Z7533,(R u12 Z158 12)⟩,⟨Z1022,(R Z4588 u127 127),Z1022,Z1022⟩,⟨(R u29 Z1569 29),Z5420,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2506 113),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z334,Z3668,Z334,Z334⟩,⟨Z1167,(R (R Z4835 u60 60) u124 124),Z1167,Z1167⟩,⟨Z1821,(R (R Z5578 u60 60) u124 124),Z1821,Z1821⟩,⟨Z2660,Z6957,Z2660,Z2660⟩⟩,⟨⟨(R u12 Z516 12),Z3886,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1321,(R (R Z5124 u60 60) u124 124),Z1321,Z1321⟩,⟨(R u109 Z2122 109),Z5738,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2848,Z7310,Z2848,Z2848⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3284,(R (R Z7471 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z922,Z4353,Z922,Z922⟩,⟨(R (R Z1465 u76 76) u124 124),(R Z5297 u127 127),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u45 Z2304 45),(R (R Z6307 u16 16) u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R Z192 u76 76),Z3527,(R Z7637 u24 24),(R Z192 u76 76)⟩,⟨Z1038,(R (R Z4699 u60 60) u124 124),Z1038,Z1038⟩,⟨Z1639,Z5459,Z1639,Z1639⟩,⟨(R u49 Z2524 49),(R Z6818 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3737,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1195,(R (R Z4886 u60 60) u124 124),Z1195,Z1195⟩,⟨Z1837,(R (R Z5614 u60 60) u124 124),Z1837,Z1837⟩,⟨(R u113 Z2720 113),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z563 u76 76),Z4122,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1345,Z5152,Z1345,Z1345⟩,⟨Z2170,(R Z5785 u127 127),Z2170,Z2170⟩,⟨Z2877,(R (R (R Z7399 u16 16) u24 24) u80 80),Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3337,(R Z7489 u24 24),(R u65 Z63 65)⟩,⟨Z967,Z4428,Z967,Z967⟩,⟨(R u93 Z1491 93),Z5335,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2398 45),(R (R Z6343 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R Z270 u38 38),Z3575,Z7750,(R Z270 u38 38)⟩,⟨Z1102,Z4756,Z1102,Z1102⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5500 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2556 113),(R Z6857 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3799,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1238,Z5068,Z1238,Z1238⟩,⟨Z1868,(R (R (R Z5651 u60 60) u124 124) u127 127),Z1868,Z1868⟩,⟨(R u126 Z2771 126),(R (R Z7173 u16 16) u80 80),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4186 u127 127),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1369,(R (R Z5187 u60 60) u124 124),Z1369,Z1369⟩,⟨Z2209,(R (R (R Z5861 u60 60) u124 124) u127 127),Z2209,Z2209⟩,⟨(R u113 Z2934 113),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3397,(R Z7510 u24 24),(R u1 Z101 1)⟩,⟨Z993,Z4527,Z993,Z993⟩,⟨(R u93 Z1531 93),(R (R Z5379 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2461 u16 16),Z6630,(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨(R u102 Z293 102),Z3633,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1133,Z4795,Z1133,Z1133⟩,⟨Z1765,(R (R Z5539 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2605 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z491,Z3843,Z491,Z491⟩,⟨(R u29 Z1260 29),Z5098,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R Z5695 u60 60) u124 124),(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,⟨(R Z2808 u39 39),Z7204,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4235,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1400,(R Z5221 u127 127),Z1400,Z1400⟩,⟨Z2235,(R Z5998 u104 104),Z2235,Z2235⟩,⟨Z2999,(R (R (R Z7433 u16 16) u24 24) u80 80),Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u126 (R (R Z3208 u110 110) u125 125) 126),(R (R Z7457 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4302 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u12 Z1427 12),Z5263,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2273,Z6254,Z2273,Z2273⟩⟩,⟨⟨Z164,Z3491,Z7546,Z164⟩,⟨Z1026,(R (R Z4663 u60 60) u124 124),Z1026,Z1026⟩,⟨(R u93 Z1590 93),(R Z5430 u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2511 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3707,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1175,(R (R Z4846 u60 60) u124 124),Z1175,Z1175⟩,⟨Z1825,Z5587,Z1825,Z1825⟩,⟨Z2670,Z7039,Z2670,Z2670⟩⟩,⟨⟨(R u12 Z522 12),Z3984,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1327,Z5131,Z1327,Z1327⟩,⟨Z2150,(R (R Z5744 u60 60) u124 124),Z2150,Z2150⟩,⟨Z2857,Z7315,Z2857,Z2857⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3315 u124 124) u127 127),(R (R Z7475 u16 16) u80 80),Z35⟩,⟨Z930,(R Z4365 u127 127),Z930,Z930⟩,⟨(R u29 Z1472 29),(R Z5302 u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2321 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3533,(R Z7667 u24 24),(R u1 Z200 1)⟩,⟨Z1042,(R (R Z4710 u60 60) u124 124),Z1042,Z1042⟩,⟨Z1647,Z5468,Z1647,Z1647⟩,⟨(R u49 Z2528 49),(R Z6831 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3759,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1199,(R (R Z4898 u60 60) u124 124),Z1199,Z1199⟩,⟨Z1847,Z5634,Z1847,Z1847⟩,⟨Z2747,(R (R Z7078 u16 16) u80 80),Z2747,Z2747⟩⟩,⟨⟨(R u12 Z569 12),Z4130,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1350,Z5172,Z1350,Z1350⟩,⟨Z2177,(R (R Z5840 u60 60) u124 124),Z2177,Z2177⟩,⟨(R Z2887 u104 104),(R (R (R Z7403 u16 16) u80 80) u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3353,Z7494,(R u65 Z67 65)⟩,⟨Z979,(R (R Z4458 u60 60) u124 124),Z979,Z979⟩,⟨(R (R u93 Z1499 93) u125 125),Z5353,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6350,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z281,Z3593,Z7776,Z281⟩,⟨(R Z1116 u24 24),(R (R Z4765 u60 60) u124 124),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1733 u38 38),(R (R (R Z5507 u60 60) u124 124) u127 127),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2576 49),Z6865,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3813,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1243,Z5076,Z1243,Z1243⟩,⟨(R u102 Z1969 102),Z5658,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u126 Z2775 126),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4194,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1376,Z5201,Z1376,Z1376⟩,⟨Z2217,(R (R (R Z5870 u60 60) u124 124) u127 127),Z2217,Z2217⟩,⟨Z2956,(R (R Z7421 u16 16) u80 80),Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3437,Z7515,(R u65 Z115 65)⟩,⟨Z1003,(R (R Z4542 u60 60) u124 124),Z1003,Z1003⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5400 u60 60) u124 124),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u110 110),(R (R Z6716 u16 16) u80 80),(R (R (R Z2485 u80 80) u104 104) u110 110),(R (R (R Z2485 u80 80) u104 104) u110 110)⟩⟩,⟨⟨Z306,Z3641,Z306,Z306⟩,⟨Z1138,Z4806,Z1138,Z1138⟩,⟨Z1789,Z5546,Z1789,Z1789⟩,⟨(R u113 Z2615 113),(R (R Z6942 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z503,Z3850,Z503,Z503⟩,⟨(R u93 Z1281 93),Z5104,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2048,(R (R Z5702 u60 60) u124 124),Z2048,Z2048⟩,⟨Z2817,Z7277,Z2817,Z2817⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4242 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1406,(R Z5234 u127 127),Z1406,Z1406⟩,⟨Z2239,Z6018,Z2239,Z2239⟩,⟨(R Z3023 u60 60),(R (R Z7437 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3233,(R (R (R Z7462 u16 16) u80 80) u104 104),(R u65 Z22 65)⟩,⟨Z900,Z4318,Z900,Z900⟩,⟨Z1441,Z5270,Z1441,Z1441⟩,⟨(R (R Z2291 u76 76) u124 124),Z6286,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩⟩,⟨⟨Z179,Z3498,Z7559,Z179⟩,⟨Z1030,(R (R Z4682 u60 60) u124 124),Z1030,Z1030⟩,⟨Z1606,(R (R Z5440 u60 60) u124 124),Z1606,Z1606⟩,⟨(R u113 Z2515 113),(R Z6794 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3716,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1180,(R (R Z4856 u60 60) u124 124),Z1180,Z1180⟩,⟨Z1829,Z5601,Z1829,Z1829⟩,⟨Z2677,Z7057,Z2677,Z2677⟩⟩,⟨⟨Z554,Z4023,Z554,Z554⟩,⟨Z1332,(R Z5137 u127 127),Z1332,Z1332⟩,⟨Z2157,(R (R (R Z5751 u60 60) u124 124) u127 127),Z2157,Z2157⟩,⟨(R Z2864 u24 24),Z7319,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3320,(R (R Z7481 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z934,Z4378,Z934,Z934⟩,⟨(R u29 Z1477 29),(R (R Z5307 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2333 45),(R (R Z6326 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3542,(R Z7706 u104 104),(R u65 Z232 65)⟩,⟨(R u93 Z1076 93),(R Z4719 u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1655 u80 80),Z5488,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2532 49),(R Z6840 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z391,Z3763,Z391,Z391⟩,⟨Z1230,Z5058,Z1230,Z1230⟩,⟨Z1854,Z5639,Z1854,Z1854⟩,⟨(R (R Z2758 u38 38) u62 62),Z7082,(R (R Z2758 u38 38) u62 62),(R (R Z2758 u38 38) u62 62)⟩⟩,⟨⟨(R u12 Z579 12),Z4146,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1355,(R Z5177 u127 127),Z1355,Z1355⟩,⟨(R Z2184 u110 110),(R (R Z5847 u60 60) u124 124),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z2893,(R (R Z7407 u16 16) u80 80),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3375,Z7500,(R u65 Z71 65)⟩,⟨Z983,Z4494,Z983,Z983⟩,⟨(R u29 Z1503 29),Z5366,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2440,Z6378,Z2440,Z2440⟩⟩,⟨⟨Z285,Z3614,(R Z7802 u104 104),Z285⟩,⟨(R Z1121 u24 24),Z4771,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1737 u38 38),(R (R Z5518 u60 60) u124 124),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2587 49),Z6903,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z459,Z3821,Z459,Z459⟩,⟨Z1248,Z5082,Z1248,Z1248⟩,⟨(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),Z5667,(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110)⟩,⟨(R u102 Z2779 102),(R (R Z7195 u16 16) u80 80),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z671,Z4206,Z671,Z671⟩,⟨Z1383,Z5208,Z1383,Z1383⟩,⟨Z2223,Z5962,Z2223,Z2223⟩,⟨(R Z2971 u62 62),(R (R (R Z7425 u16 16) u24 24) u80 80),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3454,Z7519,(R u65 Z125 65)⟩,⟨(R Z1010 u24 24),(R Z4551 u127 127),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u29 Z1555 29),(R (R Z5405 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2493 49),(R Z6767 u24 24),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3647,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1144,Z4815,Z1144,Z1144⟩,⟨Z1799,Z5568,Z1799,Z1799⟩,⟨Z2635,Z6946,Z2635,Z2635⟩⟩,⟨⟨(R Z507 u76 76),Z3868,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1293 93),Z5110,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2053 u38 38) u39 39),Z5712,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R u103 Z2829 103),(R (R Z7298 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4251 u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1410,Z5240,Z1410,Z1410⟩,⟨Z2243,(R (R Z6042 u16 16) u80 80),Z2243,Z2243⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7442 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3264,(R (R (R Z7467 u16 16) u80 80) u104 104),(R u65 Z26 65)⟩,⟨Z907,Z4332,Z907,Z907⟩,⟨(R Z1461 u124 124),Z5292,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2297 45),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R Z188 u76 76),Z3505,Z7582,(R Z188 u76 76)⟩,⟨Z1034,Z4694,Z1034,Z1034⟩,⟨(R (R Z1630 u16 16) u24 24),(R (R Z5451 u60 60) u124 124),(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R u113 Z2519 113),(R Z6806 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z354,Z3724,Z354,Z354⟩,⟨Z1184,Z4864,Z1184,Z1184⟩,⟨Z1833,(R (R Z5605 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u49 Z2682 49),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4039 u60 60) u124 124),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1337,Z5144,Z1337,Z1337⟩,⟨Z2162,(R (R Z5776 u60 60) u124 124),Z2162,Z2162⟩,⟨Z2870,(R Z7336 u24 24),Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3327,(R (R Z7485 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z958,(R (R Z4412 u60 60) u124 124),Z958,Z958⟩,⟨(R u93 Z1486 93),Z5322,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2385 45),(R (R Z6335 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z250,Z3566,(R Z7741 u104 104),Z250⟩,⟨(R u93 Z1088 93),(R (R (R Z4728 u60 60) u124 124) u127 127),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5495,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2552 113),Z6849,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z3773,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1234,Z5062,Z1234,Z1234⟩,⟨Z1864,(R (R Z5644 u60 60) u124 124),Z1864,Z1864⟩,⟨Z2764,Z7086,Z2764,Z2764⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4174,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1359,(R Z5182 u127 127),Z1359,Z1359⟩,⟨Z2189,(R (R Z5854 u60 60) u124 124),Z2189,Z2189⟩,⟨(R u113 Z2921 113),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3392,(R Z7505 u24 24),(R u1 Z91 1)⟩,⟨Z988,(R (R Z4503 u60 60) u124 124),Z988,Z988⟩,⟨(R u93 Z1527 93),Z5375,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2457 u16 16),Z6434,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u102 Z289 102),Z3618,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1127,(R Z4783 u127 127),Z1127,Z1127⟩,⟨Z1754,Z5535,Z1754,Z1754⟩,⟨(R u49 Z2591 49),(R (R Z6933 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u12 Z472 12),Z3827,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1252,Z5091,Z1252,Z1252⟩,⟨(R u103 Z2022 103),Z5689,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2794,(R (R Z7200 u16 16) u80 80),Z2794,Z2794⟩⟩,⟨⟨(R Z695 u16 16),Z4215,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1392,Z5215,Z1392,Z1392⟩,⟨Z2230,Z5978,Z2230,Z2230⟩,⟨(R u126 Z2989 126),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3460,Z7526,(R u65 Z129 65)⟩,⟨Z1018,Z4576,Z1018,Z1018⟩,⟨(R u29 Z1565 29),(R Z5411 u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2497 49),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3660,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1148,(R Z4825 u127 127),Z1148,Z1148⟩,⟨Z1815,Z5573,Z1815,Z1815⟩,⟨Z2651,Z6952,Z2651,Z2651⟩⟩,⟨⟨(R Z511 u76 76),Z3882,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1309,Z5116,Z1309,Z1309⟩,⟨(R u109 Z2110 109),Z5733,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2841,(R (R Z7306 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z776,Z4262,Z776,Z776⟩,⟨Z1414,(R (R Z5244 u60 60) u124 124),Z1414,Z1414⟩,⟨(R u12 Z2251 12),(R (R Z6110 u16 16) u80 80),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7446 u16 16) u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u126 (R (R Z3205 u110 110) u125 125) 126),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u1 Z10 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4286,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u12 Z1421 12),Z5258,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R Z2263 u60 60),Z6218,(R Z2263 u60 60),(R Z2263 u60 60)⟩⟩,⟨⟨(R u12 Z159 12),Z3467,Z7534,(R u12 Z159 12)⟩,⟨Z1023,Z4654,Z1023,Z1023⟩,⟨(R u93 Z1580 93),Z5425,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2507 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3689,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R Z1169 u24 24),(R Z4837 u127 127),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1822,(R Z5580 u127 127),Z1822,Z1822⟩,⟨Z2661,Z6958,Z2661,Z2661⟩⟩,⟨⟨(R u12 Z517 12),Z3923,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z1322,(R Z5126 u127 127),Z1322,Z1322⟩,⟨(R u109 Z2128 109),Z5739,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2851,Z7311,Z2851,Z2851⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u126 Z3304 126),(R (R Z7472 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z923,Z4354,Z923,Z923⟩,⟨(R u29 Z1468 29),Z5298,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2305 45),(R (R Z6309 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨(R Z193 u76 76),Z3528,(R Z7641 u24 24),(R Z193 u76 76)⟩,⟨Z1039,(R (R Z4700 u60 60) u124 124),Z1039,Z1039⟩,⟨Z1641,Z5460,Z1641,Z1641⟩,⟨(R u49 Z2525 49),(R Z6822 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3741,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1196,(R Z4888 u127 127),Z1196,Z1196⟩,⟨Z1838,(R Z5616 u127 127),Z1838,Z1838⟩,⟨(R (R Z2731 u101 101) u125 125),(R (R Z7075 u16 16) u80 80),(R (R Z2731 u101 101) u125 125),(R (R Z2731 u101 101) u125 125)⟩⟩,⟨⟨Z564,Z4123,Z564,Z564⟩,⟨Z1347,Z5153,Z1347,Z1347⟩,⟨Z2171,(R (R (R Z5787 u60 60) u124 124) u127 127),Z2171,Z2171⟩,⟨Z2879,(R (R Z7400 u16 16) u80 80),Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3339,Z7490,(R u65 Z64 65)⟩,⟨Z968,Z4450,Z968,Z968⟩,⟨(R u93 Z1493 93),Z5347,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2409 109),(R (R Z6345 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z275,Z3585,Z7753,Z275⟩,⟨Z1112,Z4757,Z1112,Z1112⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5502 u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2557 113),(R Z6862 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3800,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1240,Z5069,Z1240,Z1240⟩,⟨(R Z1869 u104 104),Z5653,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u102 Z2772 102),Z7174,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z618,(R Z4187 u127 127),Z618,Z618⟩,⟨Z1370,(R Z5189 u127 127),Z1370,Z1370⟩,⟨Z2210,(R (R Z5863 u60 60) u124 124),Z2210,Z2210⟩,⟨(R u113 Z2939 113),(R (R Z7416 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3399,(R Z7511 u24 24),(R u1 Z102 1)⟩,⟨Z997,Z4534,Z997,Z997⟩,⟨(R u93 Z1532 93),Z5397,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2467,Z6638,Z2467,Z2467⟩⟩,⟨⟨Z294,Z3635,Z294,Z294⟩,⟨Z1134,(R (R Z4796 u60 60) u124 124),Z1134,Z1134⟩,⟨(R Z1786 u39 39),(R Z5541 u127 127),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2612 113),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z492,Z3845,Z492,Z492⟩,⟨(R u29 Z1261 29),(R (R Z5099 u60 60) u124 124),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),Z5698,(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,⟨(R Z2810 u39 39),Z7205,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z722 u110 110),Z4238,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1401,Z5224,Z1401,Z1401⟩,⟨Z2236,Z6002,Z2236,Z2236⟩,⟨Z3011,(R (R Z7434 u16 16) u80 80),Z3011,Z3011⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u126 (R (R Z3209 u110 110) u125 125) 126),(R (R Z7459 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4303 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u12 Z1430 12),Z5264,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2279,Z6266,Z2279,Z2279⟩⟩,⟨⟨Z173,Z3493,Z7548,Z173⟩,⟨Z1027,(R (R Z4664 u60 60) u124 124),Z1027,Z1027⟩,⟨(R u93 Z1591 93),Z5432,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2512 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3708,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1177,(R Z4848 u127 127),Z1177,Z1177⟩,⟨Z1826,Z5593,Z1826,Z1826⟩,⟨Z2673,(R (R Z7053 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨Z531,Z4002,Z531,Z531⟩,⟨Z1328,Z5132,Z1328,Z1328⟩,⟨Z2151,(R Z5746 u127 127),Z2151,Z2151⟩,⟨Z2861,Z7316,Z2861,Z2861⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3317,(R (R Z7477 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z931,(R Z4366 u127 127),Z931,Z931⟩,⟨(R u29 Z1473 29),Z5303,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2324 109),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3536,(R Z7672 u24 24),(R u1 Z201 1)⟩,⟨(R u29 Z1044 29),(R (R Z4711 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1650,Z5469,Z1650,Z1650⟩,⟨(R u49 Z2529 49),Z6832,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z380,Z3760,Z380,Z380⟩,⟨Z1200,(R Z4900 u127 127),Z1200,Z1200⟩,⟨Z1848,(R (R Z5635 u60 60) u124 124),Z1848,Z1848⟩,⟨(R (R Z2755 u38 38) u62 62),(R (R Z7079 u16 16) u80 80),(R (R Z2755 u38 38) u62 62),(R (R Z2755 u38 38) u62 62)⟩⟩,⟨⟨(R u12 Z573 12),Z4134,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1352,Z5173,Z1352,Z1352⟩,⟨Z2178,(R Z5842 u127 127),Z2178,Z2178⟩,⟨(R Z2889 u104 104),(R (R Z7404 u16 16) u80 80),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3357,Z7495,(R u65 Z68 65)⟩,⟨Z980,(R (R Z4459 u60 60) u124 124),Z980,Z980⟩,⟨Z1500,Z5357,Z1500,Z1500⟩,⟨(R u109 Z2421 109),Z6358,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u102 Z282 102),Z3594,Z7777,(R u102 Z282 102)⟩,⟨(R Z1117 u24 24),(R Z4767 u127 127),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1734 u38 38),Z5515,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2577 49),Z6868,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3816,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1244,Z5077,Z1244,Z1244⟩,⟨(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),(R (R Z5660 u60 60) u124 124),(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110)⟩,⟨(R u102 Z2776 102),(R (R Z7191 u16 16) u80 80),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4196,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1380,Z5203,Z1380,Z1380⟩,⟨Z2219,(R (R Z5895 u16 16) u80 80),Z2219,Z2219⟩,⟨(R (R Z2967 u60 60) u62 62),(R (R Z7422 u16 16) u80 80),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3439,Z7516,(R u65 Z116 65)⟩,⟨Z1004,(R (R Z4543 u60 60) u124 124),Z1004,Z1004⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5402 u127 127),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u110 110),Z6732,(R (R (R Z2487 u80 80) u104 104) u110 110),(R (R (R Z2487 u80 80) u104 104) u110 110)⟩⟩,⟨⟨Z308,Z3642,Z308,Z308⟩,⟨Z1140,Z4809,Z1140,Z1140⟩,⟨(R u103 Z1796 103),(R (R Z5548 u60 60) u124 124),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2616 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z504,Z3854,Z504,Z504⟩,⟨(R u93 Z1286 93),Z5105,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2049,(R (R (R Z5706 u60 60) u124 124) u127 127),Z2049,Z2049⟩,⟨(R u103 Z2819 103),(R (R Z7293 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4243 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1407,Z5235,Z1407,Z1407⟩,⟨Z2240,Z6022,Z2240,Z2240⟩,⟨Z3041,(R (R Z7438 u16 16) u80 80),Z3041,Z3041⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3234,(R (R (R Z7463 u16 16) u80 80) u104 104),(R u65 Z23 65)⟩,⟨Z901,Z4322,Z901,Z901⟩,⟨Z1444,Z5271,Z1444,Z1444⟩,⟨(R (R Z2292 u76 76) u124 124),(R (R Z6294 u16 16) u80 80),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩⟩,⟨⟨Z180,Z3500,(R Z7567 u24 24),Z180⟩,⟨Z1031,(R (R Z4683 u60 60) u124 124),Z1031,Z1031⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5442 u127 127),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2516 113),Z6795,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3718,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1181,(R Z4858 u127 127),Z1181,Z1181⟩,⟨Z1830,Z5602,Z1830,Z1830⟩,⟨(R Z2678 u124 124),Z7062,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z555,Z4030,Z555,Z555⟩,⟨Z1333,Z5141,Z1333,Z1333⟩,⟨Z2158,Z5770,Z2158,Z2158⟩,⟨(R Z2866 u24 24),(R Z7320 u24 24),(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3321,(R (R Z7482 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z936,Z4402,Z936,Z936⟩,⟨(R u29 Z1483 29),(R Z5309 u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2336 45),(R (R Z6330 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z244 u101 101),Z3555,(R Z7733 u104 104),(R Z244 u101 101)⟩,⟨(R u93 Z1077 93),(R Z4720 u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1656 u80 80),Z5490,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2549 113),Z6841,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3764,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1231,Z5059,Z1231,Z1231⟩,⟨Z1858,(R (R Z5640 u60 60) u124 124),Z1858,Z1858⟩,⟨(R (R Z2759 u38 38) u62 62),(R Z7083 u24 24),(R (R Z2759 u38 38) u62 62),(R (R Z2759 u38 38) u62 62)⟩⟩,⟨⟨(R u12 Z580 12),Z4152,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1356,Z5178,Z1356,Z1356⟩,⟨(R Z2185 u110 110),(R Z5849 u127 127),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u49 Z2895 49),(R (R Z7408 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨Z87,Z3378,(R Z7501 u24 24),Z87⟩,⟨Z984,Z4495,Z984,Z984⟩,⟨(R u29 Z1505 29),Z5368,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2447,Z6386,Z2447,Z2447⟩⟩,⟨⟨(R u102 Z286 102),Z3615,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1122,Z4773,Z1122,Z1122⟩,⟨(R u102 Z1749 102),Z5527,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u49 Z2588 49),Z6907,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u12 Z460 12),Z3823,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1249,Z5083,Z1249,Z1249⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R Z5669 u60 60) u124 124),(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,⟨(R u126 (R u102 Z2780 102) 126),(R (R Z7196 u16 16) u80 80),(R u126 (R u102 Z2780 102) 126),(R u126 (R u102 Z2780 102) 126)⟩⟩,⟨⟨(R Z692 u16 16),Z4210,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1388,Z5209,Z1388,Z1388⟩,⟨Z2224,Z5966,Z2224,Z2224⟩,⟨(R u126 Z2978 126),(R (R (R (R Z7426 u16 16) u24 24) u80 80) u104 104),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3455,Z7520,(R u65 Z126 65)⟩,⟨(R Z1015 u24 24),(R Z4552 u127 127),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u29 Z1556 29),(R Z5407 u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2494 49),Z6768,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z325 u39 39),Z3649,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1145,Z4819,Z1145,Z1145⟩,⟨(R u103 Z1808 103),(R (R Z5569 u60 60) u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2647,Z6948,Z2647,Z2647⟩⟩,⟨⟨(R Z508 u76 76),Z3875,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1299 93),Z5111,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2055 u39 39),(R (R Z5714 u60 60) u124 124),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u103 Z2832 103),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4252 u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1411,Z5241,Z1411,Z1411⟩,⟨(R u12 Z2246 12),Z6046,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7443 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3272,(R (R Z7468 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z908,Z4342,Z908,Z908⟩,⟨(R (R Z1462 u76 76) u124 124),Z5293,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2298 45),(R (R (R Z6303 u16 16) u24 24) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R Z189 u76 76),Z3506,Z7590,(R Z189 u76 76)⟩,⟨Z1035,Z4696,Z1035,Z1035⟩,⟨(R (R Z1631 u16 16) u24 24),(R Z5453 u127 127),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R u113 Z2520 113),Z6807,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z357,Z3729,Z357,Z357⟩,⟨Z1186,(R (R Z4865 u60 60) u124 124),Z1186,Z1186⟩,⟨Z1834,(R Z5607 u127 127),Z1834,Z1834⟩,⟨(R u49 Z2693 49),(R (R Z7071 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4040 u60 60) u124 124),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1341,(R (R Z5145 u60 60) u124 124),Z1341,Z1341⟩,⟨Z2164,(R Z5778 u127 127),Z2164,Z2164⟩,⟨Z2871,(R Z7341 u24 24),Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3328,(R (R Z7486 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z959,(R Z4418 u127 127),Z959,Z959⟩,⟨(R u93 Z1487 93),Z5323,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2386 45),(R (R Z6338 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z259,Z3568,(R Z7742 u104 104),Z259⟩,⟨Z1091,Z4751,Z1091,Z1091⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5496 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2553 113),Z6850,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z3793,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1235,Z5063,Z1235,Z1235⟩,⟨(R Z1865 u104 104),(R Z5646 u127 127),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u126 (R u102 Z2768 102) 126),Z7088,(R u126 (R u102 Z2768 102) 126),(R u126 (R u102 Z2768 102) 126)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z4178 u60 60) u124 124),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1360,Z5183,Z1360,Z1360⟩,⟨Z2197,(R Z5856 u127 127),Z2197,Z2197⟩,⟨(R u113 Z2927 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3393,(R Z7506 u24 24),(R u1 Z92 1)⟩,⟨Z989,(R (R Z4504 u60 60) u124 124),Z989,Z989⟩,⟨(R u93 Z1528 93),Z5376,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2458 u16 16),Z6510,(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨Z290,Z3619,Z290,Z290⟩,⟨Z1128,Z4785,Z1128,Z1128⟩,⟨(R u102 Z1755 102),Z5536,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2602 113),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u12 Z475 12),Z3829,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1253,Z5095,Z1253,Z1253⟩,⟨(R u103 Z2023 103),(R (R Z5690 u60 60) u124 124),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2796,(R (R Z7201 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨Z714,Z4216,Z714,Z714⟩,⟨Z1394,Z5217,Z1394,Z1394⟩,⟨Z2231,Z5986,Z2231,Z2231⟩,⟨(R u126 Z2990 126),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3462,Z7527,(R u65 Z130 65)⟩,⟨Z1019,(R (R Z4578 u60 60) u124 124),Z1019,Z1019⟩,⟨(R u29 Z1566 29),(R (R Z5412 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2500 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z331,Z3661,Z331,Z331⟩,⟨Z1160,Z4827,Z1160,Z1160⟩,⟨Z1818,(R (R Z5574 u60 60) u124 124),Z1818,Z1818⟩,⟨(R Z2652 u60 60),Z6953,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z512,Z3883,Z512,Z512⟩,⟨Z1310,Z5117,Z1310,Z1310⟩,⟨(R u109 Z2115 109),Z5734,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2843,Z7307,Z2843,Z2843⟩⟩,⟨⟨Z830,Z4266,Z830,Z830⟩,⟨Z1415,(R Z5246 u127 127),Z1415,Z1415⟩,⟨Z2253,(R Z6138 u104 104),Z2253,Z2253⟩,⟨(R u126 Z3195 126),(R (R Z7447 u16 16) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u126 (R Z3206 u125 125) 126),(R (R Z7454 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4294,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1424,Z5261,Z1424,Z1424⟩,⟨Z2269,(R (R Z6234 u16 16) u80 80),Z2269,Z2269⟩⟩,⟨⟨Z160,Z3488,Z7536,Z160⟩,⟨Z1024,Z4659,Z1024,Z1024⟩,⟨(R u93 Z1581 93),Z5426,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2509 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3690,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1170 u24 24),Z4838,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1823,(R (R Z5581 u60 60) u124 124),Z1823,Z1823⟩,⟨Z2664,(R Z6981 u24 24),Z2664,Z2664⟩⟩,⟨⟨(R u12 Z518 12),Z3982,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1323,Z5127,Z1323,Z1323⟩,⟨Z2133,(R (R Z5740 u60 60) u124 124),Z2133,Z2133⟩,⟨Z2852,Z7313,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u126 Z3305 126),(R (R Z7473 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z926,(R (R Z4358 u60 60) u124 124),Z926,Z926⟩,⟨(R u29 Z1469 29),Z5299,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2312 45),(R (R Z6310 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z194,Z3530,(R Z7645 u24 24),Z194⟩,⟨Z1040,(R Z4706 u127 127),Z1040,Z1040⟩,⟨Z1643,(R (R Z5461 u60 60) u124 124),Z1643,Z1643⟩,⟨(R u49 Z2526 49),(R Z6823 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3756,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1197,(R (R Z4891 u60 60) u124 124),Z1197,Z1197⟩,⟨Z1840,Z5632,Z1840,Z1840⟩,⟨Z2734,(R (R Z7076 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u12 Z567 12),Z4124,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1348,(R (R Z5154 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2172,Z5838,Z2172,Z2172⟩,⟨Z2881,(R (R Z7401 u16 16) u80 80),Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3351,Z7491,(R u65 Z65 65)⟩,⟨Z969,Z4454,Z969,Z969⟩,⟨(R u93 Z1494 93),Z5348,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6346 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z276,Z3589,(R Z7769 u104 104),Z276⟩,⟨Z1113,Z4761,Z1113,Z1113⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5503 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2558 113),Z6863,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3810,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1241,(R (R Z5070 u60 60) u124 124),Z1241,Z1241⟩,⟨(R Z1870 u104 104),Z5656,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2773,(R (R Z7188 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4188 u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1374,(R (R (R Z5191 u60 60) u124 124) u127 127),Z1374,Z1374⟩,⟨Z2211,(R Z5865 u127 127),Z2211,Z2211⟩,⟨(R Z2942 u125 125),(R (R Z7417 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3433,Z7512,(R u1 Z103 1)⟩,⟨Z998,Z4535,Z998,Z998⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5398,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R (R Z2482 u104 104) u110 110),Z6690,(R (R Z2482 u104 104) u110 110),(R (R Z2482 u104 104) u110 110)⟩⟩,⟨⟨Z300,Z3637,Z300,Z300⟩,⟨Z1135,(R Z4798 u127 127),Z1135,Z1135⟩,⟨(R Z1787 u39 39),Z5544,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2613 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z495,Z3847,Z495,Z495⟩,⟨(R u29 Z1267 29),(R Z5101 u127 127),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 (R Z2029 u101 101) 103),(R (R Z5699 u60 60) u124 124),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R Z2813 u39 39),Z7209,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z724,Z4239,Z724,Z724⟩,⟨Z1402,Z5230,Z1402,Z1402⟩,⟨Z2237,Z6006,Z2237,Z2237⟩,⟨Z3016,(R (R Z7435 u16 16) u80 80),Z3016,Z3016⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3216,(R (R Z7460 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z883,(R Z4310 u127 127),Z883,Z883⟩,⟨(R Z1435 u60 60),(R (R Z5265 u60 60) u124 124),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R Z2289 u124 124),Z6270,(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨Z174,Z3495,Z7550,Z174⟩,⟨Z1028,Z4678,Z1028,Z1028⟩,⟨(R u93 Z1593 93),Z5438,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2513 113),(R (R Z6792 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z343,Z3710,Z343,Z343⟩,⟨Z1178,Z4852,Z1178,Z1178⟩,⟨Z1827,(R (R Z5595 u60 60) u124 124),Z1827,Z1827⟩,⟨(R Z2675 u124 124),Z7054,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z550,Z4006,Z550,Z550⟩,⟨Z1329,Z5133,Z1329,Z1329⟩,⟨Z2152,(R (R Z5747 u60 60) u124 124),Z2152,Z2152⟩,⟨(R Z2862 u24 24),Z7317,(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3318,(R (R Z7478 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z932,Z4370,Z932,Z932⟩,⟨(R u29 Z1474 29),(R (R Z5304 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125),(R (R Z6321 u16 16) u80 80),(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125),(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125)⟩⟩,⟨⟨(R u65 Z221 65),Z3538,(R Z7697 u104 104),(R u65 Z221 65)⟩,⟨(R u29 Z1050 29),(R (R Z4712 u60 60) u124 124),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1653 u80 80),(R (R Z5470 u60 60) u124 124),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2530 49),Z6833,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z382,Z3761,Z382,Z382⟩,⟨Z1228,(R (R (R Z4902 u60 60) u124 124) u127 127),Z1228,Z1228⟩,⟨Z1852,(R Z5637 u127 127),Z1852,Z1852⟩,⟨(R Z2756 u62 62),(R (R Z7080 u16 16) u80 80),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u12 Z574 12),Z4142,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1353,Z5174,Z1353,Z1353⟩,⟨Z2182,(R (R Z5844 u60 60) u124 124),Z2182,Z2182⟩,⟨(R Z2890 u104 104),(R (R Z7405 u16 16) u80 80),(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3359,Z7496,(R u65 Z69 65)⟩,⟨Z981,(R (R Z4460 u60 60) u124 124),Z981,Z981⟩,⟨(R u29 Z1501 29),Z5358,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6362,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u102 Z283 102),Z3595,Z7781,(R u102 Z283 102)⟩,⟨(R Z1118 u24 24),Z4769,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1735 u38 38),Z5516,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2578 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3818,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1246,Z5078,Z1246,Z1246⟩,⟨(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),(R Z5662 u127 127),(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110)⟩,⟨(R u126 (R u102 Z2777 102) 126),(R (R Z7193 u16 16) u80 80),(R u126 (R u102 Z2777 102) 126),(R u126 (R u102 Z2777 102) 126)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4198,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1381,Z5204,Z1381,Z1381⟩,⟨Z2220,Z5954,Z2220,Z2220⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R (R Z7423 u16 16) u24 24) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3451,Z7517,(R u65 Z117 65)⟩,⟨Z1005,(R (R Z4544 u60 60) u124 124),Z1005,Z1005⟩,⟨Z1553,Z5403,Z1553,Z1553⟩,⟨(R u49 Z2490 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z314,Z3644,Z314,Z314⟩,⟨Z1142,(R (R Z4810 u60 60) u124 124),Z1142,Z1142⟩,⟨(R u103 Z1797 103),Z5566,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2617 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z505,Z3861,Z505,Z505⟩,⟨(R u93 Z1287 93),Z5108,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2050,Z5710,Z2050,Z2050⟩,⟨Z2820,(R (R (R Z7295 u16 16) u24 24) u80 80),Z2820,Z2820⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4244 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1408,Z5236,Z1408,Z1408⟩,⟨Z2241,Z6026,Z2241,Z2241⟩,⟨Z3045,(R (R Z7439 u16 16) u80 80),Z3045,Z3045⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3235,(R (R (R Z7464 u16 16) u80 80) u104 104),(R u65 Z24 65)⟩,⟨Z904,Z4326,Z904,Z904⟩,⟨Z1450,(R (R Z5274 u60 60) u124 124),Z1450,Z1450⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R Z6298 u16 16) u80 80),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩⟩,⟨⟨Z183,Z3501,(R Z7572 u24 24),Z183⟩,⟨Z1032,(R (R Z4684 u60 60) u124 124),Z1032,Z1032⟩,⟨(R Z1628 u24 24),Z5443,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2517 113),Z6799,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z347,Z3719,Z347,Z347⟩,⟨Z1182,Z4861,Z1182,Z1182⟩,⟨Z1831,Z5603,Z1831,Z1831⟩,⟨(R Z2679 u124 124),(R (R Z7068 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z556,Z4036,Z556,Z556⟩,⟨Z1335,Z5142,Z1335,Z1335⟩,⟨Z2159,(R (R Z5771 u60 60) u124 124),Z2159,Z2159⟩,⟨Z2867,(R Z7332 u24 24),Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3325,(R (R Z7483 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z941,Z4406,Z941,Z941⟩,⟨(R u93 Z1484 93),(R (R (R Z5311 u60 60) u124 124) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2382,(R (R Z6333 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨Z247,Z3563,Z7734,Z247⟩,⟨(R u93 Z1082 93),(R (R (R Z4726 u60 60) u124 124) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1657 u80 80),(R (R Z5491 u60 60) u124 124),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2550 113),Z6842,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3765,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1232,Z5060,Z1232,Z1232⟩,⟨Z1859,(R Z5642 u127 127),Z1859,Z1859⟩,⟨(R (R Z2760 u38 38) u62 62),Z7084,(R (R Z2760 u38 38) u62 62),(R (R Z2760 u38 38) u62 62)⟩⟩,⟨⟨(R u12 Z581 12),Z4162,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1357,Z5179,Z1357,Z1357⟩,⟨(R Z2187 u110 110),(R (R (R Z5851 u60 60) u124 124) u127 127),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u49 Z2902 49),(R (R Z7409 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨Z88,Z3382,(R Z7502 u24 24),Z88⟩,⟨Z985,Z4498,Z985,Z985⟩,⟨(R u29 Z1506 29),Z5369,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2449,Z6406,Z2449,Z2449⟩⟩,⟨⟨Z287,Z3616,Z287,Z287⟩,⟨Z1124,Z4777,Z1124,Z1124⟩,⟨(R u102 Z1750 102),(R (R Z5529 u60 60) u124 124),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2589 49),Z6918,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z465,Z3825,Z465,Z465⟩,⟨Z1250,Z5084,Z1250,Z1250⟩,⟨(R u103 Z2020 103),Z5687,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2787,(R (R Z7197 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z693 u16 16),Z4211,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1389,Z5211,Z1389,Z1389⟩,⟨Z2225,(R (R Z5970 u16 16) u80 80),Z2225,Z2225⟩,⟨(R u126 Z2979 126),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3456,Z7522,(R u65 Z127 65)⟩,⟨Z1016,Z4563,Z1016,Z1016⟩,⟨(R u29 Z1557 29),Z5408,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2495 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z328,Z3651,Z328,Z328⟩,⟨Z1146,Z4821,Z1146,Z1146⟩,⟨(R u103 Z1809 103),(R Z5571 u127 127),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2649 u60 60),Z6949,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z509 u76 76),Z3880,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1304,(R (R Z5112 u60 60) u124 124),Z1304,Z1304⟩,⟨Z2083,(R Z5716 u127 127),Z2083,Z2083⟩,⟨(R Z2835 u127 127),(R (R Z7300 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z773 u80 80),Z4254,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1412,Z5242,Z1412,Z1412⟩,⟨Z2247,Z6062,Z2247,Z2247⟩,⟨(R Z3049 u124 124),(R (R Z7444 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3273,(R (R Z7469 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z920,Z4343,Z920,Z920⟩,⟨(R (R Z1463 u76 76) u124 124),Z5294,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 Z2300 45),(R (R Z6305 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z190,Z3510,Z7612,Z190⟩,⟨Z1036,(R (R Z4697 u60 60) u124 124),Z1036,Z1036⟩,⟨(R (R Z1632 u16 16) u24 24),Z5457,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R u113 Z2521 113),Z6811,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z360,Z3733,Z360,Z360⟩,⟨Z1190,(R Z4867 u127 127),Z1190,Z1190⟩,⟨Z1835,Z5610,Z1835,Z1835⟩,⟨(R u113 Z2708 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4046 u127 127),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1343,(R Z5147 u127 127),Z1343,Z1343⟩,⟨Z2165,(R (R Z5780 u60 60) u124 124),Z2165,Z2165⟩,⟨Z2873,Z7343,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3333,(R (R Z7487 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z960,Z4422,Z960,Z960⟩,⟨(R u93 Z1489 93),(R (R Z5324 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2394 45),(R (R Z6341 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z261,Z3572,(R Z7747 u104 104),Z261⟩,⟨Z1095,Z4754,Z1095,Z1095⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5498 u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2554 113),Z6855,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z3794,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1236,Z5066,Z1236,Z1236⟩,⟨(R Z1866 u104 104),(R (R Z5647 u60 60) u124 124),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u126 Z2769 126),Z7092,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z4179 u60 60) u124 124),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1362,(R (R Z5184 u60 60) u124 124),Z1362,Z1362⟩,⟨Z2198,(R (R Z5857 u60 60) u124 124),Z2198,Z2198⟩,⟨(R u113 Z2928 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3394,(R Z7507 u24 24),(R u1 Z99 1)⟩,⟨Z991,(R Z4510 u127 127),Z991,Z991⟩,⟨(R u93 Z1529 93),Z5377,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2459 u16 16),Z6518,(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨(R u102 Z291 102),Z3620,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1131,Z4789,Z1131,Z1131⟩,⟨(R u102 Z1756 102),Z5537,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2603 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z476,Z3830,Z476,Z476⟩,⟨Z1254,Z5096,Z1254,Z1254⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u104 104),Z5693,(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104)⟩,⟨Z2802,Z7202,Z2802,Z2802⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z4232,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨Z1395,Z5218,Z1395,Z1395⟩,⟨Z2232,Z5990,Z2232,Z2232⟩,⟨(R u126 Z2991 126),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨Z141,Z3463,Z7528,Z141⟩,⟨Z1020,(R (R Z4579 u60 60) u124 124),Z1020,Z1020⟩,⟨(R u29 Z1567 29),(R Z5414 u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2502 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z332,Z3663,Z332,Z332⟩,⟨Z1161,Z4831,Z1161,Z1161⟩,⟨Z1819,(R Z5576 u127 127),Z1819,Z1819⟩,⟨(R Z2653 u60 60),Z6954,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u12 Z513 12),Z3884,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1315,Z5121,Z1315,Z1315⟩,⟨(R u109 Z2116 109),(R (R Z5735 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2845,(R Z7308 u24 24),Z2845,Z2845⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4270,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u12 Z1416 12),Z5253,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u12 Z2255 12),Z6170,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u126 Z3197 126),(R (R Z7449 u16 16) u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38129 ok38129)
